-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_275
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T21:46:48.624533+00:00
-- url     : https://prove2.me/submissions/a82d9187-807c-4d73-bb9e-4ae7e2682dbc

import Definitions.hex_90.hex_9a.Def_HlawkaPeakSlopeRegions
import Theorems.hex_cd.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_failure_has_collision_or_large_total
import Theorems.hex_5f.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_290
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort


section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal

noncomputable def endpointFourRows (P : PairSignMatrix) : Fin 4→Fin 3→ℝ :=
  ![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2]

noncomputable def endpointFourMass (p : ℝ) (P : PairSignMatrix) : ℝ :=
  ∑ i, lpNorm p (endpointFourRows P i)

theorem endpoint_ordinary_deficit_eq_four_mass (p : ℝ) (P : PairSignMatrix) :
    tripleDeficit p 1 (pairOrbitRow P)=endpointFourMass p P-pairOrbitMass p P := by
  have left := pairOrbit_pair_eq P 0
  have middle := pairOrbit_pair_eq P 1
  have right := pairOrbit_pair_eq P 2
  have sum := pairOrbit_total_eq P
  rw [pair0] at left
  rw [pair1] at middle
  rw [pair2] at right
  rw [total_eq] at sum
  unfold tripleDeficit hlawkaDeficit endpointFourMass pairOrbitMass
  rw [Fin.sum_univ_four,Fin.sum_univ_three,sum,left,middle,right]
  change (2*1-1)*(lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+
      lpNorm p (pairOrbitRow P 2))+lpNorm p (pairOrbitTotal P)-
      1*(lpNorm p (P 2)+lpNorm p (P 1)+lpNorm p (P 0))=
    lpNorm p (-pairOrbitTotal P)+lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+
      lpNorm p (pairOrbitRow P 2)-(lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2))
  rw [lpNorm_neg]
  ring

noncomputable def endpointNormalizedFourWeights (p : ℝ) (P : PairSignMatrix) : Fin 4→ℝ :=
  fun i => lpNorm p (endpointFourRows P i)/endpointFourMass p P

theorem sharp_deficit_eq_four_mass {p K : ℝ} (P : PairSignMatrix) :
    tripleDeficit p K (pairOrbitRow P)=K*(endpointFourMass p P-pairOrbitMass p P)+
      (K-1)*(endpointFourMass p P-2*lpNorm p (pairOrbitTotal P)) := by
  have ordinary := endpoint_ordinary_deficit_eq_four_mass p P
  have gap : pairGapSum (lpNorm p) (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)=
      2*(endpointFourMass p P-lpNorm p (pairOrbitTotal P))-pairOrbitMass p P := by
    have h₀ := pairOrbit_pair_eq P 0
    have h₁ := pairOrbit_pair_eq P 1
    have h₂ := pairOrbit_pair_eq P 2
    rw [pair0] at h₀
    rw [pair1] at h₁
    rw [pair2] at h₂
    unfold pairGapSum pairGap endpointFourMass pairOrbitMass
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change _=2*(lpNorm p (-pairOrbitTotal P)+lpNorm p (pairOrbitRow P 0)+
      lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)-lpNorm p (pairOrbitTotal P))-
      (lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2))
    rw [lpNorm_neg,h₀,h₁,h₂]
    ring
  unfold tripleDeficit at ordinary ⊢
  rw [hlawkaDeficit_eq] at ordinary ⊢
  rw [gap] at ordinary ⊢
  linear_combination ordinary



end HlawkaSchatten.MiddlePrimal
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open scoped NNReal
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.Threshold

private theorem norming_direction_exists {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ j, moment q (a j)) ≤ 1 ∧
      (∑ j, a j*x j)=lpNorm p x := by
  let v (i : ι) : ℝ≥0 := ⟨|x i|,abs_nonneg _⟩
  obtain ⟨g,hg,hG⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  let a (i : ι) : ℝ := if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
  have habs (i : ι) : |a i|=(g i : ℝ) := by
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
  have hmul (i : ι) : a i*x i=(v i : ℝ)*(g i : ℝ) := by
    change a i*x i= |x i| * (g i : ℝ)
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg h,mul_comm]
    · have hh := lt_of_not_ge h
      simp [a,h,abs_of_neg hh,mul_comm]
  refine ⟨a,?_,?_⟩
  · unfold moment
    simp_rw [habs]
    exact_mod_cast hg
  · simp_rw [hmul]
    have hG' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hG
    simp only [NNReal.coe_rpow,NNReal.coe_sum,NNReal.coe_mul] at hG'
    have hv (i : ι) : (v i : ℝ)=|x i| := rfl
    simp_rw [hv] at hG' ⊢
    simpa only [lpNorm,Real.norm_eq_abs] using hG'

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

/-- A scalar budget controls the weighted average radius in every finite dimension. -/
theorem vector_power_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*(lpNorm q (fun j => (signCenters a b c i j-h j)/2))^q) ≤ k := by
  classical
  obtain ⟨α,hα,hαsum,hscalar⟩ := hbudget
  let x (i : ι) : Fin 3 → ℝ := fun j => ![a,b,c] j i
  choose h hh using fun i : ι => hscalar (x i)
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hcoord (j : ι) : (∑ i, w i*moment q (v i j)) ≤ ∑ i, α i*moment q (x j i) := by
    have he (i : Fin 4) : signCenters a b c i j = signCenters (x j 0) (x j 1) (x j 2) i := by
      fin_cases i <;> rfl
    simp_rw [v,he]
    exact hh j
  have hmass (i : Fin 4) : lpNorm q (v i)^q = ∑ j, moment q (v i j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow (by positivity : 0 < q) (v i)
  have hpower : (∑ i, w i*lpNorm q (v i)^q) ≤ k := by
    simp_rw [hmass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcoord j).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, α j*1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hn j) (hα j)
      _ ≤ k := by simpa only [mul_one] using hαsum
  exact ⟨h,hpower⟩

theorem vector_weighted_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*lpNorm q (fun j => (signCenters a b c i j-h j)/2)) ≤ k^(1/q) := by
  obtain ⟨h,hpower⟩ := vector_power_budget hq hw hsum hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ w (fun i => lpNorm q (v i))
    (fun i _ => hw i) hsum (fun i _ => lpNorm_nonneg q (v i)) hq
  have hpos : 0 ≤ ∑ i, w i*lpNorm q (v i)^q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (lpNorm_nonneg q _) _)
  exact ⟨h,hmean.trans (Real.rpow_le_rpow hpos hpower (by positivity))⟩

theorem pair_support_identity {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) (a b c h : ι → ℝ) :
    (∑ i, ∑ j, ((signCenters a b c i j-h j)/2)*f i j) =
      ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have he (j : ι) :
      (∑ i : Fin 4, v i j*f i j)=
        a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j) := by
    rw [Fin.sum_univ_four]
    change ((a j+b j+c j-h j)/2)*f 0 j+((a j-b j-c j-h j)/2)*f 1 j+
      ((-a j+b j-c j-h j)/2)*f 2 j+((-a j-b j+c j-h j)/2)*f 3 j = _
    linear_combination (-(a j+b j+c j+h j)/2)*(hz j)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he j

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

/-- An endpoint scalar budget also controls pair norms at a higher
exponent, with the three-coordinate norm comparison on the source rows. -/
theorem pair_norm_sum_le_of_scalar_budget_above {r p q k : ℝ}
    (hrq : r.HolderConjugate q) (hrp : r≤p) (f : Fin 4→Fin 3→ℝ)
    (hz : ∀ j,f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4→ℝ) (S : ℝ) (hS : 0≤S)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (weights : ∀ i,lpNorm p (f i)=S*w i)
    (budget : ScalarBudget q w k) :
    lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)≤
      S*((3:ℝ)^(1/r-1/p)*k^(1/q)) := by
  let C : ℝ := (3:ℝ)^(1/r-1/p)
  have C₀ : 0≤C := Real.rpow_nonneg (by norm_num) _
  obtain ⟨a,ha,ha'⟩ := norming_direction_exists hrq (f 0+f 1)
  obtain ⟨b,hb,hb'⟩ := norming_direction_exists hrq (f 0+f 2)
  obtain ⟨c,hc,hc'⟩ := norming_direction_exists hrq (f 0+f 3)
  have hn (j : Fin 3) : (∑ i,moment q (![a,b,c] j i))≤1 := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨h,hh⟩ := vector_weighted_budget hrq.symm.lt.le hw hW budget a b c hn
  let v (i : Fin 4) (j : Fin 3) := (signCenters a b c i j-h j)/2
  have source (i : Fin 4) : lpNorm r (f i)≤(S*C)*w i := by
    have H := lpNorm_lower_exponent_bound_three hrq.pos hrp (f i)
    rw [weights] at H
    change lpNorm r (f i)≤C*(S*w i) at H
    linarith only [H,show C*(S*w i)=(S*C)*w i by ring]
  calc
    _ ≤ lpNorm r (f 0+f 1)+lpNorm r (f 0+f 2)+lpNorm r (f 0+f 3) :=
      add_le_add (add_le_add (lpNorm_decreases_exponent_three hrq.lt.le hrp _)
        (lpNorm_decreases_exponent_three hrq.lt.le hrp _)) (lpNorm_decreases_exponent_three hrq.lt.le hrp _)
    _ = ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      change _ = (∑ j,a j*(f 0+f 1) j)+(∑ j,b j*(f 0+f 2) j)+(∑ j,c j*(f 0+f 3) j)
      rw [ha',hb',hc']
    _ = ∑ i,∑ j,v i j*f i j := (pair_support_identity f hz a b c h).symm
    _ ≤ ∑ i,lpNorm r (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hrq.symm
      simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
    _ ≤ ∑ i,(S*C)*w i*lpNorm q (v i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (source i) (lpNorm_nonneg q (v i))
    _ = (S*C)*∑ i,w i*lpNorm q (v i) := by simp_rw [mul_assoc,Finset.mul_sum]
    _ ≤ _ := by
      simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left hh (mul_nonneg hS C₀)

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

theorem pair_mass_le_of_direct_dual_budget {p q cap : ℝ} (P : PairSignMatrix)
    (dual : p.HolderConjugate q) (mass : 0<endpointFourMass p P)
    (budget : ScalarBudget q (endpointNormalizedFourWeights p P) cap) :
    pairOrbitMass p P≤endpointFourMass p P*cap^(1/q) := by
  let f := endpointFourRows P
  let s := endpointFourMass p P
  let w := endpointNormalizedFourWeights p P
  have closed (j : Fin 3) : f 0 j+f 1 j+f 2 j+f 3 j=0 := by
    change -(1/2*(P 0 j+P 1 j+P 2 j))+(1/2*(P 0 j+P 1 j+P 2 j)-P 0 j)+
      (1/2*(P 0 j+P 1 j+P 2 j)-P 1 j)+(1/2*(P 0 j+P 1 j+P 2 j)-P 2 j)=0
    ring
  have weights (i : Fin 4) : lpNorm p (f i)=s*w i := by
    dsimp only [f,s,w,endpointNormalizedFourWeights]
    field_simp [mass.ne']
  have positive (i : Fin 4) : 0≤w i := div_nonneg (lpNorm_nonneg p (f i)) mass.le
  have normalized : ∑ i,w i=1 := by
    unfold w endpointNormalizedFourWeights
    rw [←Finset.sum_div]
    exact div_self mass.ne'
  have bound := pair_norm_sum_le_of_scalar_budget_above dual le_rfl f closed w s mass.le
    positive normalized weights budget
  have pair₀ : f 0+f 1= -P 0 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 0 j)= -P 0 j
    ring
  have pair₁ : f 0+f 2= -P 1 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 1 j)= -P 1 j
    ring
  have pair₂ : f 0+f 3= -P 2 := by
    ext j
    change -pairOrbitTotal P j+(pairOrbitTotal P j-P 2 j)= -P 2 j
    ring
  rw [pair₀,pair₁,pair₂,lpNorm_neg,lpNorm_neg,lpNorm_neg] at bound
  rw [pairOrbitMass,Fin.sum_univ_three]
  simpa only [sub_self,Real.rpow_zero,one_mul] using bound

/-- The sharp correction allows a dual budget above one when the largest four-row weight is small. -/
theorem sharp_deficit_of_direct_dual_budget {p q cap u : ℝ} {P : PairSignMatrix}
    (dual : p.HolderConjugate q) (mass : 0<endpointFourMass p P)
    (peak : endpointNormalizedFourWeights p P 0≤u) (half : u≤1/2) (capNonneg : 0≤cap)
    (budget : ScalarBudget q (endpointNormalizedFourWeights p P) cap)
    (capBound : cap≤(1+(cyclicConstant p-1)/cyclicConstant p*(1-2*u))^q) :
    0≤tripleDeficit p (cyclicConstant p) (pairOrbitRow P) := by
  let K := cyclicConstant p
  let F := endpointFourMass p P
  let T := lpNorm p (pairOrbitTotal P)
  let gain := (K-1)/K*(1-2*u)
  have kOne : 1≤K := one_le_cyclicConstant dual.lt
  have kPos : 0<K := zero_lt_one.trans_le kOne
  have gainNonneg : 0≤gain := mul_nonneg (div_nonneg (sub_nonneg.mpr kOne) kPos.le) (by linarith only [half])
  have capRoot := Real.rpow_le_rpow capNonneg capBound (one_div_nonneg.mpr dual.symm.pos.le)
  rw [← Real.rpow_mul (show 0≤1+gain by linarith only [gainNonneg]),
    show q*(1/q)=1 by field_simp [dual.symm.pos.ne'],Real.rpow_one] at capRoot
  have dualBound := (pair_mass_le_of_direct_dual_budget P dual mass budget).trans
    (mul_le_mul_of_nonneg_left capRoot mass.le)
  have totalBound := (div_le_iff₀ mass).mp peak
  change lpNorm p (-pairOrbitTotal P)≤u*F at totalBound
  rw [lpNorm_neg] at totalBound
  have compare := mul_le_mul_of_nonneg_left (show F*(1-2*u)≤F-2*T by linarith only [totalBound])
    (sub_nonneg.mpr kOne)
  have scaled := mul_le_mul_of_nonneg_left dualBound kPos.le
  change K*pairOrbitMass p P≤K*(F*(1+gain)) at scaled
  have expand : K*(F*(1+gain))=K*F+(K-1)*(F*(1-2*u)) := by
    dsimp only [gain]
    field_simp [kPos.ne']
  rw [expand] at scaled
  rw [sharp_deficit_eq_four_mass]
  change 0≤K*(F-pairOrbitMass p P)+(K-1)*(F-2*T)
  linarith only [scaled,compare]

theorem sharp_dual_band {a b p : ℝ} (aPos : 1<a) (lo : a≤p) (hi : p≤b) :
    p.HolderConjugate (p/(p-1)) ∧ b/(b-1)≤p/(p-1) ∧ p/(p-1)≤a/(a-1) := by
  have pPos := aPos.trans_le lo
  have bPos := pPos.trans_le hi
  have form (x : ℝ) (h : 1<x) : x/(x-1)=1+1/(x-1) := by
    field_simp [sub_ne_zero.mpr h.ne']
    <;> ring
  refine ⟨(Real.holderConjugate_iff_eq_conjExponent pPos).2 rfl,?_,?_⟩
  · rw [form b bPos,form p pPos]
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (sub_pos.mpr pPos) (sub_le_sub_right hi 1))
  · rw [form p pPos,form a aPos]
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (sub_pos.mpr aPos) (sub_le_sub_right lo 1))

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.Threshold
private theorem permuteRows_zero (e : Fin 3 ≃ Fin 3) : permuteRows e 0=0 := rfl

private theorem permuteRows_succ (e : Fin 3 ≃ Fin 3) (j : Fin 3) :
    permuteRows e j.succ=(e j).succ := by simp [permuteRows]

private theorem row_center_zero (x : Fin 3 → ℝ) :
    signCenters (x 0) (x 1) (x 2) 0=∑ j,x j := by rw [Fin.sum_univ_three]; rfl

private theorem row_center_succ (x : Fin 3 → ℝ) (j : Fin 3) :
    signCenters (x 0) (x 1) (x 2) j.succ=2*x j-∑ k,x k := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · change x 0-x 1-x 2=2*x 0-(x 0+x 1+x 2)
    ring
  · change -x 0+x 1-x 2=2*x 1-(x 0+x 1+x 2)
    ring
  · change -x 0-x 1+x 2=2*x 2-(x 0+x 1+x 2)
    ring

private theorem permute_center (e : Fin 3 ≃ Fin 3) (x : Fin 3 → ℝ) (i : Fin 4) :
    signCenters ((x ∘ e) 0) ((x ∘ e) 1) ((x ∘ e) 2) i=
      signCenters (x 0) (x 1) (x 2) (permuteRows e i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [permuteRows_zero,row_center_zero,row_center_zero]
    exact e.sum_comp x
  · rw [permuteRows_succ,row_center_succ,row_center_succ]
    rw [show (∑ k,(x ∘ e) k)=∑ k,x k from e.sum_comp x]
    rfl

private theorem scalarBudget_permute {q k : ℝ} {w : Fin 4 → ℝ} (e : Fin 3 ≃ Fin 3)
    (H : ScalarBudget q (w ∘ permuteRows e) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hs,H⟩ := H
  refine ⟨a ∘ e.symm,fun j => ha _,?_,?_⟩
  · exact (e.symm.sum_comp a).trans_le hs
  · intro x
    obtain ⟨h,hH⟩ := H (x ∘ e)
    refine ⟨h,?_⟩
    simp_rw [permute_center] at hH
    have hleft := (permuteRows e).sum_comp fun j =>
      w j*moment q ((signCenters (x 0) (x 1) (x 2) j-h)/2)
    have hright := e.sum_comp fun j => a (e.symm j)*moment q (x j)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hH hright ⊢
    rwa [hleft,hright] at hH

@[simp] theorem tailPermutation_zero (e : Equiv.Perm (Fin 3)) : tailPermutation e 0 = 0 :=
  permuteRows_zero e

@[simp] theorem tailPermutation_succ (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    tailPermutation e i.succ = (e i).succ :=
  permuteRows_succ e i

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold
private theorem vec3_two {A : Type*} (a b c : A) : (![a,b,c] : Fin 3 → A) 2=c := rfl
private theorem vec4_two {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 2=c := rfl
private theorem vec4_three {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 3=d := rfl
private theorem walsh_center (i j : Fin 4) (x : Fin 3 → ℝ) :
    signCenters (walshRay i x 0) (walshRay i x 1) (walshRay i x 2) j=
      signCenters (x 0) (x 1) (x 2) (walshEquiv i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,walshEquiv,walshSwap,signCenters,Matrix.vecHead,Matrix.vecTail,
      vec3_two,vec4_two,vec4_three] <;> ring

private theorem walsh_moment (q : ℝ) (i : Fin 4) (j : Fin 3) (x : Fin 3 → ℝ) :
    moment q (walshRay i x j)=moment q (x j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,Matrix.vecHead,Matrix.vecTail,moment_even,vec3_two] <;> rfl

theorem walsh_equiv_zero (i : Fin 4) : walshEquiv i 0=i := by
  fin_cases i <;> rfl

theorem scalarBudget_walsh {q k : ℝ} {w : Fin 4 → ℝ} (i : Fin 4)
    (h : ScalarBudget q (w ∘ walshEquiv i) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hcap,h⟩ := h
  refine ⟨a,ha,hcap,?_⟩
  intro x
  obtain ⟨t,ht⟩ := h (walshRay i x)
  refine ⟨t,?_⟩
  simp only [Function.comp_apply,walsh_center,walsh_moment] at ht
  have hsum := (walshEquiv i).sum_comp fun j =>
    w j*moment q ((signCenters (x 0) (x 1) (x 2) j-t)/2)
  rwa [hsum] at ht

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

/-- An arbitrary permutation of the four weights preserves a scalar budget
with exactly the same coefficient cap. -/
theorem scalarBudget_of_weight_permutation {q k : ℝ} {w : Fin 4→ℝ} (σ : Equiv.Perm (Fin 4))
    (H : ScalarBudget q (w∘σ) k) : ScalarBudget q w k := by
  let i := σ 0
  let τ := σ.trans (walshEquiv i).symm
  have zero : τ 0=0 := by
    change (walshEquiv i).symm (σ 0)=0
    rw [show σ 0=walshEquiv i 0 from (walsh_equiv_zero i).symm,Equiv.symm_apply_apply]
  have nonzero (j : Fin 3) : τ j.succ≠0 := by
    intro h
    rw [←zero] at h
    exact Fin.succ_ne_zero j (τ.injective h)
  let e (j : Fin 3) := (τ j.succ).pred (nonzero j)
  have eSucc (j : Fin 3) : (e j).succ=τ j.succ := Fin.succ_pred _ _
  have injective : Function.Injective e := by
    intro a b same
    apply Fin.succ_injective _
    apply τ.injective
    simpa only [eSucc] using congrArg Fin.succ same
  let π := Equiv.ofBijective e ⟨injective,Finite.surjective_of_injective injective⟩
  have decomp : τ=tailPermutation π := by
    apply Equiv.ext
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · simpa only [tailPermutation_zero] using zero
    · rw [tailPermutation_succ]
      exact (eSucc a).symm
  have factorization (j : Fin 4) : walshEquiv i (tailPermutation π j)=σ j := by
    rw [←decomp]
    exact (walshEquiv i).apply_symm_apply (σ j)
  apply scalarBudget_walsh i
  apply scalarBudget_permute π
  have forms : (w∘walshEquiv i)∘permuteRows π=w∘σ := by
    funext j
    exact congrArg w (factorization j)
  exact forms.symm ▸ H

end HlawkaSchatten.Threshold
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open scoped NNReal
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
set_option maxHeartbeats 17000000

namespace HlawkaDualPairQuadratic

private theorem abs_power_square (p x : ℝ) : (x^2)^(p/2)=|x|^p := by
  rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg x),show (2:ℝ)*(p/2)=p by ring]

end HlawkaDualPairQuadratic

namespace HlawkaSchatten.MiddlePrimal

private theorem midpoint_power_gap {p q : ℝ} (hp : 2≤p) (hpq : p≤q) (u v : Fin 3 → ℝ)
    (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    (lpNorm p (u-v)/2)^q≤p*(1-lpNorm p ((1/2:ℝ)•(u+v))) := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let d := N (u-v)/2
  let m := N ((1/2:ℝ)•(u+v))
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have d₀ : 0≤d := div_nonneg (lpNorm_nonneg p _) (by norm_num)
  have m₀ : 0≤m := lpNorm_nonneg p _
  have mval : m=N (u+v)/2 := by
    dsimp [m,N]
    rw [lpNorm_smul hp₀,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    ring
  have dmax : d≤1 := by
    have tri := lpNorm_add hp₁ u (-v)
    rw [← sub_eq_add_neg,lpNorm_neg,hu,hv] at tri
    dsimp [d,N]
    linarith only [tri]
  have mmax : m≤1 := by
    have tri := lpNorm_add hp₁ u v
    rw [hu,hv] at tri
    rw [mval]
    change lpNorm p (u+v)/2≤1
    linarith only [tri]
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ HlawkaDualPairQuadratic.clarkson_two hp (u i) (v i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sum
  change powerSum p (u-v)+powerSum p (u+v)≤(2:ℝ)^(p-1)*(powerSum p u+powerSum p v) at sum
  simp only [powerSum_eq_lpNorm_rpow hp₀,hu,hv,Real.one_rpow] at sum
  have two : (0:ℝ)<2 := by norm_num
  rw [show (1:ℝ)+1=2 by norm_num,← Real.rpow_add_one two.ne',sub_add_cancel] at sum
  change (N (u-v))^p+(N (u+v))^p≤(2:ℝ)^p at sum
  have powers : d^p+m^p≤1 := by
    rw [mval]
    dsimp only [d]
    rw [Real.div_rpow (lpNorm_nonneg p _) two.le,Real.div_rpow (lpNorm_nonneg p _) two.le,← add_div]
    exact (div_le_one (Real.rpow_pos_of_pos two p)).2 sum
  have power : d^q≤d^p := Real.rpow_le_rpow_of_exponent_ge' d₀ dmax hp₀.le hpq
  have loss := (norm_power_loss_bounds hp m₀ mmax).2
  change d^q≤p*(1-m)
  linarith only [powers,power,loss]

private theorem two_unit_gap_of_order {p q r s : ℝ} (hp : 2≤p) (hpq : p≤q) (hr : 0≤r) (hrs : r≤s)
    (u v : Fin 3 → ℝ) (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    r*lpNorm p (u-v)^q≤((2:ℝ)^q/2)*p*(r+s-lpNorm p (r•u+s•v)) := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let m := N ((1/2:ℝ)•(u+v))
  let d := N (u-v)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have point : r•u+s•v=(2*r)•((1/2:ℝ)•(u+v))+(s-r)•v := by
    ext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have triangle := lpNorm_add hp₁ ((2*r)•((1/2:ℝ)•(u+v))) ((s-r)•v)
  rw [← point,lpNorm_smul hp₀ (2*r) ((1/2:ℝ)•(u+v)),lpNorm_smul hp₀ (s-r) v,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hr),abs_of_nonneg (sub_nonneg.mpr hrs),hv,
    mul_one] at triangle
  change N (r•u+s•v) ≤ 2*r*m+(s-r) at triangle
  have power := midpoint_power_gap hp hpq u v hu hv
  change (d/2)^q≤p*(1-m) at power
  rw [Real.div_rpow (lpNorm_nonneg p _) (by norm_num : (0:ℝ)≤2)] at power
  have scaled := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)).1 power
  have scaled_power := mul_le_mul_of_nonneg_left scaled hr
  have c₀ : 0≤((2:ℝ)^q/2)*p := mul_nonneg (by positivity) hp₀.le
  have scaled_tri := mul_le_mul_of_nonneg_left triangle c₀
  change r*d^q≤((2:ℝ)^q/2)*p*(r+s-N (r•u+s•v))
  nlinarith only [scaled_power,scaled_tri]

private theorem unit_pair_gap_power_le {p q r s : ℝ} (hp : 2≤p) (hpq : p≤q) (hr : 0≤r) (hs : 0≤s)
    (u v : Fin 3 → ℝ) (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    min r s*lpNorm p (u-v)^q≤((2:ℝ)^q/2)*p*(r+s-lpNorm p (r•u+s•v)) := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs]
    exact two_unit_gap_of_order hp hpq hr hrs u v hu hv
  rw [min_eq_right hsr,add_comm r s,add_comm (r•u) (s•v),
    show u-v=-(v-u) by abel,lpNorm_neg]
  exact two_unit_gap_of_order hp hpq hs hsr v u hv hu

private theorem short_pair_norm_bounds_quarter {p q K : ℝ} (hp : 2<p) (pUpper : p≤q)
    (x y z : Fin 3 → ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (short : lpNorm p x+lpNorm p y<lpNorm p z) (failure : hlawkaDeficit p K x y z<0) :
    let N : (Fin 3 → ℝ) → ℝ := lpNorm p
    let a := N x
    let b := N y
    let d := N (a⁻¹•x-b⁻¹•y)
    let A := N z-a-b
    let δ := a+b-N (x+y)
    min a b*d^q≤((2:ℝ)^q/2)*p*δ ∧
      (δ+(K-1)*pairGapSum N x y z)*A<(p-1)*(a*b)*d^2/4 := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let a := N x
  let b := N y
  let u := a⁻¹•x
  let v := b⁻¹•y
  let d := N (u-v)
  let A := N z-a-b
  let δ := a+b-N (x+y)
  have hp₀ : 0<p := by linarith only [hp]
  have ha : 0<a := hx
  have hb : 0<b := hy
  have unit (s : ℝ) (w : Fin 3 → ℝ) (hs : 0<s) (hw : N w=s) :
      N (s⁻¹•w)=1 := by
    change lpNorm p (s⁻¹•w)=1
    rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr hs),show lpNorm p w=s from hw,inv_mul_cancel₀ hs.ne']
  have scale (s : ℝ) (w : Fin 3 → ℝ) (hs : 0<s) : s•s⁻¹•w=w := by
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have comparison := unit_pair_gap_power_le hp.le pUpper ha.le hb.le u v
    (unit a x ha rfl) (unit b y hb rfl)
  rw [show a•u=x from scale a x ha,show b•v=y from scale b y hb] at comparison
  change min a b*d^q≤((2:ℝ)^q/2)*p*δ at comparison
  have balanced : b•x-a•y=(a*b)•(u-v) := by
    simp only [u,v,smul_sub,smul_smul]
    rw [show a*b*a⁻¹=b by field_simp [ha.ne'],show a*b*b⁻¹=a by field_simp [hb.ne']]
  have balanced_norm : N (b•x-a•y)=a*b*d := by
    rw [balanced]
    change lpNorm p ((a*b)•(u-v))=a*b*d
    rw [lpNorm_smul hp₀,abs_of_pos (mul_pos ha hb)]
  have mixed := smallPair_scaled_of_failure_quarter hp hb ha x y z short failure
  change (δ+(K-1)*pairGapSum N x y z)*A<(p-1)*N (b•x-a•y)^2/(4*b*a) at mixed
  rw [balanced_norm,show (p-1)*(a*b*d)^2/(4*b*a)=(p-1)*(a*b)*d^2/4 by
    field_simp [ha.ne',hb.ne']] at mixed
  exact ⟨comparison,mixed⟩

private theorem cubic_peak {t C : ℝ} (ht : 0≤t) (hC : 0≤C) :
    27*t^2*(C-t)≤4*C^3 := by
  have factor := mul_nonneg (sq_nonneg (3*t-2*C))
    (show 0≤3*t+C by linarith only [ht,hC])
  nlinarith only [factor]

/-- At failure the gain supplied by the sharp coefficient is bounded by a
quartic in the two short norms. The leading cancellation follows from balancing
the triangle gap of their normalized directions against the Hessian bound. -/
theorem short_pair_gain_quartic_exact_eighth {p K : ℝ} (hp : 2<p) (pUpper : p≤3)
    (x y z : Fin 3 → ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (short : lpNorm p x+lpNorm p y<lpNorm p z) (failure : hlawkaDeficit p K x y z<0) :
    let N : (Fin 3 → ℝ) → ℝ := lpNorm p
    (K-1)*pairGapSum N x y z*(N z-N x-N y)^3 <
      (1/27)*p^2*(p-1)^3*min (N x) (N y)*(max (N x) (N y))^3 := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let a := N x
  let b := N y
  let m := min a b
  let M := max a b
  let d := N (a⁻¹•x-b⁻¹•y)
  let A := N z-a-b
  let δ := a+b-N (x+y)
  let G := (K-1)*pairGapSum N x y z
  let C := p*(p-1)*M
  have ha : 0<a := hx
  have hb : 0<b := hy
  have mpos : 0<m := lt_min ha hb
  have Mpos : 0<M := ha.trans_le (le_max_left a b)
  have ppos : 0<p := by linarith only [hp]
  have ppred : 0<p-1 := by linarith only [hp]
  have Cpos : 0<C := mul_pos (mul_pos (by linarith only [ppos]) ppred) Mpos
  have Apos : 0<A := by dsimp [A,a,b,N]; linarith only [short]
  have d₀ : 0≤d := lpNorm_nonneg p _
  have prod : a*b=m*M := by
    rcases le_total a b with hab | hba
    · simp [m,M,min_eq_left hab,max_eq_right hab]
    · simp [m,M,min_eq_right hba,max_eq_left hba,mul_comm a b]
  obtain ⟨comparison,mixed⟩ := short_pair_norm_bounds_quarter (q := 3) hp pUpper x y z hx hy short failure
  norm_num [Real.rpow_ofNat] at comparison
  change m*d^3≤4*p*δ at comparison
  change (δ+G)*A<(p-1)*(a*b)*d^2/4 at mixed
  have loss := mul_le_mul_of_nonneg_right comparison (pow_nonneg Apos.le 3)
  have budget := mul_lt_mul_of_pos_right mixed (show 0<4*p*A^2 by positivity)
  rw [prod] at budget
  have surplus : (4*p)*(G*A^3) < m*((d*A)^2*(C-d*A)) := by
    dsimp [C]
    nlinarith only [loss,budget]
  have peak := cubic_peak (mul_nonneg d₀ Apos.le) Cpos.le
  have top : m*((d*A)^2*(C-d*A))≤(4/27)*m*C^3 := by
    linarith only [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right peak (by norm_num : (0:ℝ)≤27)) mpos.le]
  have endpoint : (4/27)*m*C^3=4*p*((1/27)*p^2*(p-1)^3*m*M^3) := by
    dsimp [C]
    ring
  exact (mul_lt_mul_iff_of_pos_left (show 0<4*p by positivity)).1 (surplus.trans_le (top.trans_eq endpoint))

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal

theorem quartic_mass_split {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    256*a*b^3≤27*(a+b)^4 := by
  have factor := mul_nonneg (sq_nonneg (3*a-b))
    (show 0≤3*a^2+14*a*b+27*b^2 by positivity)
  nlinarith only [factor]

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal

/-- Bound the pair gap directly from the cap on the normalized total norm. -/
theorem pair_gap_of_total_power_cap {p a b s R g : ℝ} (hp : 2≤p) (ha : 0≤a) (hap : a≤p)
    (hpb : p≤b) (hs : 0≤s) (hs₁ : s≤1) (powerCap : s^a≤R)
    (hg : 0≤g) (budget : b*g≤3*(1-R))
    (x y z : Fin 3→ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y) (hz : 0<lpNorm p z)
    (mass : lpNorm p x+lpNorm p y+lpNorm p z=3) (cap : lpNorm p (x+y+z)≤3*s) :
    g≤pairGapSum (lpNorm p) x y z := by
  let norm : (Fin 3→ℝ)→ℝ := lpNorm p
  let r := norm (x+y+z)/3
  have hr : 0≤r := div_nonneg (lpNorm_nonneg p _) (by norm_num)
  have hrs : r≤s := by dsimp [r,norm]; linarith only [cap]
  have powers := (Real.rpow_le_rpow hr hrs (ha.trans hap)).trans
    ((Real.rpow_le_rpow_of_exponent_ge' hs hs₁ ha hap).trans powerCap)
  have loss := total_power_loss_le_pair_gap hp x y z hx hy hz
  change (norm x+norm y+norm z)*(1-(norm (x+y+z)/(norm x+norm y+norm z))^p)≤
    p*pairGapSum norm x y z at loss
  rw [mass] at loss
  change 3*(1-r^p)≤p*pairGapSum norm x y z at loss
  have scaled := mul_le_mul_of_nonneg_right hpb hg
  apply (mul_le_mul_iff_of_pos_left (by linarith only [hp] : 0<p)).mp
  linarith only [scaled,budget,powers,loss]

theorem short_pair_quartic_of_total_power_cap_eighth {p K k a b s R g U : ℝ}
    (hp : 2<p) (hp₃ : p≤3) (ha : 0≤a) (hap : a≤p) (hpb : p≤b)
    (hs : 0≤s) (hs₁ : s≤1) (powerCap : s^a≤R)
    (hg : 0≤g) (gapBudget : b*g≤3*(1-R)) (hk : 1≤k) (hK : k≤K) (hU : U<3/2)
    (x y z : Fin 3→ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (mass : lpNorm p x+lpNorm p y+lpNorm p z=3) (small : lpNorm p x+lpNorm p y≤U)
    (cap : lpNorm p (x+y+z)≤3*s) (failure : hlawkaDeficit p K x y z<0) :
    (k-1)*g*(3-2*U)^3<p^2*(p-1)^3*U^4/256 := by
  let A := 3-2*U
  let X := lpNorm p x
  let Y := lpNorm p y
  let Z := lpNorm p z
  let G := pairGapSum (lpNorm p) x y z
  let m := min X Y
  let M := max X Y
  have hA : 0<A := by dsimp [A]; linarith only [hU]
  have hAX : A≤Z-X-Y := by dsimp [A,X,Y,Z]; linarith only [mass,small]
  have short : lpNorm p x+lpNorm p y<lpNorm p z := by
    change X+Y<Z
    linarith only [hA,hAX]
  have hz := (add_pos hx hy).trans short
  have gap : g≤G := pair_gap_of_total_power_cap hp.le ha hap hpb hs hs₁ powerCap hg gapBudget
    x y z hx hy hz mass cap
  have Kpos : 0≤K-1 := sub_nonneg.mpr (hk.trans hK)
  have gain : (k-1)*g≤(K-1)*G :=
    mul_le_mul (sub_le_sub_right hK 1) gap hg Kpos
  have budget := short_pair_gain_quartic_exact_eighth hp hp₃ x y z hx hy short failure
  change (K-1)*G*(Z-X-Y)^3<(1/27)*p^2*(p-1)^3*m*M^3 at budget
  have m₀ : 0≤m := le_min hx.le hy.le
  have M₀ : 0≤M := hx.le.trans (le_max_left _ _)
  have product : m*M^3≤(27/256)*U^4 := by
    have bound : m+M≤U := (min_add_max X Y).trans_le small
    have split := (quartic_mass_split m₀ M₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg m₀ M₀) bound 4) (by norm_num : (0:ℝ)≤27))
    linarith only [split]
  calc
    _ ≤ (K-1)*G*A^3 := mul_le_mul_of_nonneg_right gain (pow_nonneg hA.le 3)
    _ ≤ (K-1)*G*(Z-X-Y)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAX 3)
      (mul_nonneg Kpos (hg.trans gap))
    _ < (1/27)*p^2*(p-1)^3*m*M^3 := budget
    _ ≤ p^2*(p-1)^3*U^4/256 := by
      have pred : 0≤p-1 := by linarith only [hp]
      have coeff : 0≤(1/27)*p^2*(p-1)^3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left product coeff]

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

private theorem anchorFactsR0 :
    (50007/50000 : ℝ)<cyclicRatio (271/100 : ℝ) (49987/50000 : ℝ) ∧
    scalarEnvelope (271/100 : ℝ) (999673/1000000 : ℝ)<cyclicRatio (271/100 : ℝ) (49987/50000 : ℝ) ∧
    (133343/200000 : ℝ)*(3:ℝ)^(1/(271/100 : ℝ))≤1 := by
  let v0:ℝ:= (271/100 : ℝ)
  have h0:RatInterval.Contains ⟨271/100,271/100⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (271/100:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (49987/50000 : ℝ)
  have h8:RatInterval.Contains ⟨49987/50000,49987/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (49987/50000:ℚ)
  let v10:ℝ:= (13/50000 : ℝ)
  have h10:RatInterval.Contains ⟨13/50000,13/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13/50000:ℚ)
  let v12:ℝ:= (50013/50000 : ℝ)
  have h12:RatInterval.Contains ⟨50013/50000,50013/50000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50013/50000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨100/271,100/271⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (999673/1000000 : ℝ)
  have h16:RatInterval.Contains ⟨999673/1000000,999673/1000000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (999673/1000000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨2498238891557/2500000000000,9992955566231/10000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (49987/50000:ℚ) (9992955566228,9992955566231)) (right:=powerIntervalFromScaled (49987/50000:ℚ) (9992955566228,9992955566231)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨481/2500000000000,1927/10000000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/50000:ℚ) (1924,1927)) (right:=powerIntervalFromScaled (13/50000:ℚ) (1924,1927)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨65432164684621/10000000000000,4089510292789/625000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,65432164684624)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨1998228155481/2000000000000,156111574647/156250000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (999673/1000000:ℚ) (9991140777405,9991140777408)) (right:=powerIntervalFromScaled (999673/1000000:ℚ) (9991140777405,9991140777408)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨7498238891557/2500000000000,29992955566231/10000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨481/1250000000000,1927/5000000000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨65432164688469/10000000000000,32716082344239/5000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨3998228155481/2000000000000,312361574647/156250000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨4997785194351/5000000000000,312361574647/312500000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨374940088319/250000000000,3749400883191/2500000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (7498238891557/2500000000000:ℚ) (14997603532760,14997603532763)) (right:=powerIntervalFromScaled (29992955566231/10000000000000:ℚ) (14997603532761,14997603532764)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨1250000000027/625000000000,5000000000109/2500000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432164688469/10000000000000:ℚ) (20000000000432,20000000000435)) (right:=powerIntervalFromScaled (32716082344239/5000000000000:ℚ) (20000000000433,20000000000436)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨2499591307149/2500000000000,49991826143/50000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4997785194351/5000000000000:ℚ) (9998365228596,9998365228599)) (right:=powerIntervalFromScaled (312361574647/312500000000:ℚ) (9998365228597,9998365228600)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨13335463867103/10000000000000,1333546386711/1000000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨299978064901/200000000000,14998903245053/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14998903245050,14998903245053)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨15002802959893/10000000000000,15002802959897/10000000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨1250233579991/2500000000000,2500467159983/5000000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨3334488946209/10000000000000,3334488946213/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨666453613289/1000000000000,6664536132897/10000000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨8173857/50000000000,408692851/2500000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨6665511053787/10000000000000,6665511053791/10000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨156272857013/156250000000,10001462848849/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨327/1000000,327/1000000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨8173857/25000000000,408692851/1250000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨10001398336179/10000000000000,2500349590163/2500000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (156272857013/156250000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2500349590163/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14998903245053/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(49987/50000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num] using ((by norm_num : (50007/50000 : ℝ)<(156272857013/156250000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2500349590163/2500000000000 : ℝ)<(156272857013/156250000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(133343/200000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellR0 (p : ℝ) (ha : (271/100 : ℝ)≤p) (hb : p≤(11/4 : ℝ)) :
    0<affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (49987/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (49987/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (49987/50000 : ℝ) := by
  have hpI : (⟨(271/100:ℚ), (11/4:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (49987/50000 : ℝ)
  have h6:RatInterval.Contains ⟨49987/50000,49987/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (49987/50000:ℚ)
  let v8:ℝ:= (13/50000 : ℝ)
  have h8:RatInterval.Contains ⟨13/50000,13/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13/50000:ℚ)
  let v10:ℝ:= (50013/50000 : ℝ)
  have h10:RatInterval.Contains ⟨50013/50000,50013/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50013/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨4/11,100/271⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (999673/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨999673/1000000,999673/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (999673/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/271 : ℝ)
  have h18:RatInterval.Contains ⟨100/271,100/271⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/271:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,16/2981⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨999673/1000000,999673/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨4996425813259/5000000000000,9992955566231/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (49987/50000:ℚ) (9992851626518,9992955566231)) (right:=powerIntervalFromScaled (49987/50000:ℚ) (9992851626518,9992955566231)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1383/10000000000000,1927/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/50000:ℚ) (1383,1927)) (right:=powerIntervalFromScaled (13/50000:ℚ) (1383,1927)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨65432164684621/10000000000000,67271713220299/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (65432164684621,67271713220299)) (right:=powerIntervalFromScaled (2:ℚ) (65432164684621,67271713220299)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨9991010072767/10000000000000,156111574647/156250000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (999673/1000000:ℚ) (9991010072767,9991140777408)) (right:=powerIntervalFromScaled (999673/1000000:ℚ) (9991010072767,9991140777408)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨14996425813259/5000000000000,29992955566231/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1383/5000000000000,1927/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨65432164687387/10000000000000,67271713224153/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨19991010072767/10000000000000,312361574647/156250000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9995505036383/10000000000000,312361574647/312500000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨3727357182227/2500000000000,3749400883191/2500000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14996425813259/5000000000000:ℚ) (14909428728908,14997584354235)) (right:=powerIntervalFromScaled (29992955566231/10000000000000:ℚ) (14909447517386,14997603532764)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨3959874054443/2000000000000,20205669397473/10000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (65432164687387/10000000000000:ℚ) (19799370272215,20000000000313)) (right:=powerIntervalFromScaled (67271713224153/10000000000000:ℚ) (20000000000415,20205669397473)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9998341106557/10000000000000,4999194502589/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9995505036383/10000000000000:ℚ) (9998341106557,9998365233946)) (right:=powerIntervalFromScaled (312361574647/312500000000:ℚ) (9998365228597,9998389005178)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13201689342541/10000000000000,13552276056223/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨3727680198843/2500000000000,14998903245053/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14910720795372,14998903245053)) (right:=powerIntervalFromScaled (3:ℚ) (14910720795372,14998903245053)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7457298791389/5000000000000,15002802959897/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨621441565949/1250000000000,2500467159983/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨165744230961/500000000000,838552303193/2500000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6447723943777/10000000000000,6798310657459/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨805497411/5000000000000,1658893443/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-2600338059/10000000000000,-1300169029/5000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨49987, 25000, -1⟩ ⟨49987, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-2598506269/10000000000000,-2598479239/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-89323653/125000000000,-7041878737/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-595632947/2500000000000,-117392211/500000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨1098373981159/1000000000000,274594361659/250000000000⟩ v72:= contains_log_of_witnesses h34 ⟨14996425813259, 10000000000000, 1⟩ ⟨29992955566231, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2746539249537/2500000000000,-1098608765581/1000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-5159268079343/625000000000,-82548289269487/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3328, 3125, -12⟩ ⟨3328, 3125, -12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-3977/2500000000000,-1427/1250000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-3977/1250000000000,-1427/625000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨11338530117269/2500000000000,11657299587523/2500000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨2267706021863/500000000000,2331459916363/500000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨61454833192487/5000000000000,25646059079993/2000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨3654126243981/2000000000000,2449680062027/1250000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨18784288593597/10000000000000,4765386866493/2500000000000⟩ v92:= contains_log_of_witnesses h38 ⟨65432164687387, 40000000000000, 2⟩ ⟨67271713224153, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-790916246067/10000000000000,813151902619/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨-34111467/10000000000000,4403859/1250000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨-114417/100000000000,2954293/2500000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨-972303/1250000000000,8033681/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1661447696807/2500000000000,334255769039/500000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨175471330817/200000000000,2264963227701/2500000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10195171409743/10000000000000,11799308900767/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨71558411807/80000000000,10690000309009/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨8944793697451/10000000000000,1069000834269/1000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨831462881103/2000000000000,4621702779533/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨1209618257077/625000000000,25713735599379/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-1635267381/5000000000000,-3270534761/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨999673, 500000, -1⟩ ⟨999673, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-3267637323/10000000000000,-1633797287/5000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-8986002639/10000000000000,-1771036259/2000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨171/100,7/4⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9994278201739/10000000000000,1998881789827/2000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (999673/1000000:ℚ) (9994278201739,9994408949135)) (right:=powerIntervalFromScaled (999673/1000000:ℚ) (9994278201739,9994408949135)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-8986002639/10000000000000,-1771036259/2000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9995505036383/5000000000000,312361574647/156250000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-561877727/1250000000000,-4429552767/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-899194831/2000000000000,-2215296329/5000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9995505036383, 5000000000000, -1⟩ ⟨312361574647, 156250000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨-32214579/5000000000000,16605347/2500000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨327/1000000,327/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨3269457541/10000000000000,653894641/2000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨-4213/2000000000000,21717/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨-4213/2000000000000,21717/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨25953/1000000000000,275193/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨25953/500000000000,275193/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨-405829769199/10000000000000,52298867183/1250000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (999673/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13552276056223/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4999194502589/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (1209618257077/625000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(52298867183/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num, show (1:ℝ)/(271/100 : ℝ)=(100/271 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(999673/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num, show (1:ℝ)/(271/100 : ℝ)=(100/271 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13552276056223/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num, show (1:ℝ)/(271/100 : ℝ)=(100/271 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4999194502589/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num, show (1:ℝ)/(271/100 : ℝ)=(100/271 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(1209618257077/625000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(49987/50000 : ℝ)|=(13/50000 : ℝ) by norm_num, show |(2:ℝ)-(49987/50000 : ℝ)|=(50013/50000 : ℝ) by norm_num, show (1:ℝ)/(271/100 : ℝ)=(100/271 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (52298867183/1250000000000 : ℝ)≤(1209618257077/625000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower271Small271d100To11d4 (p : ℝ) (ha : (271/100 : ℝ)≤p) (hb : p≤(11/4 : ℝ)) :
    1<affineFrameK (271/100 : ℝ) (50007/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (271/100 : ℝ) (50007/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (133343/200000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (271/100 : ℝ) (11/4 : ℝ),
      0<affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (49987/50000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (49987/50000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (271/100 : ℝ) (999673/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (49987/50000 : ℝ) := by
    intro x hx
    exact rateCellR0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsR0.1 anchorFactsR0.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(271/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(133343/200000 : ℝ))).trans anchorFactsR0.2.2

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

private theorem anchorFactsR1 :
    (4049/4000 : ℝ)<cyclicRatio (11/4 : ℝ) (24461/25000 : ℝ) ∧
    scalarEnvelope (11/4 : ℝ) (972713/1000000 : ℝ)<cyclicRatio (11/4 : ℝ) (24461/25000 : ℝ) ∧
    (335329/500000 : ℝ)*(3:ℝ)^(1/(11/4 : ℝ))≤1 := by
  let v0:ℝ:= (11/4 : ℝ)
  have h0:RatInterval.Contains ⟨11/4,11/4⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11/4:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (24461/25000 : ℝ)
  have h8:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v10:ℝ:= (539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨539/25000,539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v12:ℝ:= (25539/25000 : ℝ)
  have h12:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨4/11,4/11⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (972713/1000000 : ℝ)
  have h16:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨4709112344677/5000000000000,9418224689357/10000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9418224689354,9418224689357)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9418224689354,9418224689357)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨130768783/5000000000000,261537569/10000000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (261537566,261537569)) (right:=powerIntervalFromScaled (539/25000:ℚ) (261537566,261537569)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨8408964152537/1250000000000,67271713220299/10000000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67271713220296,67271713220299)) (right:=powerIntervalFromScaled (2:ℚ) (67271713220296,67271713220299)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨2316850383401/2500000000000,9267401533607/10000000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9267401533604,9267401533607)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9267401533604,9267401533607)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨14709112344677/5000000000000,29418224689357/10000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨130768783/2500000000000,261537569/5000000000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨16818059073857/2500000000000,67272236295437/10000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨4816850383401/2500000000000,19267401533607/10000000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨4816850383401/5000000000000,2408425191701/2500000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨14804917297637/10000000000000,14804917297641/10000000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14709112344677/5000000000000:ℚ) (14804917297637,14804917297640)) (right:=powerIntervalFromScaled (29418224689357/10000000000000:ℚ) (14804917297638,14804917297641)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨10000028274687/5000000000000,10000028274689/5000000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (16818059073857/2500000000000:ℚ) (20000056549374,20000056549377)) (right:=powerIntervalFromScaled (67272236295437/10000000000000:ℚ) (20000056549375,20000056549378)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨1973043210457/2000000000000,9865216052289/10000000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4816850383401/5000000000000:ℚ) (9865216052285,9865216052288)) (right:=powerIntervalFromScaled (2408425191701/2500000000000:ℚ) (9865216052286,9865216052289)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨13509063338409/10000000000000,844316458651/625000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨3727680198843/2500000000000,119285766363/80000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14910720795372,14910720795375)) (right:=powerIntervalFromScaled (3:ℚ) (14910720795372,14910720795375)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨380804898393/250000000000,3808048983931/2500000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨126934966131/250000000000,2538699322621/5000000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨3429535297741/10000000000000,214345956109/625000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨405683541349/625000000000,6490936661591/10000000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨134783947711/10000000000000,26956789543/2000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨410654043891/625000000000,6570464702259/10000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨10122521671079/10000000000000,1265315208887/1250000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨134783947711/5000000000000,26956789543/1000000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨5061248105319/5000000000000,506124810547/500000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (10122521671079/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(506124810547/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(119285766363/80000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(24461/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num] using ((by norm_num : (4049/4000 : ℝ)<(10122521671079/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (506124810547/500000000000 : ℝ)<(10122521671079/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(335329/500000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellR1 (p : ℝ) (ha : (11/4 : ℝ)≤p) (hb : p≤(14/5 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(11/4:ℚ), (14/5:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨5/14,4/11⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,1/154⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨9407966387161/10000000000000,9418224689357/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9407966387161,9418224689357)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9407966387161,9418224689357)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨215882041/10000000000000,261537569/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (215882041,261537569)) (right:=powerIntervalFromScaled (539/25000:ℚ) (215882041,261537569)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨8408964152537/1250000000000,69644045063691/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67271713220296,69644045063691)) (right:=powerIntervalFromScaled (2:ℚ) (67271713220296,69644045063691)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨9254590705097/10000000000000,9267401533607/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9254590705097,9267401533607)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9254590705097,9267401533607)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨29407966387161/10000000000000,29418224689357/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨215882041/5000000000000,261537569/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨33636072492189/5000000000000,69644568138829/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨19254590705097/10000000000000,19267401533607/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨2406823838137/2500000000000,2408425191701/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14699715389659/10000000000000,14804917297641/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (29407966387161/10000000000000:ℚ) (14699715389659,14803039795192)) (right:=powerIntervalFromScaled (29418224689357/10000000000000:ℚ) (14701546492356,14804917297641)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨493850461777/250000000000,2025370380373/1000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (33636072492189/5000000000000:ℚ) (19754018471080,20000046677808)) (right:=powerIntervalFromScaled (69644568138829/10000000000000:ℚ) (20000053647686,20253703803730)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9862830330049/10000000000000,2466901726129/2500000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2406823838137/2500000000000:ℚ) (9862830330049,9865263211542)) (right:=powerIntervalFromScaled (2408425191701/2500000000000:ℚ) (9865216052286,9867606904516)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨1334287660913/1000000000000,13778296563469/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14804728524797/10000000000000,119285766363/80000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14804728524797,14910720795375)) (right:=powerIntervalFromScaled (3:ℚ) (14804728524797,14910720795375)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15123918471791/10000000000000,3808048983931/2500000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5041306157263/10000000000000,2538699322621/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨681031316273/2000000000000,431759944891/1250000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6221703436531/10000000000000,665712339087/1000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨33098273871/2500000000000,137169669951/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205277858193/10000000000000,-205054270161/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-574778002941/10000000000000,-281949621471/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-195449761937/10000000000000,-191683641313/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10786805101957/10000000000000,10790292766929/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨29407966387161, 20000000000000, 1⟩ ⟨29418224689357, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-5492871264433/5000000000000,-1097848874327/1000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-1003497561/10000000000000,-207080289/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-1003497561/5000000000000,-207080289/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨23314599175041/5000000000000,12068393369673/2500000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨582839891937/125000000000,2413595841819/500000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨6411238811307/500000000000,16895170892733/1250000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨18411310408377/10000000000000,20091728481863/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19061611647307/10000000000000,19408196162341/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨33636072492189, 20000000000000, 2⟩ ⟨69644568138829, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-249221438491/2500000000000,257529208639/2500000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨76071563/2000000000000,1908535853/2500000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨129517791/10000000000000,164805867/625000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨5036383/625000000000,438853197/2500000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨818240055109/1250000000000,1318968683727/2000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8734140873573/10000000000000,227164271029/250000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨4990801494653/5000000000000,6007929681711/5000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨8718072665267/10000000000000,2183659146463/2000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨1743630649479/2000000000000,10920051145103/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨1935479682607/5000000000000,4431729184127/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨9836062725381/5000000000000,7052548292831/2500000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256393824487/10000000000000,-128019698743/5000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-179475677141/2500000000000,-352054171543/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨7/4,9/5⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9514204811797/10000000000000,9527375015659/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9514204811797,9527375015659)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9514204811797,9527375015659)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-179475677141/2500000000000,-352054171543/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨2406823838137/1250000000000,2408425191701/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-372847555973/10000000000000,-365440218733/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-47478453831/1250000000000,-373176453883/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨2406823838137, 1250000000000, -1⟩ ⟨2408425191701, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨32889791/1000000000000,2877482383/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨16820440701/625000000000,67314347401/2500000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨2212883/2500000000000,193695849/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨2212883/2500000000000,193695849/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨1752793173/10000000000000,470387959/2500000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨1752793173/5000000000000,470387959/1250000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨23521892489/10000000000000,34533425703/312500000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13778296563469/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(2466901726129/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (9836062725381/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(34533425703/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13778296563469/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2466901726129/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(9836062725381/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (34533425703/312500000000 : ℝ)≤(9836062725381/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower271Small11d4To14d5 (p : ℝ) (ha : (11/4 : ℝ)≤p) (hb : p≤(14/5 : ℝ)) :
    1<affineFrameK (11/4 : ℝ) (4049/4000 : ℝ) (0 : ℝ) p ∧ affineFrameK (11/4 : ℝ) (4049/4000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (335329/500000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (11/4 : ℝ) (14/5 : ℝ),
      0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (24461/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (24461/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (24461/25000 : ℝ) := by
    intro x hx
    exact rateCellR1 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsR1.1 anchorFactsR1.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(11/4 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(335329/500000 : ℝ))).trans anchorFactsR1.2.2

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

private theorem anchorFactsR2 :
    (51387/50000 : ℝ)<cyclicRatio (14/5 : ℝ) (95313/100000 : ℝ) ∧
    scalarEnvelope (14/5 : ℝ) (235431/250000 : ℝ)<cyclicRatio (14/5 : ℝ) (95313/100000 : ℝ) ∧
    (675459/1000000 : ℝ)*(3:ℝ)^(1/(14/5 : ℝ))≤1 := by
  let v0:ℝ:= (14/5 : ℝ)
  have h0:RatInterval.Contains ⟨14/5,14/5⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (14/5:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (95313/100000 : ℝ)
  have h8:RatInterval.Contains ⟨95313/100000,95313/100000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (95313/100000:ℚ)
  let v10:ℝ:= (4687/100000 : ℝ)
  have h10:RatInterval.Contains ⟨4687/100000,4687/100000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4687/100000:ℚ)
  let v12:ℝ:= (104687/100000 : ℝ)
  have h12:RatInterval.Contains ⟨104687/100000,104687/100000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (104687/100000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨5/14,5/14⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (235431/250000 : ℝ)
  have h16:RatInterval.Contains ⟨235431/250000,235431/250000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (235431/250000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨8742305724599/10000000000000,4371152862301/5000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (95313/100000:ℚ) (8742305724599,8742305724602)) (right:=powerIntervalFromScaled (95313/100000:ℚ) (8742305724599,8742305724602)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨949458253/5000000000000,1898916509/10000000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4687/100000:ℚ) (1898916506,1898916509)) (right:=powerIntervalFromScaled (4687/100000:ℚ) (1898916506,1898916509)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨8705505632961/1250000000000,69644045063691/10000000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69644045063688,69644045063691)) (right:=powerIntervalFromScaled (2:ℚ) (69644045063688,69644045063691)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨8452519632521/10000000000000,2113129908131/2500000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (235431/250000:ℚ) (8452519632521,8452519632524)) (right:=powerIntervalFromScaled (235431/250000:ℚ) (8452519632521,8452519632524)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨28742305724599/10000000000000,14371152862301/5000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨949458253/2500000000000,1898916509/5000000000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨696478428967/100000000000,69647842896709/10000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨18452519632521/10000000000000,4613129908131/2500000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨461312990813/500000000000,4613129908131/5000000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨7290003221707/5000000000000,14580006443417/10000000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28742305724599/10000000000000:ℚ) (14580006443414,14580006443417)) (right:=powerIntervalFromScaled (14371152862301/5000000000000:ℚ) (14580006443414,14580006443417)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨10000194753931/5000000000000,4000077901573/2000000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (696478428967/100000000000:ℚ) (20000389507862,20000389507865)) (right:=powerIntervalFromScaled (69647842896709/10000000000000:ℚ) (20000389507862,20000389507865)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨971648470949/1000000000000,9716484709493/10000000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (461312990813/500000000000:ℚ) (9716484709490,9716484709493)) (right:=powerIntervalFromScaled (4613129908131/5000000000000:ℚ) (9716484709490,9716484709493)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨3429420553667/2500000000000,6858841107337/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨14804728524797/10000000000000,144577427/97656250⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14804728524797,14804728524800)) (right:=powerIntervalFromScaled (3:ℚ) (14804728524797,14804728524800)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨7749313075377/5000000000000,7749313075379/5000000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨2583104358459/5000000000000,129155217923/250000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨221459466469/625000000000,3543351463507/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨3141158892663/5000000000000,1570579446333/2500000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨283515290507/10000000000000,28351529051/1000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨6456648536493/10000000000000,403540533531/625000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨10277494321551/10000000000000,5138747160783/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨14569/250000,14569/250000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨283515290507/5000000000000,28351529051/500000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨5138699917663/5000000000000,2569349958859/2500000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (10277494321551/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2569349958859/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(144577427/97656250 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(95313/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num] using ((by norm_num : (51387/50000 : ℝ)<(10277494321551/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2569349958859/2500000000000 : ℝ)<(10277494321551/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(675459/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellR2 (p : ℝ) (ha : (14/5 : ℝ)≤p) (hb : p≤(57/20 : ℝ)) :
    0<affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (95313/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (95313/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (95313/100000 : ℝ) := by
  have hpI : (⟨(14/5:ℚ), (57/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (95313/100000 : ℝ)
  have h6:RatInterval.Contains ⟨95313/100000,95313/100000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (95313/100000:ℚ)
  let v8:ℝ:= (4687/100000 : ℝ)
  have h8:RatInterval.Contains ⟨4687/100000,4687/100000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4687/100000:ℚ)
  let v10:ℝ:= (104687/100000 : ℝ)
  have h10:RatInterval.Contains ⟨104687/100000,104687/100000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (104687/100000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨20/57,5/14⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (235431/250000 : ℝ)
  have h14:RatInterval.Contains ⟨235431/250000,235431/250000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (235431/250000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (5/14 : ℝ)
  have h18:RatInterval.Contains ⟨5/14,5/14⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (5/14:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,5/798⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨235431/250000,235431/250000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨1090168451993/1250000000000,4371152862301/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (95313/100000:ℚ) (8721347615944,8742305724602)) (right:=powerIntervalFromScaled (95313/100000:ℚ) (8721347615944,8742305724602)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1629485939/10000000000000,1898916509/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4687/100000:ℚ) (1629485939,1898916509)) (right:=powerIntervalFromScaled (4687/100000:ℚ) (1629485939,1898916509)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨8705505632961/1250000000000,18025009252217/2500000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69644045063688,72100037008868)) (right:=powerIntervalFromScaled (2:ℚ) (69644045063688,72100037008868)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8427181936231/10000000000000,2113129908131/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (235431/250000:ℚ) (8427181936231,8452519632524)) (right:=powerIntervalFromScaled (235431/250000:ℚ) (8427181936231,8452519632524)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨3590168451993/1250000000000,14371152862301/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1629485939/5000000000000,1898916509/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨34823652017783/5000000000000,36051917420943/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18427181936231/10000000000000,4613129908131/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨1842718193623/2000000000000,4613129908131/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨2896033720661/2000000000000,14580006443417/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3590168451993/1250000000000:ℚ) (14480168603305,14576208644337)) (right:=powerIntervalFromScaled (14371152862301/5000000000000:ℚ) (14483875181840,14580006443417)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19758587668699/10000000000000,20249471887897/10000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (34823652017783/5000000000000:ℚ) (19758587668699,20000334242799)) (right:=powerIntervalFromScaled (36051917420943/5000000000000:ℚ) (20000369639256,20249471887897)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨4855858804133/5000000000000,9721388713551/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1842718193623/2000000000000:ℚ) (9711717608266,9716702861720)) (right:=powerIntervalFromScaled (4613129908131/5000000000000:ℚ) (9716484709490,9721388713551)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13551837405133/10000000000000,13984279080339/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14703169591589/10000000000000,144577427/97656250⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14703169591589,14804728524800)) (right:=powerIntervalFromScaled (3:ℚ) (14703169591589,14804728524800)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7696153575173/5000000000000,7749313075379/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨1026153810023/2000000000000,129155217923/250000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3519044432543/10000000000000,3567782156723/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6015720919661/10000000000000,6448162594867/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨278611286449/10000000000000,144141195867/5000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-96007946597/2000000000000,-60004966623/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨95313, 50000, -1⟩ ⟨95313, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-104916352643/2500000000000,-418659338081/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1196046420131/10000000000000,-586123073313/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-104107790843/2500000000000,-407846940971/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5275277863229/5000000000000,2111570022921/2000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨3590168451993, 2500000000000, 1⟩ ⟨14371152862301, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10974281277977/10000000000000,-10958402667429/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-7650943667619/2500000000000,-1224150986819/400000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4687, 3125, -5⟩ ⟨4687, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-363212581/625000000000,-99736841/200000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-363212581/312500000000,-99736841/100000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨48273573478681/10000000000000,49975937370969/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨48261950676089/10000000000000,49965963686869/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨135133461893049/10000000000000,142402996507577/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨18741508296941/10000000000000,10223152100393/5000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨4852147247921/2500000000000,9877610688517/5000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨34823652017783, 20000000000000, 2⟩ ⟨36051917420943, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-1013713080093/10000000000000,518857604551/5000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨11564071/9765625000,27720219253/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨2083557359/5000000000000,2472492591/2500000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨1253409959/5000000000000,6377213697/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6432217843277/10000000000000,6480955567457/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨1089604629581/1250000000000,453157456813/500000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1243086198417/1250000000000,12011996487079/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨1733724770257/2000000000000,10886651558663/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨8671130671203/10000000000000,272325719309/250000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨904722454581/2500000000000,831576016997/2000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨10427345779543/5000000000000,6020094183141/2000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-300215204837/5000000000000,-600430409673/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨235431, 125000, -1⟩ ⟨235431, 125000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-253757491287/5000000000000,-126498407559/2500000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-90401106271/625000000000,-70839108233/500000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨9/5,37/20⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨8948674915613/10000000000000,4487790282781/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (235431/250000:ℚ) (8948674915613,8975580565562)) (right:=powerIntervalFromScaled (235431/250000:ℚ) (8948674915613,8975580565562)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-90401106271/625000000000,-70839108233/500000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨1842718193623/1000000000000,4613129908131/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-196234251301/2500000000000,-307119503/4000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-163810839799/2000000000000,-100664183679/1250000000000⟩ v136:= contains_log_of_witnesses h42 ⟨1842718193623, 1000000000000, -1⟩ ⟨4613129908131, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨5094116057/2500000000000,10251088299/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨14569/250000,14569/250000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨565960055339/10000000000000,566523648671/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨576613241/5000000000000,2903741973/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨576613241/5000000000000,2903741973/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨7762424893/10000000000000,8310673739/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨7762424893/5000000000000,8310673739/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨17345562439/250000000000,935191648559/5000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (235431/250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13984279080339/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9721388713551/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (10427345779543/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(935191648559/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num, show (1:ℝ)/(14/5 : ℝ)=(5/14 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(235431/250000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num, show (1:ℝ)/(14/5 : ℝ)=(5/14 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13984279080339/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num, show (1:ℝ)/(14/5 : ℝ)=(5/14 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9721388713551/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num, show (1:ℝ)/(14/5 : ℝ)=(5/14 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(10427345779543/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(95313/100000 : ℝ)|=(4687/100000 : ℝ) by norm_num, show |(2:ℝ)-(95313/100000 : ℝ)|=(104687/100000 : ℝ) by norm_num, show (1:ℝ)/(14/5 : ℝ)=(5/14 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (935191648559/5000000000000 : ℝ)≤(10427345779543/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower271Small14d5To57d20 (p : ℝ) (ha : (14/5 : ℝ)≤p) (hb : p≤(57/20 : ℝ)) :
    1<affineFrameK (14/5 : ℝ) (51387/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (14/5 : ℝ) (51387/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (675459/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (14/5 : ℝ) (57/20 : ℝ),
      0<affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (95313/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (95313/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (14/5 : ℝ) (235431/250000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (95313/100000 : ℝ) := by
    intro x hx
    exact rateCellR2 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsR2.1 anchorFactsR2.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(14/5 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(675459/1000000 : ℝ))).trans anchorFactsR2.2.2

end HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.MiddlePrimal

private theorem power_bound {m n : ℕ} {s R : ℝ} (hn : 0<n) (s₀ : 0≤s) (R₀ : 0≤R)
    (bound : s^m≤R^n) : s^((m:ℝ)/(n:ℝ))≤R := by
  have n₀ : 0<(n:ℝ) := by exact_mod_cast hn
  apply (Real.rpow_le_rpow_iff (by positivity) R₀ n₀).1
  rw [← Real.rpow_mul s₀,
    show ((m:ℝ)/(n:ℝ))*(n:ℝ)=(m:ℝ) by field_simp [n₀.ne'],
    Real.rpow_natCast, Real.rpow_natCast]
  exact bound

private theorem row_cap_of_frame {a b p k q R g U kChart A d : ℝ}
    (ha : 2<a) (hap : a≤p) (hpb : p≤b) (hb : b≤3)
    (k₀ : 1<k) (kK : k<cyclicConstant p) (q₀ : 0<q) (q₁ : q<1)
    (envelope : scalarEnvelope p q<cyclicConstant p) (qPower : q^a≤R)
    (g₀ : 0≤g) (gap : b*g≤3*(1-R)) (hU : U<3/2)
    (budget : b^2*(b-1)^3*U^4/256≤(k-1)*g*(3-2*U)^3)
    {X : Matrix3} {orders : Fin 3→Fin 3→Fin 3} {signs : Fin 3→Fin 3→Bool}
    (chart : OrderedChart p kChart A d X orders signs) (negative : tripleDeficit p (cyclicConstant p) X<0)
    (i : Fin 3) : lpNorm p (X i)≤((3-U)/3)*(∑ j, lpNorm p (X j)) := by
  have hp := ha.trans_le hap
  have hp₁ : 1<p := by linarith only [hp]
  have hK := one_le_cyclicConstant hp₁
  have totalCap := total_cap_of_normalized_failure_stock hp₁ hK q₀ q₁ envelope chart.raw.sum negative
  have cap : lpNorm p (X 0+X 1+X 2)≤3*q := by simpa only [total_eq] using totalCap
  refine row_cap_from_pair_mass hp₁ hK X chart.raw.sum cap negative ?_ i
  intro x y z hx hy mass totalCost failure
  by_contra! small
  have strict := short_pair_quartic_of_total_power_cap_eighth hp (hpb.trans hb)
    (by linarith only [ha]) hap hpb q₀.le q₁.le qPower g₀ gap k₀.le kK.le hU
    x y z hx hy mass small totalCost failure
  have power : p^2*(p-1)^3≤b^2*(b-1)^3 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith only [hp]) hpb 2)
      (pow_le_pow_left₀ (by linarith only [hp]) (sub_le_sub_right hpb 1) 3)
      (pow_nonneg (by linarith only [hp]) 3) (sq_nonneg b)
  have scaled := mul_le_mul_of_nonneg_right power (show 0≤U^4/256 by positivity)
  linarith only [strict,scaled,budget]

def earlyPowerMassLower : Fin 3 → ℚ := ![271/100,11/4,14/5]
def earlyPowerMassUpper : Fin 3 → ℚ := ![11/4,14/5,57/20]
def earlyPowerMassFloor : Fin 3 → ℚ := ![33/500,233/500,601/1000]

theorem row_cap_271_to_285_of_chart (cell : Fin 3) {p k A d : ℝ}
    (ha : (earlyPowerMassLower cell:ℝ)≤p) (hb : p≤(earlyPowerMassUpper cell:ℝ))
    {X : Matrix3} {orders : Fin 3→Fin 3→Fin 3} {signs : Fin 3→Fin 3→Bool}
    (chart : OrderedChart p k A d X orders signs) (negative : tripleDeficit p (cyclicConstant p) X<0)
    (i : Fin 3) : lpNorm p (X i)≤((3-(earlyPowerMassFloor cell:ℝ))/3)*(∑ j, lpNorm p (X j)) := by
  fin_cases cell <;> norm_num [earlyPowerMassLower,earlyPowerMassUpper,earlyPowerMassFloor] at ha hb ⊢
  · have scalar := affine_scalar_bandLower271Small271d100To11d4 p ha hb
    simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
    obtain ⟨k₀,kK,q₀,q₁,envelope,_⟩ := scalar
    have powers : (999673/1000000:ℝ)^271≤(199823/200000:ℝ)^100 := by
      have rat : (999673/1000000:ℚ)^271≤(199823/200000:ℚ)^100 := by decide +kernel
      have cast : (((999673/1000000:ℚ)^271 : ℚ):ℝ)≤(((199823/200000:ℚ)^100 : ℚ):ℝ) :=
        Rat.cast_le.mpr rat
      simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using cast
    have cap := row_cap_of_frame (R:=199823/200000) (g:=531/550000) (U:=33/500) (by norm_num) ha hb (by norm_num)
      k₀ kK q₀ q₁ envelope (power_bound (m:=271) (n:=100) (by decide) (by norm_num) (by norm_num) powers)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) chart negative i
    norm_num at cap
    exact cap
  · have scalar := affine_scalar_bandLower271Small11d4To14d5 p ha hb
    simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
    obtain ⟨k₀,kK,q₀,q₁,envelope,_⟩ := scalar
    have cap := row_cap_of_frame (R:=926741/1000000) (g:=219777/2800000) (U:=233/500) (by norm_num) ha hb (by norm_num)
      k₀ kK q₀ q₁ envelope (power_bound (m:=11) (n:=4) (by decide) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) chart negative i
    norm_num at cap
    exact cap
  · have scalar := affine_scalar_bandLower271Small14d5To57d20 p ha hb
    simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
    obtain ⟨k₀,kK,q₀,q₁,envelope,_⟩ := scalar
    have cap := row_cap_of_frame (R:=211313/250000) (g:=38687/237500) (U:=601/1000) (by norm_num) ha hb (by norm_num)
      k₀ kK q₀ q₁ envelope (power_bound (m:=14) (n:=5) (by decide) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) chart negative i
    norm_num at cap
    exact cap

end HlawkaSchatten.MiddlePrimal
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

set_option exponentiation.threshold 10000

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. -/
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

private theorem pairOrbitTotal_smul (c : ℝ) (P : PairSignMatrix) :
    pairOrbitTotal (c • P)=c • pairOrbitTotal P := by
  ext j
  simp only [pairOrbitTotal,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

private theorem pairOrbitRow_smul (c : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitRow (c • P) i=c • pairOrbitRow P i := by
  unfold pairOrbitRow
  rw [pairOrbitTotal_smul]
  exact (smul_sub c _ _).symm

private theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
private theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'

private theorem cyclic_at_one {p : ℝ} (hp : 1<p) :
    cyclicRatio p 1 = (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hp0 : 0<p := zero_lt_one.trans hp
  have hC : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp0)
    simpa only [Real.one_rpow] using h
  have hB : cyclicB p 1=2 := by
    unfold cyclicB
    simp only [sub_self,abs_zero,Real.zero_rpow hp0.ne',mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_one_div_cancel hp0.ne',Real.rpow_one]
  have hA : cyclicA p 1=(3:ℝ)^(1/p) := by norm_num [cyclicA,Real.one_rpow]
  unfold cyclicRatio
  rw [hA,hB]
  norm_num only [sub_self,abs_one,show 2-(1:ℝ)=1 by norm_num,mul_one,abs_one]
  field_simp [show (3:ℝ)^(1/p)-1≠0 by linarith only [hC]]
  ring

private theorem lower_constant_from_root_upper {p K U : ℝ} (hp : 1<p)
    (hU : 1<U) (hRoot : (3:ℝ)^(1/p)≤U)
    (hK : K≤max 1 (U/(3*(U-1)))) :
    K≤cyclicConstant p := by
  apply hK.trans
  apply max_le (one_le_cyclicConstant hp)
  have hR := cyclicRatio_le_constant hp (t:=1) (by norm_num)
  rw [cyclic_at_one hp] at hR
  have hC : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr (zero_lt_one.trans hp))
    simpa only [Real.one_rpow] using h
  exact ((div_le_div_iff₀ (by linarith only [hU] : 0<3*(U-1))
      (by linarith only [hC] : 0<3*((3:ℝ)^(1/p)-1))).mpr
        (by nlinarith only [hRoot])).trans hR

private theorem sharp_cyclic_floor_of_anchor_root {a p U : ℝ} (ha : 1<a) (lo : a≤p) (hU : 1<U)
    (upper : (3:ℝ)^(1/a)≤U) :
    U/(3*(U-1))≤cyclicConstant p := by
  have root : (3:ℝ)^(1/p)≤U :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
      (one_div_le_one_div_of_le (zero_lt_one.trans ha) lo)).trans upper
  exact lower_constant_from_root_upper (ha.trans_le lo) hU root (le_max_right _ _)

private theorem sharp_normalized_pair_mass_lower {p : ℝ} (hp : 1<p) (P : PairSignMatrix)
    (mass : endpointFourMass p P=1)
    (failure : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) :
    1+(cyclicConstant p-1)/cyclicConstant p*(1-2*lpNorm p (pairOrbitTotal P))<pairOrbitMass p P := by
  let K := cyclicConstant p
  let T := lpNorm p (pairOrbitTotal P)
  have positive : 0<K := zero_lt_one.trans_le (one_le_cyclicConstant hp)
  rw [sharp_deficit_eq_four_mass,mass] at failure
  change K*(1-pairOrbitMass p P)+(K-1)*(1-2*T)<0 at failure
  change 1+(K-1)/K*(1-2*T)<pairOrbitMass p P
  apply (mul_lt_mul_iff_of_pos_left positive).mp
  have balance : K*(1+(K-1)/K*(1-2*T))=K+(K-1)*(1-2*T) := by
    field_simp [positive.ne']
  rw [balance]
  linarith only [failure]

private theorem square_rpow_half (p t : ℝ) : (t^2)^(p/2)=|t|^p := by
  rw [← sq_abs,← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg t)]
  congr 1
  push_cast
  ring

private theorem walsh_power_average_ge {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    (a^2+b^2+c^2)^(p/2)≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  let w (_ : Fin 4) := (1/4:ℝ)
  let X (i : Fin 4) := (signCenters a b c i)^2
  have mass : (∑ i,w i)=1 := by norm_num [w,Fin.sum_univ_four]
  have moment : (∑ i,w i*X i)=a^2+b^2+c^2 := by
    rw [Fin.sum_univ_four]
    change (1/4)*(a+b+c)^2+(1/4)*(a-b-c)^2+
      (1/4)*(-a+b-c)^2+(1/4)*(-a-b+c)^2=a^2+b^2+c^2
    ring
  have H := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w X
    (fun i _ => by dsimp [w]; norm_num) mass (fun i _ => sq_nonneg (signCenters a b c i))
    (show 1≤p/2 by linarith only [hp])
  rw [moment] at H
  simpa only [X,w,square_rpow_half,Finset.mul_sum] using H

private theorem walsh_pair_power_le {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    |a|^p+|b|^p+|c|^p≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  have exponent : 1≤p/2 := by linarith only [hp]
  have ab := Real.add_rpow_le_rpow_add (sq_nonneg a) (sq_nonneg b) exponent
  have abc := Real.add_rpow_le_rpow_add (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c) exponent
  simp only [square_rpow_half] at ab abc
  exact (add_le_add ab le_rfl).trans (abc.trans (walsh_power_average_ge hp _ _ _))

private noncomputable def endpointWalshPowerMean (p a b c : ℝ) : ℝ :=
  (1/4)*∑ j : Fin 4, |signCenters a b c j|^p

private noncomputable def pairPowerMean (p a b : ℝ) : ℝ := (|a+b|^p+|a-b|^p)/2

private theorem walsh_split_last (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = (pairPowerMean p (a+b) c+pairPowerMean p (a-b) c)/2 := by
  unfold endpointWalshPowerMean pairPowerMean
  rw [Fin.sum_univ_four]
  change (1/4:ℝ)*(|a+b+c|^p+|a-b-c|^p+|-a+b-c|^p+|-a-b+c|^p)=_
  rw [show -a+b-c=-(a-b+c) by ring,show -a-b+c=-(a+b-c) by ring,abs_neg,abs_neg]
  ring

private theorem pairPowerMean_ge {p : ℝ} (hp : 2≤p) (a b : ℝ) :
    |a|^p+|b|^p≤pairPowerMean p a b := by
  have h := walsh_pair_power_le hp a b 0
  change |a|^p+|b|^p+|(0:ℝ)|^p≤endpointWalshPowerMean p a b 0 at h
  rw [walsh_split_last] at h
  unfold pairPowerMean at h ⊢
  simp only [abs_zero,Real.zero_rpow (by linarith only [hp] : p≠0),add_zero,sub_zero] at h
  linarith only [h]

private noncomputable def activationWalshColumnGap (p : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  endpointWalshPowerMean p (a 0) (a 1) (a 2) - ∑ i, |a i|^p

private theorem activationWalshColumnGap_nonneg {p : ℝ} (hp : 2 ≤ p) (a : Fin 3 → ℝ) :
    0 ≤ activationWalshColumnGap p a := by
  apply sub_nonneg.mpr
  rw [Fin.sum_univ_three]
  exact walsh_pair_power_le hp (a 0) (a 1) (a 2)

private theorem walshPowerMean_expanded (p a b c : ℝ) :
    endpointWalshPowerMean p a b c =
      (1/4)*(|a+b+c|^p+|a-b-c|^p+|-a+b-c|^p+|-a-b+c|^p) := by
  rw [endpointWalshPowerMean,Fin.sum_univ_four]
  rfl

private theorem walshPowerMean_swap01 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p b a c := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show b+a+c=a+b+c by ring,show b-a-c= -a+b-c by ring,
    show -b+a-c=a-b-c by ring,show -b-a+c= -a-b+c by ring]
  ring

private theorem walshPowerMean_swap02 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p c b a := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show c+b+a=a+b+c by ring,show c-b-a= -a-b+c by ring,
    show -c+b-a= -a+b-c by ring,show -c-b+a=a-b-c by ring]
  ring

private theorem walshPowerMean_swap12 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p a c b := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show a+c+b=a+b+c by ring,show a-c-b=a-b-c by ring,
    show -a+c-b= -a-b+c by ring,show -a-c+b= -a+b-c by ring]
  ring

private theorem walshPowerMean_abs (p a b c : ℝ) :
    endpointWalshPowerMean p |a| b c = endpointWalshPowerMean p a b c := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha,walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show -a+b+c= -(a-b-c) by ring,show -a-b-c= -(a+b+c) by ring,
    show -(-a)+b-c= -(-a-b+c) by ring,show -(-a)-b+c= -(-a+b-c) by ring]
  rw [abs_neg,abs_neg,abs_neg,abs_neg]
  ring

private theorem activationWalshColumnGap_order (p : ℝ) (a : Fin 3 → ℝ) (i k l : Fin 3)
    (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l) :
    activationWalshColumnGap p a =
      endpointWalshPowerMean p |a i| (a k) (a l) - (|a i|^p+|a k|^p+|a l|^p) := by
  rw [activationWalshColumnGap,Fin.sum_univ_three,walshPowerMean_abs]
  fin_cases i <;> fin_cases k <;> fin_cases l <;> try simp_all
  · rw [walshPowerMean_swap12 p (a 0) (a 1) (a 2)]
    ring
  · rw [walshPowerMean_swap01 p (a 0) (a 1) (a 2)]
    ring
  · rw [walshPowerMean_swap01 p (a 0) (a 1) (a 2),walshPowerMean_swap12 p (a 1) (a 0) (a 2)]
    ring
  · rw [walshPowerMean_swap02 p (a 0) (a 1) (a 2),walshPowerMean_swap12 p (a 2) (a 1) (a 0)]
    ring
  · rw [walshPowerMean_swap02 p (a 0) (a 1) (a 2)]
    ring

private theorem activation_walsh_moment_identity {p : ℝ} (hp : 0 < p) (P : PairSignMatrix) :
    (∑ j, activationWalshColumnGap p (fun i => P i j)) + (∑ i, lpNorm p (P i)^p) =
      (1/4)*∑ i, (2*lpNorm p (endpointFourRows P i))^p := by
  let W := signCenters (P 0) (P 1) (P 2)
  have row (i : Fin 4) : W i = (-2:ℝ) • endpointFourRows P i := by
    ext j
    fin_cases i
    · change P 0 j+P 1 j+P 2 j=(-2)*(-(1/2*(P 0 j+P 1 j+P 2 j)))
      ring
    · change P 0 j-P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 0 j)
      ring
    · change -P 0 j+P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 1 j)
      ring
    · change -P 0 j-P 1 j+P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 2 j)
      ring
  have power_row (i : Fin 4) : (∑ j, |W i j|^p)=(2*lpNorm p (endpointFourRows P i))^p := by
    rw [show (∑ j, |W i j|^p)=powerSum p (W i) from rfl,powerSum_eq_lpNorm_rpow hp,row,lpNorm_smul hp]
    norm_num
  have basis (i : Fin 4) (j : Fin 3) : signCenters (P 0 j) (P 1 j) (P 2 j) i=W i j := by
    fin_cases i <;> rfl
  have source : (∑ j : Fin 3, ∑ i : Fin 3, |P i j|^p)=∑ i, lpNorm p (P i)^p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => powerSum_eq_lpNorm_rpow hp (P i)
  simp only [activationWalshColumnGap,endpointWalshPowerMean,basis,Finset.sum_sub_distrib]
  rw [source,sub_add_cancel,←Finset.mul_sum,Finset.sum_comm]
  simp only [power_row]

private theorem tangent_power_quadratic {p a x : ℝ} (hp : 2≤p) (ha : 0<a) (hx : 0≤x) :
    a^p+p*a^(p-1)*(x-a)+(p-1)*a^(p-2)*(x-a)^2≤x^p := by
  let t := x/a
  have t₀ : 0≤t := div_nonneg hx ha.le
  have identity : a*t=x := by
    unfold t
    field_simp
  have bernoulli : 1+(p-1)*(t-1)≤t^(p-1) := by
    simpa only [show 1+(t-1)=t by ring] using
      (one_add_mul_self_le_rpow_one_add (s:=t-1) (p:=p-1)
        (by linarith only [t₀]) (by linarith only [hp]))
  have power : t*t^(p-1)=t^p := by
    rcases eq_or_lt_of_le t₀ with zero | pos
    · rw [←zero,zero_mul,Real.zero_rpow (by linarith only [hp] : p≠0)]
    calc
      _ = t^(1:ℝ)*t^(p-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add pos,show (1:ℝ)+(p-1)=p by ring]
  have poly : 1+p*(t-1)+(p-1)*(t-1)^2≤t^p := by
    calc
      _ = t*(1+(p-1)*(t-1)) := by ring
      _ ≤ t*t^(p-1) := mul_le_mul_of_nonneg_left bernoulli t₀
      _ = _ := power
  have h1 : a^(p-1)*a=a^p := by
    calc
      _ = a^(p-1)*a^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add ha,sub_add_cancel]
  have h2 : a^(p-2)*a^2=a^p := by
    rw [←Real.rpow_natCast,←Real.rpow_add ha]
    congr 1
    push_cast
    ring
  have dx : x-a=a*(t-1) := by rw [mul_sub,mul_one,identity]
  have linear : p*a^(p-1)*(x-a)=a^p*(p*(t-1)) := by
    rw [dx]
    calc
      _ = (a^(p-1)*a)*(p*(t-1)) := by ring
      _ = _ := by rw [h1]
  have quadratic : (p-1)*a^(p-2)*(x-a)^2=a^p*((p-1)*(t-1)^2) := by
    rw [dx,mul_pow]
    calc
      _ = (a^(p-2)*a^2)*((p-1)*(t-1)^2) := by ring
      _ = _ := by rw [h2]
  rw [linear,quadratic]
  calc
    _ = a^p*(1+p*(t-1)+(p-1)*(t-1)^2) := by ring
    _ ≤ a^p*t^p := mul_le_mul_of_nonneg_left poly (Real.rpow_nonneg ha.le _)
    _ = _ := by rw [←Real.mul_rpow ha.le t₀,identity]

private theorem pair_overlap_mono {p b : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b) :
    MonotoneOn (fun a : ℝ => ((a+b)^p+(a-b)^p)/2-a^p-b^p) (Ici b) := by
  let F (x : ℝ) := ((x+b)^p+(x-b)^p)/2-x^p-b^p
  let D (x : ℝ) := (p*(x+b)^(p-1)+p*(x-b)^(p-1))/2-p*x^(p-1)
  have derivatives (x : ℝ) : HasDerivAt F (D x) x := by
    have one : 1 ≤ p := by linarith only [hp]
    have base (y : ℝ) : HasDerivAt (fun z : ℝ => z^p) (p*y^(p-1)) y :=
      Real.hasDerivAt_rpow_const (Or.inr one)
    have plus := (base (x+b)).comp x ((hasDerivAt_id x).add_const b)
    have minus := (base (x-b)).comp x ((hasDerivAt_id x).sub_const b)
    simpa only [F,D,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq,mul_one] using
      ((((plus.add minus).div_const 2).sub (base x)).sub_const (b^p))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
    (fun x _ ↦ (derivatives x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (derivatives x).hasDerivWithinAt)
  intro x hx
  have bx : b ≤ x := interior_subset hx
  have convex := convexOn_rpow (show 1 ≤ p-1 by linarith only [hp])
  have jensen := convex.2 (show x+b ∈ Ici (0 : ℝ) by
      exact Set.mem_Ici.mpr (by linarith only [hb,bx]))
    (show x-b ∈ Ici (0 : ℝ) from sub_nonneg.mpr bx) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)+(1/2)=1)
  simp only [smul_eq_mul,show (1/2 : ℝ)*(x+b)+(1/2)*(x-b)=x by ring] at jensen
  have scaled := mul_le_mul_of_nonneg_left jensen (show 0 ≤ p by linarith only [hp])
  dsimp only [D]
  linarith only [scaled]

/-- The two-entry Walsh overlap is smallest when the larger entry equals the smaller. -/
private theorem walsh_pair_overlap_of_nonneg {p a b c : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b) (ordered : b ≤ a) :
    ((2 : ℝ)^(p-1)-2)*b^p ≤ endpointWalshPowerMean p a b c-(a^p+b^p+|c|^p) := by
  let F (x : ℝ) := ((x+b)^p+(x-b)^p)/2-x^p-b^p
  let D (x : ℝ) := (p*(x+b)^(p-1)+p*(x-b)^(p-1))/2-p*x^(p-1)
  have pOne : 1 ≤ p := by linarith only [hp]
  have derivative (x : ℝ) : HasDerivAt F (D x) x := by
    have base (y : ℝ) : HasDerivAt (fun z : ℝ => z^p) (p*y^(p-1)) y :=
      Real.hasDerivAt_rpow_const (Or.inr pOne)
    have plus := (base (x+b)).comp x ((hasDerivAt_id x).add_const b)
    have minus := (base (x-b)).comp x ((hasDerivAt_id x).sub_const b)
    simpa only [F,D,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq,mul_one] using
      ((((plus.add minus).div_const 2).sub (base x)).sub_const (b^p))
  have mono : MonotoneOn F (Ici b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
      (fun x _ ↦ (derivative x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (derivative x).hasDerivWithinAt)
    intro x hx
    have bx : b ≤ x := interior_subset hx
    have lo : 0 ≤ x-b := by linarith only [bx]
    have hi : 0 ≤ x+b := by linarith only [hb,bx]
    have convex := convexOn_rpow (show 1 ≤ p-1 by linarith only [hp])
    have jensen := convex.2 (show x+b ∈ Ici (0 : ℝ) from hi)
      (show x-b ∈ Ici (0 : ℝ) from lo) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)+(1/2)=1)
    simp only [smul_eq_mul,show (1/2 : ℝ)*(x+b)+(1/2)*(x-b)=x by ring] at jensen
    have scaled := mul_le_mul_of_nonneg_left jensen (show 0 ≤ p by linarith only [hp])
    dsimp only [D]
    linarith only [scaled]
  have diagonal : F b = ((2 : ℝ)^(p-1)-2)*b^p := by
    dsimp [F]
    rw [sub_self,Real.zero_rpow (by linarith only [hp] : p ≠ 0),add_zero,
      show b+b=2*b by ring,Real.mul_rpow (by norm_num) hb,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2),Real.rpow_one]
    ring
  have comparison := mono (Set.mem_Ici.mpr (le_refl b)) (Set.mem_Ici.mpr ordered) ordered
  rw [diagonal] at comparison
  have split := walsh_split_last p a b c
  have plus := pairPowerMean_ge hp (a+b) c
  have minus := pairPowerMean_ge hp (a-b) c
  rw [abs_of_nonneg (by linarith only [hb,ordered] : 0 ≤ a+b)] at plus
  rw [abs_of_nonneg (sub_nonneg.mpr ordered)] at minus
  dsimp only [F] at comparison
  linarith only [comparison,split,plus,minus]

private theorem walsh_power_mean_abs_entries (p a b c : ℝ) :
    endpointWalshPowerMean p |a| |b| |c| = endpointWalshPowerMean p a b c := by
  calc
    endpointWalshPowerMean p |a| |b| |c| = endpointWalshPowerMean p a |b| |c| :=
      walshPowerMean_abs p a |b| |c|
    _ = endpointWalshPowerMean p |b| a |c| := walshPowerMean_swap01 p a |b| |c|
    _ = endpointWalshPowerMean p b a |c| := walshPowerMean_abs p b a |c|
    _ = endpointWalshPowerMean p a b |c| := walshPowerMean_swap01 p b a |c|
    _ = endpointWalshPowerMean p |c| b a := walshPowerMean_swap02 p a b |c|
    _ = endpointWalshPowerMean p c b a := walshPowerMean_abs p c b a
    _ = endpointWalshPowerMean p a b c := walshPowerMean_swap02 p c b a

/-- Taking entrywise absolute values preserves the full excess Walsh column moment. -/
private theorem activationWalshColumnGap_abs_entries (p : ℝ) (a : Fin 3 → ℝ) :
    activationWalshColumnGap p (fun i => |a i|) = activationWalshColumnGap p a := by
  unfold activationWalshColumnGap
  simp only [abs_abs, walsh_power_mean_abs_entries]

private theorem lpNorm_abs_entries (p : ℝ) (a : Fin 3 → ℝ) : lpNorm p (fun i => |a i|) = lpNorm p a := by
  unfold lpNorm
  simp only [Real.norm_eq_abs, abs_abs]

private theorem ordered_pair_abs_le_top {p K A d : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p K A d (pairOrbitRow P) orders signs) (i t : Fin 3) :
    |P i t| ≤ |P i (orders i 0)| := by
  obtain ⟨s,rfl⟩ := (chart.permutation i).2 t
  have abs_signed (h : Fin 3) : |signedPair (pairOrbitRow P) signs i h| = |P i h| := by
    rw [signedPair, pairOrbit_pair_eq,abs_mul]
    cases signs i h <;> simp [signValue]
  have order := chart.ordered i
  have nonneg (h : Fin 3) : 0 ≤ signedPair (pairOrbitRow P) signs i (orders i h) := by
    fin_cases h
    · exact order.1.trans (order.2.1.trans order.2.2)
    · exact order.1.trans order.2.1
    · exact order.1
  rw [←abs_signed (orders i s),←abs_signed (orders i 0),abs_of_nonneg (nonneg s),abs_of_nonneg (nonneg 0)]
  fin_cases s
  · exact le_rfl
  · exact order.2.2
  · exact order.2.1.trans order.2.2

private theorem overlap_ratio_of_cell {a b p L T A B : ℝ} (ha : a ≤ p) (hb : p ≤ b)
    (left : L ≤ (87/40 : ℝ)^a) (tail : T ≤ (7/40 : ℝ)^b)
    (right : (47/40 : ℝ)^b ≤ A) (pow : (2 : ℝ)^(b-1) ≤ B)
    (margin : (61/50 : ℝ)*(B-2) ≤ (L+T)/2-A-1) :
    (61/50 : ℝ)*((2 : ℝ)^(p-1)-2) ≤
      (((87/40 : ℝ)^p+(7/40 : ℝ)^p)/2-(47/40 : ℝ)^p-1) := by
  have lower := left.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 87/40) ha)
  have lowerTail := tail.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 7/40)
    (by norm_num : (7/40 : ℝ) ≤ 1) hb)
  have upper := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 47/40) hb).trans right
  have upperPow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (sub_le_sub_right hb 1)).trans pow
  linarith only [margin,lower,lowerTail,upper,upperPow]

/-- Weighted Jensen after assigning all available extra cost to one row. -/
private theorem dominant_weighted_power {p η M c : ℝ} (hp : 2 ≤ p) (η₀ : 0 < η)
    (hM : 0 < M) (h : Fin 3) (z : Fin 3 → ℝ) (hz : ∀ i,0 ≤ z i)
    (mass : M < ∑ i,z i) (factor : (1/η)^(p-1) ≤ 1+c) :
    (2+η)*(M/(2+η))^p < c*(z h)^p + ∑ i,(z i)^p := by
  let m := M/(2+η)
  let d := p*m^(p-1)
  have η₂ : 0 < 2+η := by linarith only [η₀]
  have m₀ : 0 < m := div_pos hM η₂
  have d₀ : 0 < d := mul_pos (by linarith only [hp]) (Real.rpow_pos_of_pos m₀ _)
  have tangent (x : ℝ) (hx : 0 ≤ x) : m^p+d*(x-m) ≤ x^p := by
    have pen : 0 ≤ (p-1)*m^(p-2)*(x-m)^2 :=
      mul_nonneg (mul_nonneg (by linarith only [hp]) (Real.rpow_nonneg m₀.le _)) (sq_nonneg _)
    dsimp only [d]
    linarith only [pen,tangent_power_quadratic hp m₀ hx]
  have special : η*m^p+d*(z h-η*m) ≤ (1+c)*(z h)^p := by
    have inv : 0 < 1/η := by positivity
    have bound := mul_le_mul_of_nonneg_left (tangent ((1/η)*z h) (mul_nonneg inv.le (hz _))) η₀.le
    rw [Real.mul_rpow inv.le (hz h),show p=(p-1)+1 by ring] at bound
    rw [Real.rpow_add inv, Real.rpow_one, show p-1+1=p by ring] at bound
    have upper := mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg (hz h) p)
    refine le_trans ?_ upper
    convert bound using 1 <;> field_simp [η₀.ne']
  have each (i : Fin 3) : m^p+d*(z i-m)+(if i=h then (η-1)*(m^p-d*m) else 0) ≤
      (z i)^p+(if i=h then c*(z h)^p else 0) := by
    by_cases eq : i=h
    · subst i
      simp only [if_true]
      linarith only [special]
    · simpa only [if_neg eq,add_zero] using tangent (z i) (hz i)
  have total := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at total
  have param : M = (2+η)*m := (mul_div_cancel₀ M η₂.ne').symm
  rw [param] at mass
  have strong := mul_lt_mul_of_pos_left mass d₀
  change (2+η)*m^p < _
  linarith only [total,strong]

private theorem dominant_walsh_column {p a b c : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b)
    (ratio : (47/40 : ℝ)*b ≤ a)
    (ratioOverlap : (61/50 : ℝ)*((2 : ℝ)^(p-1)-2) ≤
      (((87/40 : ℝ)^p+(7/40 : ℝ)^p)/2-(47/40 : ℝ)^p-1)) :
    (61/50 : ℝ)*((2 : ℝ)^(p-1)-2)*b^p ≤ endpointWalshPowerMean p a b c-(a^p+b^p+|c|^p) := by
  let F (x : ℝ) := ((x+b)^p+(x-b)^p)/2-x^p-b^p
  have low : b ≤ (47/40 : ℝ)*b := by linarith only [hb]
  have ordered : b ≤ a := low.trans ratio
  have mono : F ((47/40 : ℝ)*b) ≤ F a :=
    pair_overlap_mono hp hb (Set.mem_Ici.mpr low) (Set.mem_Ici.mpr ordered) ratio
  have factor : F ((47/40 : ℝ)*b) =
      (((87/40 : ℝ)^p+(7/40 : ℝ)^p)/2-(47/40 : ℝ)^p-1)*b^p := by
    dsimp only [F]
    rw [show (47/40 : ℝ)*b+b=(87/40 : ℝ)*b by ring,
      show (47/40 : ℝ)*b-b=(7/40 : ℝ)*b by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 87/40) hb,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7/40) hb,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 47/40) hb]
    ring
  have lower := (mul_le_mul_of_nonneg_right ratioOverlap (Real.rpow_nonneg hb _)).trans (factor.symm.trans_le mono)
  have split := walsh_split_last p a b c
  have plus := pairPowerMean_ge hp (a+b) c
  have minus := pairPowerMean_ge hp (a-b) c
  rw [abs_of_nonneg (by linarith only [hb,ordered] : 0 ≤ a+b)] at plus
  rw [abs_of_nonneg (sub_nonneg.mpr ordered)] at minus
  dsimp only [F] at lower
  linarith only [lower,split,plus,minus]

/-- Summation by parts makes it sufficient to bound the first three cumulative masses.
The comparison vector need not itself be sorted. -/
private theorem sorted_four_power_majorant {p U V W T : ℝ} (hp : 2 ≤ p)
    (w : Fin 4 → ℝ) (order : Antitone w) (mass : (∑ i,w i)=1) (pos : 0 < w 3)
    (first : w 0 ≤ U) (second : w 0 + w 1 ≤ U + V) (last : T ≤ w 3)
    (sum : U+V+W+T=1) (nonnegU : 0 ≤ U) (nonnegV : 0 ≤ V)
    (nonnegW : 0 ≤ W) (nonnegT : 0 ≤ T) :
    (1/4 : ℝ)*(∑ h,(2*w h)^p) ≤ ((2*U)^p+(2*V)^p+(2*W)^p+(2*T)^p)/4 := by
  let d (i : Fin 4) := 2*p*(2*w i)^(p-1)
  have positive (i : Fin 4) : 0 < 2*w i :=
    mul_pos (by norm_num) (pos.trans_le (order (Fin.le_last i)))
  have anti : Antitone d := by
    intro i j ij
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (positive j).le
      (mul_le_mul_of_nonneg_left (order ij) (by norm_num)) (by linarith only [hp]))
      (by linarith only [hp])
  have tangent (i : Fin 4) (x : ℝ) (hx : 0 ≤ x) :
      (2*w i)^p + d i * (x-w i) ≤ (2*x)^p := by
    have pen : 0 ≤ (p-1)*(2*w i)^(p-2)*(2*x-2*w i)^2 :=
      mul_nonneg (mul_nonneg (by linarith only [hp]) (Real.rpow_nonneg (positive i).le _)) (sq_nonneg _)
    dsimp only [d]
    linarith only [pen,tangent_power_quadratic hp (positive i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx)]
  have firstGain := mul_nonneg (sub_nonneg.mpr (anti (by decide : (0:Fin 4) ≤ 1))) (sub_nonneg.mpr first)
  have secondGain := mul_nonneg (sub_nonneg.mpr (anti (by decide : (1:Fin 4) ≤ 2))) (sub_nonneg.mpr second)
  have lastGain := mul_nonneg (sub_nonneg.mpr (anti (by decide : (2:Fin 4) ≤ 3))) (sub_nonneg.mpr last)
  rw [Fin.sum_univ_four] at mass ⊢
  have conserve : d 2 * (U+V+W+T) = d 2 * (w 0+w 1+w 2+w 3) := by rw [sum,mass]
  linarith only [firstGain,secondGain,lastGain,conserve,tangent 0 U nonnegU,tangent 1 V nonnegV,
    tangent 2 W nonnegW,tangent 3 T nonnegT]

/-- Exact endpoint powers bound the unequal repeated-top contribution on the entire band. -/
private theorem dominant_ratio_lower_271 {p : ℝ} (ha : (677/250 : ℝ) ≤ p) (hb : p ≤ 29/10) :
    (61/50 : ℝ)*((2 : ℝ)^(p-1)-2) ≤
      (((87/40 : ℝ)^p+(7/40 : ℝ)^p)/2-(47/40 : ℝ)^p-1) := by
  rcases le_or_gt p (271/100 : ℝ) with initialEnd | initialStart
  · exact overlap_ratio_of_cell (a := (677/250 : ℝ)) (b := (271/100 : ℝ)) ha initialEnd
      (L := (8200487/1000000 : ℝ)) (T := (8884/1000000 : ℝ)) (A := (1548113/1000000 : ℝ)) (B := (3271609/1000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(8200487/1000000 : ℝ)) (by norm_num) 677 250 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(8884/1000000 : ℝ)) (by norm_num) 271 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(1548113/1000000 : ℝ)) (by norm_num) (by norm_num) 271 100 (by decide) (by norm_num)))
      (by simpa only [show (271/100 : ℝ)-1=(171/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(3271609/1000000 : ℝ)) (by norm_num) (by norm_num) 171 100 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (407/150 : ℝ) with hi0 | lo0
  · exact overlap_ratio_of_cell (a := (271/100 : ℝ)) (b := (407/150 : ℝ)) initialStart.le hi0
      (L := (16426483/2000000 : ℝ)) (T := (8833/1000000 : ℝ)) (A := (15489453/10000000 : ℝ)) (B := (409897/125000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(16426483/2000000 : ℝ)) (by norm_num) 271 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(8833/1000000 : ℝ)) (by norm_num) 407 150 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15489453/10000000 : ℝ)) (by norm_num) (by norm_num) 407 150 (by decide) (by norm_num)))
      (by simpa only [show (407/150 : ℝ)-1=(257/150 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(409897/125000 : ℝ)) (by norm_num) (by norm_num) 257 150 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (163/60 : ℝ) with hi1 | lo1
  · exact overlap_ratio_of_cell (a := (407/150 : ℝ)) (b := (163/60 : ℝ)) lo0.le hi1
      (L := (41172711/5000000 : ℝ)) (T := (43909/5000000 : ℝ)) (A := (7748891/5000000 : ℝ)) (B := (32867613/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(41172711/5000000 : ℝ)) (by norm_num) 407 150 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(43909/5000000 : ℝ)) (by norm_num) 163 60 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7748891/5000000 : ℝ)) (by norm_num) (by norm_num) 163 60 (by decide) (by norm_num)))
      (by simpa only [show (163/60 : ℝ)-1=(103/60 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(32867613/10000000 : ℝ)) (by norm_num) (by norm_num) 103 60 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (68/25 : ℝ) with hi2 | lo2
  · exact overlap_ratio_of_cell (a := (163/60 : ℝ)) (b := (68/25 : ℝ)) lo1.le hi2
      (L := (82558981/10000000 : ℝ)) (T := (87309/10000000 : ℝ)) (A := (3101223/2000000 : ℝ)) (B := (32943641/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(82558981/10000000 : ℝ)) (by norm_num) 163 60 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(87309/10000000 : ℝ)) (by norm_num) 68 25 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(3101223/2000000 : ℝ)) (by norm_num) (by norm_num) 68 25 (by decide) (by norm_num)))
      (by simpa only [show (68/25 : ℝ)-1=(43/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(32943641/10000000 : ℝ)) (by norm_num) (by norm_num) 43 25 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (817/300 : ℝ) with hi3 | lo3
  · exact overlap_ratio_of_cell (a := (68/25 : ℝ)) (b := (817/300 : ℝ)) lo2.le hi3
      (L := (41386547/5000000 : ℝ)) (T := (21701/2500000 : ℝ)) (A := (15514453/10000000 : ℝ)) (B := (6603969/2000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(41386547/5000000 : ℝ)) (by norm_num) 68 25 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(21701/2500000 : ℝ)) (by norm_num) 817 300 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15514453/10000000 : ℝ)) (by norm_num) (by norm_num) 817 300 (by decide) (by norm_num)))
      (by simpa only [show (817/300 : ℝ)-1=(517/300 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(6603969/2000000 : ℝ)) (by norm_num) (by norm_num) 517 300 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (409/150 : ℝ) with hi4 | lo4
  · exact overlap_ratio_of_cell (a := (817/300 : ℝ)) (b := (409/150 : ℝ)) lo3.le hi4
      (L := (41493881/5000000 : ℝ)) (T := (86301/10000000 : ℝ)) (A := (3104559/2000000 : ℝ)) (B := (1323849/400000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(41493881/5000000 : ℝ)) (by norm_num) 817 300 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(86301/10000000 : ℝ)) (by norm_num) 409 150 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(3104559/2000000 : ℝ)) (by norm_num) (by norm_num) 409 150 (by decide) (by norm_num)))
      (by simpa only [show (409/150 : ℝ)-1=(259/150 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(1323849/400000 : ℝ)) (by norm_num) (by norm_num) 259 150 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (273/100 : ℝ) with hi5 | lo5
  · exact overlap_ratio_of_cell (a := (409/150 : ℝ)) (b := (273/100 : ℝ)) lo4.le hi5
      (L := (83202987/10000000 : ℝ)) (T := (85801/10000000 : ℝ)) (A := (7765571/5000000 : ℝ)) (B := (16586391/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(83202987/10000000 : ℝ)) (by norm_num) 409 150 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(85801/10000000 : ℝ)) (by norm_num) 273 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7765571/5000000 : ℝ)) (by norm_num) (by norm_num) 273 100 (by decide) (by norm_num)))
      (by simpa only [show (273/100 : ℝ)-1=(173/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(16586391/5000000 : ℝ)) (by norm_num) (by norm_num) 173 100 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (41/15 : ℝ) with hi6 | lo6
  · exact overlap_ratio_of_cell (a := (273/100 : ℝ)) (b := (41/15 : ℝ)) lo5.le hi6
      (L := (8341877/1000000 : ℝ)) (T := (10663/1250000 : ℝ)) (A := (15539493/10000000 : ℝ)) (B := (8312379/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(8341877/1000000 : ℝ)) (by norm_num) 273 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(10663/1250000 : ℝ)) (by norm_num) 41 15 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15539493/10000000 : ℝ)) (by norm_num) (by norm_num) 41 15 (by decide) (by norm_num)))
      (by simpa only [show (41/15 : ℝ)-1=(26/15 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(8312379/2500000 : ℝ)) (by norm_num) (by norm_num) 26 15 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (821/300 : ℝ) with hi7 | lo7
  · exact overlap_ratio_of_cell (a := (41/15 : ℝ)) (b := (821/300 : ℝ)) lo6.le hi7
      (L := (10454389/1250000 : ℝ)) (T := (8481/1000000 : ℝ)) (A := (15547849/10000000 : ℝ)) (B := (8331607/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(10454389/1250000 : ℝ)) (by norm_num) 41 15 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(8481/1000000 : ℝ)) (by norm_num) 821 300 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15547849/10000000 : ℝ)) (by norm_num) (by norm_num) 821 300 (by decide) (by norm_num)))
      (by simpa only [show (821/300 : ℝ)-1=(521/300 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(8331607/2500000 : ℝ)) (by norm_num) (by norm_num) 521 300 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (137/50 : ℝ) with hi8 | lo8
  · exact overlap_ratio_of_cell (a := (821/300 : ℝ)) (b := (137/50 : ℝ)) lo7.le hi8
      (L := (5240751/625000 : ℝ)) (T := (42159/5000000 : ℝ)) (A := (15556209/10000000 : ℝ)) (B := (33403517/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(5240751/625000 : ℝ)) (by norm_num) 821 300 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(42159/5000000 : ℝ)) (by norm_num) 137 50 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15556209/10000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
      (by simpa only [show (137/50 : ℝ)-1=(87/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(33403517/10000000 : ℝ)) (by norm_num) (by norm_num) 87 50 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (549/200 : ℝ) with hi9 | lo9
  · exact overlap_ratio_of_cell (a := (137/50 : ℝ)) (b := (549/200 : ℝ)) lo8.le hi9
      (L := (42034741/5000000 : ℝ)) (T := (83587/10000000 : ℝ)) (A := (7784379/5000000 : ℝ)) (B := (16759743/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(42034741/5000000 : ℝ)) (by norm_num) 137 50 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(83587/10000000 : ℝ)) (by norm_num) 549 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7784379/5000000 : ℝ)) (by norm_num) (by norm_num) 549 200 (by decide) (by norm_num)))
      (by simpa only [show (549/200 : ℝ)-1=(349/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(16759743/5000000 : ℝ)) (by norm_num) (by norm_num) 349 200 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (11/4 : ℝ) with hi10 | lo10
  · exact overlap_ratio_of_cell (a := (549/200 : ℝ)) (b := (11/4 : ℝ)) lo9.le hi10
      (L := (4219837/500000 : ℝ)) (T := (82861/10000000 : ℝ)) (A := (3895329/2500000 : ℝ)) (B := (33635857/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(4219837/500000 : ℝ)) (by norm_num) 549 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(82861/10000000 : ℝ)) (by norm_num) 11 4 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(3895329/2500000 : ℝ)) (by norm_num) (by norm_num) 11 4 (by decide) (by norm_num)))
      (by simpa only [show (11/4 : ℝ)-1=(7/4 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(33635857/10000000 : ℝ)) (by norm_num) (by norm_num) 7 4 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (551/200 : ℝ) with hi11 | lo11
  · exact overlap_ratio_of_cell (a := (11/4 : ℝ)) (b := (551/200 : ℝ)) lo10.le hi11
      (L := (84725271/10000000 : ℝ)) (T := (41071/5000000 : ℝ)) (A := (3118777/2000000 : ℝ)) (B := (4219079/1250000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(84725271/10000000 : ℝ)) (by norm_num) 11 4 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(41071/5000000 : ℝ)) (by norm_num) 551 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(3118777/2000000 : ℝ)) (by norm_num) (by norm_num) 551 200 (by decide) (by norm_num)))
      (by simpa only [show (551/200 : ℝ)-1=(351/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(4219079/1250000 : ℝ)) (by norm_num) (by norm_num) 351 200 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (69/25 : ℝ) with hi12 | lo12
  · exact overlap_ratio_of_cell (a := (551/200 : ℝ)) (b := (69/25 : ℝ)) lo11.le hi12
      (L := (85055081/10000000 : ℝ)) (T := (8143/1000000 : ℝ)) (A := (243851/156250 : ℝ)) (B := (33869813/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(85055081/10000000 : ℝ)) (by norm_num) 551 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(8143/1000000 : ℝ)) (by norm_num) 69 25 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(243851/156250 : ℝ)) (by norm_num) (by norm_num) 69 25 (by decide) (by norm_num)))
      (by simpa only [show (69/25 : ℝ)-1=(44/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(33869813/10000000 : ℝ)) (by norm_num) (by norm_num) 44 25 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (553/200 : ℝ) with hi13 | lo13
  · exact overlap_ratio_of_cell (a := (69/25 : ℝ)) (b := (553/200 : ℝ)) lo12.le hi13
      (L := (3415447/400000 : ℝ)) (T := (80723/10000000 : ℝ)) (A := (7809527/5000000 : ℝ)) (B := (169937/50000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(3415447/400000 : ℝ)) (by norm_num) 69 25 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(80723/10000000 : ℝ)) (by norm_num) 553 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7809527/5000000 : ℝ)) (by norm_num) (by norm_num) 553 200 (by decide) (by norm_num)))
      (by simpa only [show (553/200 : ℝ)-1=(353/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(169937/50000 : ℝ)) (by norm_num) (by norm_num) 353 200 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (277/100 : ℝ) with hi14 | lo14
  · exact overlap_ratio_of_cell (a := (553/200 : ℝ)) (b := (277/100 : ℝ)) lo13.le hi14
      (L := (42859279/5000000 : ℝ)) (T := (80023/10000000 : ℝ)) (A := (15631653/10000000 : ℝ)) (B := (8526349/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(42859279/5000000 : ℝ)) (by norm_num) 553 200 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(80023/10000000 : ℝ)) (by norm_num) 277 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15631653/10000000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
      (by simpa only [show (277/100 : ℝ)-1=(177/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(8526349/2500000 : ℝ)) (by norm_num) (by norm_num) 177 100 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (111/40 : ℝ) with hi15 | lo15
  · exact overlap_ratio_of_cell (a := (277/100 : ℝ)) (b := (111/40 : ℝ)) lo14.le hi15
      (L := (43026117/5000000 : ℝ)) (T := (2479/312500 : ℝ)) (A := (7822131/5000000 : ℝ)) (B := (17111901/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(43026117/5000000 : ℝ)) (by norm_num) 277 100 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(2479/312500 : ℝ)) (by norm_num) 111 40 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7822131/5000000 : ℝ)) (by norm_num) (by norm_num) 111 40 (by decide) (by norm_num)))
      (by simpa only [show (111/40 : ℝ)-1=(71/40 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(17111901/5000000 : ℝ)) (by norm_num) (by norm_num) 71 40 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (89/32 : ℝ) with hi16 | lo16
  · exact overlap_ratio_of_cell (a := (111/40 : ℝ)) (b := (89/32 : ℝ)) lo15.le hi16
      (L := (8638721/1000000 : ℝ)) (T := (78469/10000000 : ℝ)) (A := (15660039/10000000 : ℝ)) (B := (17186193/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(8638721/1000000 : ℝ)) (by norm_num) 111 40 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(78469/10000000 : ℝ)) (by norm_num) 89 32 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15660039/10000000 : ℝ)) (by norm_num) (by norm_num) 89 32 (by decide) (by norm_num)))
      (by simpa only [show (89/32 : ℝ)-1=(57/32 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(17186193/5000000 : ℝ)) (by norm_num) (by norm_num) 57 32 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (223/80 : ℝ) with hi17 | lo17
  · exact overlap_ratio_of_cell (a := (89/32 : ℝ)) (b := (223/80 : ℝ)) lo16.le hi17
      (L := (21701941/2500000 : ℝ)) (T := (77619/10000000 : ℝ)) (A := (15675831/10000000 : ℝ)) (B := (2157601/625000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(21701941/2500000 : ℝ)) (by norm_num) 89 32 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(77619/10000000 : ℝ)) (by norm_num) 223 80 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15675831/10000000 : ℝ)) (by norm_num) (by norm_num) 223 80 (by decide) (by norm_num)))
      (by simpa only [show (223/80 : ℝ)-1=(143/80 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(2157601/625000 : ℝ)) (by norm_num) (by norm_num) 143 80 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (447/160 : ℝ) with hi18 | lo18
  · exact overlap_ratio_of_cell (a := (223/80 : ℝ)) (b := (447/160 : ℝ)) lo17.le hi18
      (L := (17446073/2000000 : ℝ)) (T := (38389/5000000 : ℝ)) (A := (15691639/10000000 : ℝ)) (B := (17335747/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(17446073/2000000 : ℝ)) (by norm_num) 223 80 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(38389/5000000 : ℝ)) (by norm_num) 447 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15691639/10000000 : ℝ)) (by norm_num) (by norm_num) 447 160 (by decide) (by norm_num)))
      (by simpa only [show (447/160 : ℝ)-1=(287/160 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(17335747/5000000 : ℝ)) (by norm_num) (by norm_num) 287 160 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (14/5 : ℝ) with hi19 | lo19
  · exact overlap_ratio_of_cell (a := (447/160 : ℝ)) (b := (14/5 : ℝ)) lo18.le hi19
      (L := (87655023/10000000 : ℝ)) (T := (37973/5000000 : ℝ)) (A := (15707463/10000000 : ℝ)) (B := (34822023/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(87655023/10000000 : ℝ)) (by norm_num) 447 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(37973/5000000 : ℝ)) (by norm_num) 14 5 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15707463/10000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
      (by simpa only [show (14/5 : ℝ)-1=(9/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(34822023/10000000 : ℝ)) (by norm_num) (by norm_num) 9 5 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (449/160 : ℝ) with hi20 | lo20
  · exact overlap_ratio_of_cell (a := (14/5 : ℝ)) (b := (449/160 : ℝ)) lo19.le hi20
      (L := (88081749/10000000 : ℝ)) (T := (75123/10000000 : ℝ)) (A := (15723303/10000000 : ℝ)) (B := (6994641/2000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(88081749/10000000 : ℝ)) (by norm_num) 14 5 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(75123/10000000 : ℝ)) (by norm_num) 449 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15723303/10000000 : ℝ)) (by norm_num) (by norm_num) 449 160 (by decide) (by norm_num)))
      (by simpa only [show (449/160 : ℝ)-1=(289/160 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(6994641/2000000 : ℝ)) (by norm_num) (by norm_num) 289 160 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (45/16 : ℝ) with hi21 | lo21
  · exact overlap_ratio_of_cell (a := (449/160 : ℝ)) (b := (45/16 : ℝ)) lo20.le hi21
      (L := (11063819/1250000 : ℝ)) (T := (74309/10000000 : ℝ)) (A := (15739159/10000000 : ℝ)) (B := (8781261/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(11063819/1250000 : ℝ)) (by norm_num) 449 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(74309/10000000 : ℝ)) (by norm_num) 45 16 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15739159/10000000 : ℝ)) (by norm_num) (by norm_num) 45 16 (by decide) (by norm_num)))
      (by simpa only [show (45/16 : ℝ)-1=(29/16 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(8781261/2500000 : ℝ)) (by norm_num) (by norm_num) 29 16 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (451/160 : ℝ) with hi22 | lo22
  · exact overlap_ratio_of_cell (a := (45/16 : ℝ)) (b := (451/160 : ℝ)) lo21.le hi22
      (L := (88941443/10000000 : ℝ)) (T := (2297/312500 : ℝ)) (A := (15755031/10000000 : ℝ)) (B := (35277541/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(88941443/10000000 : ℝ)) (by norm_num) 45 16 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(2297/312500 : ℝ)) (by norm_num) 451 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15755031/10000000 : ℝ)) (by norm_num) (by norm_num) 451 160 (by decide) (by norm_num)))
      (by simpa only [show (451/160 : ℝ)-1=(291/160 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(35277541/10000000 : ℝ)) (by norm_num) (by norm_num) 291 160 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (113/40 : ℝ) with hi23 | lo23
  · exact overlap_ratio_of_cell (a := (451/160 : ℝ)) (b := (113/40 : ℝ)) lo22.le hi23
      (L := (89374431/10000000 : ℝ)) (T := (18177/2500000 : ℝ)) (A := (7885459/5000000 : ℝ)) (B := (35430701/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(89374431/10000000 : ℝ)) (by norm_num) 451 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(18177/2500000 : ℝ)) (by norm_num) 113 40 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7885459/5000000 : ℝ)) (by norm_num) (by norm_num) 113 40 (by decide) (by norm_num)))
      (by simpa only [show (113/40 : ℝ)-1=(73/40 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(35430701/10000000 : ℝ)) (by norm_num) (by norm_num) 73 40 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (907/320 : ℝ) with hi24 | lo24
  · exact overlap_ratio_of_cell (a := (113/40 : ℝ)) (b := (907/320 : ℝ)) lo23.le hi24
      (L := (89809527/10000000 : ℝ)) (T := (71529/10000000 : ℝ)) (A := (789739/500000 : ℝ)) (B := (35661689/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(89809527/10000000 : ℝ)) (by norm_num) 113 40 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(71529/10000000 : ℝ)) (by norm_num) 907 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(789739/500000 : ℝ)) (by norm_num) (by norm_num) 907 320 (by decide) (by norm_num)))
      (by simpa only [show (907/320 : ℝ)-1=(587/320 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(35661689/10000000 : ℝ)) (by norm_num) (by norm_num) 587 320 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (91/32 : ℝ) with hi25 | lo25
  · exact overlap_ratio_of_cell (a := (907/320 : ℝ)) (b := (91/32 : ℝ)) lo24.le hi25
      (L := (45233073/5000000 : ℝ)) (T := (7037/1000000 : ℝ)) (A := (7909339/5000000 : ℝ)) (B := (17947091/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(45233073/5000000 : ℝ)) (by norm_num) 907 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(7037/1000000 : ℝ)) (by norm_num) 91 32 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(7909339/5000000 : ℝ)) (by norm_num) (by norm_num) 91 32 (by decide) (by norm_num)))
      (by simpa only [show (91/32 : ℝ)-1=(59/32 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(17947091/5000000 : ℝ)) (by norm_num) (by norm_num) 59 32 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (913/320 : ℝ) with hi26 | lo26
  · exact overlap_ratio_of_cell (a := (91/32 : ℝ)) (b := (913/320 : ℝ)) lo25.le hi26
      (L := (45563783/5000000 : ℝ)) (T := (69229/10000000 : ℝ)) (A := (15842613/10000000 : ℝ)) (B := (36128191/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(45563783/5000000 : ℝ)) (by norm_num) 91 32 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(69229/10000000 : ℝ)) (by norm_num) 913 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15842613/10000000 : ℝ)) (by norm_num) (by norm_num) 913 320 (by decide) (by norm_num)))
      (by simpa only [show (913/320 : ℝ)-1=(593/320 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(36128191/10000000 : ℝ)) (by norm_num) (by norm_num) 593 320 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (229/80 : ℝ) with hi27 | lo27
  · exact overlap_ratio_of_cell (a := (913/320 : ℝ)) (b := (229/80 : ℝ)) lo26.le hi27
      (L := (45896911/5000000 : ℝ)) (T := (68107/10000000 : ℝ)) (A := (15866583/10000000 : ℝ)) (B := (18181863/5000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(45896911/5000000 : ℝ)) (by norm_num) 913 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(68107/10000000 : ℝ)) (by norm_num) 229 80 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15866583/10000000 : ℝ)) (by norm_num) (by norm_num) 229 80 (by decide) (by norm_num)))
      (by simpa only [show (229/80 : ℝ)-1=(149/80 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(18181863/5000000 : ℝ)) (by norm_num) (by norm_num) 149 80 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (919/320 : ℝ) with hi28 | lo28
  · exact overlap_ratio_of_cell (a := (229/80 : ℝ)) (b := (919/320 : ℝ)) lo27.le hi28
      (L := (92464949/10000000 : ℝ)) (T := (67003/10000000 : ℝ)) (A := (1589059/1000000 : ℝ)) (B := (9150199/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(92464949/10000000 : ℝ)) (by norm_num) 229 80 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(67003/10000000 : ℝ)) (by norm_num) 919 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(1589059/1000000 : ℝ)) (by norm_num) (by norm_num) 919 320 (by decide) (by norm_num)))
      (by simpa only [show (919/320 : ℝ)-1=(599/320 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(9150199/2500000 : ℝ)) (by norm_num) (by norm_num) 599 320 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (461/160 : ℝ) with hi29 | lo29
  · exact overlap_ratio_of_cell (a := (919/320 : ℝ)) (b := (461/160 : ℝ)) lo28.le hi29
      (L := (46570491/5000000 : ℝ)) (T := (65917/10000000 : ℝ)) (A := (15914633/10000000 : ℝ)) (B := (9209853/2500000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(46570491/5000000 : ℝ)) (by norm_num) 919 320 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(65917/10000000 : ℝ)) (by norm_num) 461 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(15914633/10000000 : ℝ)) (by norm_num) (by norm_num) 461 160 (by decide) (by norm_num)))
      (by simpa only [show (461/160 : ℝ)-1=(301/160 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(9209853/2500000 : ℝ)) (by norm_num) (by norm_num) 301 160 (by decide) (by norm_num)))
      (by norm_num)
  rcases le_or_gt p (185/64 : ℝ) with hi30 | lo30
  · exact overlap_ratio_of_cell (a := (461/160 : ℝ)) (b := (185/64 : ℝ)) lo29.le hi30
      (L := (46910979/5000000 : ℝ)) (T := (64849/10000000 : ℝ)) (A := (1992339/1250000 : ℝ)) (B := (37079583/10000000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(46910979/5000000 : ℝ)) (by norm_num) 461 160 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(64849/10000000 : ℝ)) (by norm_num) 185 64 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(1992339/1250000 : ℝ)) (by norm_num) (by norm_num) 185 64 (by decide) (by norm_num)))
      (by simpa only [show (185/64 : ℝ)-1=(121/64 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(37079583/10000000 : ℝ)) (by norm_num) (by norm_num) 121 64 (by decide) (by norm_num)))
      (by norm_num)
  exact overlap_ratio_of_cell (a := (185/64 : ℝ)) (b := (29/10 : ℝ)) lo30.le hb
      (L := (94507913/10000000 : ℝ)) (T := (31899/5000000 : ℝ)) (A := (3990707/2500000 : ℝ)) (B := (933033/250000 : ℝ))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(87/40 : ℝ)) (X:=(94507913/10000000 : ℝ)) (by norm_num) 185 64 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(7/40 : ℝ)) (X:=(31899/5000000 : ℝ)) (by norm_num) 29 10 (by decide) (by norm_num)))
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(47/40 : ℝ)) (X:=(3990707/2500000 : ℝ)) (by norm_num) (by norm_num) 29 10 (by decide) (by norm_num)))
      (by simpa only [show (29/10 : ℝ)-1=(19/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(2 : ℝ)) (X:=(933033/250000 : ℝ)) (by norm_num) (by norm_num) 19 10 (by decide) (by norm_num)))
      (by norm_num)

/-- Select a largest row separately in each column. A missed row can charge its entire
power sum to the gaps. If each row is selected, the selection is a permutation.
At a shared top one row then loses. When the two entries are comparable the winner
charges its power sum. Otherwise the loser charges its winning column at the shared top. -/
private theorem positive_collision_row_allocation_271 {p : ℝ} (ha : (677/250 : ℝ) ≤ p) (hb : p ≤ 29/10)
    (P : PairSignMatrix) (pos : ∀ i j, 0 ≤ P i j) {i k j : Fin 3} (different : i ≠ k)
    (topI : ∀ t, P i t ≤ P i j) (topK : ∀ t, P k t ≤ P k j) :
    ∃ h : Fin 3, (61/100 : ℝ)*((2 : ℝ)^(p-1)-2)*lpNorm p (P h)^p ≤
      ∑ t,activationWalshColumnGap p (fun u => P u t) := by
  classical
  have hp : 2 ≤ p := by linarith only [ha]
  have hp₀ : 0 < p := by linarith only [ha]
  let C := (2 : ℝ)^(p-1)-2
  have C₀ : 0 ≤ C := by
    dsimp only [C]
    apply sub_nonneg.mpr
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp])
  let G (t : Fin 3) := activationWalshColumnGap p (fun u => P u t)
  let L (u t : Fin 3) := (61/100 : ℝ)*C*(P u t)^p
  have row (u : Fin 3) : (61/100 : ℝ)*C*lpNorm p (P u)^p = ∑ t,L u t := by
    unfold L
    rw [← Finset.mul_sum,lpNorm_rpow hp₀]
    congr 1
    exact Finset.sum_congr rfl (fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (pos u t)])
  have exists_max (t : Fin 3) : ∃ h : Fin 3, ∀ u : Fin 3, P u t ≤ P h t := by
    obtain ⟨h,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun u => P u t) Finset.univ_nonempty
    exact ⟨h,fun u => maximal u (Finset.mem_univ u)⟩
  choose f winner using exists_max
  have other : ∀ u v : Fin 3, u ≠ v → ∃ l : Fin 3, u ≠ l ∧ v ≠ l := by decide +kernel
  have full (u t : Fin 3) (miss : f t ≠ u) : C*(P u t)^p ≤ G t := by
    obtain ⟨l,vl,ul⟩ := other (f t) u miss
    unfold G
    rw [activationWalshColumnGap_order p (fun h => P h t) (f t) u l miss vl ul]
    simpa only [C,abs_of_nonneg (pos u t),abs_of_nonneg (pos (f t) t)] using
      walsh_pair_overlap_of_nonneg (c := P l t) hp (pos u t) (winner t u)
  have charge (u t : Fin 3) (miss : f t ≠ u) : L u t ≤ G t := by
    have nonneg := mul_nonneg C₀ (Real.rpow_nonneg (pos u t) p)
    unfold L
    linarith only [nonneg,full u t miss]
  by_cases onto : Function.Surjective f
  · have inj := Finite.injective_iff_surjective.mpr onto
    obtain ⟨u,lost,top⟩ : ∃ u : Fin 3, f j ≠ u ∧ ∀ t, P u t ≤ P u j := by
      by_cases h : f j = i
      · exact ⟨k,h ▸ different,topK⟩
      · exact ⟨i,h,topI⟩
    rcases le_total (P (f j) j) ((47/40 : ℝ)*P u j) with near | far
    · refine ⟨f j,?_⟩
      rw [row]
      apply Finset.sum_le_sum
      intro t _
      by_cases same : t=j
      · subst t
        have base := Real.rpow_le_rpow (pos (f j) j) near hp₀.le
        rw [Real.mul_rpow (by norm_num) (pos u j)] at base
        have factor : (47/40 : ℝ)^p ≤ (47/40 : ℝ)^3 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith only [hb])
        have power := base.trans (mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg (pos u j) _))
        have scaled := mul_le_mul_of_nonneg_left power C₀
        have nonneg := mul_nonneg C₀ (Real.rpow_nonneg (pos u j) p)
        dsimp only [L]
        linarith only [scaled,nonneg,full u j lost]
      · exact charge _ t (fun eq => same (inj eq))
    · obtain ⟨v,hv⟩ := onto u
      have vj : v ≠ j := fun eq => lost (eq ▸ hv)
      have twice : L u j + L u v ≤ G j := by
        obtain ⟨l,vl,ul⟩ := other (f j) u lost
        have bound : (61/50 : ℝ)*C*(P u j)^p ≤ G j := by
          unfold G
          rw [activationWalshColumnGap_order p (fun h => P h j) (f j) u l lost vl ul]
          simpa only [C,abs_of_nonneg (pos u j),abs_of_nonneg (pos (f j) j)] using
            dominant_walsh_column (c := P l j) hp (pos u j) far (dominant_ratio_lower_271 ha hb)
        have cost := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos u v) (top v) hp₀.le) C₀
        unfold L
        linarith only [bound,cost]
      refine ⟨u,?_⟩
      rw [row]
      have point (t : Fin 3) : L u t + (if t=j then L u v else 0) ≤
          G t + (if t=v then L u v else 0) := by
        by_cases first : t=j
        · subst t
          simpa only [if_true,if_neg vj.symm,add_zero] using twice
        by_cases second : t=v
        · subst t
          simpa only [if_neg vj,if_true,add_zero,le_add_iff_nonneg_left] using
            (show 0 ≤ G v from activationWalshColumnGap_nonneg hp _)
        simp only [if_neg first,if_neg second,add_zero]
        exact charge _ t (fun eq => second (inj (eq.trans hv.symm)))
      have summed := Finset.sum_le_sum fun t (_ : t∈Finset.univ) => point t
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        add_le_add_iff_right] at summed
      exact summed
  · unfold Function.Surjective at onto
    push Not at onto
    obtain ⟨u,miss⟩ := onto
    refine ⟨u,?_⟩
    rw [row]
    exact Finset.sum_le_sum fun t _ => charge u t (miss t)

private theorem absolute_collision_row_allocation_271 {p : ℝ} (ha : (677/250 : ℝ) ≤ p) (hb : p ≤ 29/10)
    (P : PairSignMatrix) {i k j : Fin 3} (different : i ≠ k)
    (topI : ∀ t, |P i t| ≤ |P i j|) (topK : ∀ t, |P k t| ≤ |P k j|) :
    ∃ h : Fin 3, (61/100 : ℝ)*((2 : ℝ)^(p-1)-2)*lpNorm p (P h)^p ≤
      ∑ t,activationWalshColumnGap p (fun u => P u t) := by
  let Q : PairSignMatrix := fun h t => |P h t|
  obtain ⟨h,lower⟩ := positive_collision_row_allocation_271 ha hb Q (fun h t => abs_nonneg _) different topI topK
  have gap (t : Fin 3) : activationWalshColumnGap p (fun u => Q u t) =
      activationWalshColumnGap p (fun u => P u t) := activationWalshColumnGap_abs_entries p _
  have norm : lpNorm p (Q h) = lpNorm p (P h) := lpNorm_abs_entries p (P h)
  refine ⟨h,?_⟩
  simpa only [norm,gap] using lower

/-- A common bound for every signed chart with a repeated largest coordinate.
The right side is the fourth-order Walsh average expressed using four normalized weights. -/
theorem ordered_collision_271_moment_gt {p a b M η U κ k₀ K A d : ℝ}
    {P : PairSignMatrix} {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (lo : (677/250 : ℝ) ≤ a) (ha : a ≤ p) (hb : p ≤ b) (hi : b ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p K A d (pairOrbitRow P) orders signs)
    {i k : Fin 3} (different : i ≠ k) (shared : orders i 0=orders k 0)
    (peakCap : endpointNormalizedFourWeights p P 0 ≤ U) (half : U ≤ 1/2)
    (massPosM : 0 < M) (massCap : M ≤ 2)
    (kOne : 1 ≤ k₀) (kBound : k₀ ≤ cyclicConstant p)
    (massAnchor : M ≤ 1+(k₀-1)/k₀*(1-2*U))
    (etaPos : 0 < η) (etaOne : η ≤ 1)
    (etaPower : (1/η)^(b-1) ≤ 1+(61/100 : ℝ)*((2 : ℝ)^(a-1)-2)) :
    (2+η)*(M/(2+η))^b < (1/4 : ℝ)*(∑ h,(2*endpointNormalizedFourWeights p P h)^p) := by
  have massPos : 0 < endpointFourMass p P := by
    have rowSum := chart.raw.sum
    rw [Fin.sum_univ_three] at rowSum
    unfold endpointFourMass endpointFourRows
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, lpNorm_neg]
    change 0 < lpNorm p (pairOrbitTotal P) + lpNorm p (pairOrbitRow P 0) +
      lpNorm p (pairOrbitRow P 1) + lpNorm p (pairOrbitRow P 2)
    linarith only [rowSum,lpNorm_nonneg p (pairOrbitTotal P)]
  let w := endpointNormalizedFourWeights p P
  let t := (endpointFourMass p P)⁻¹
  let R : PairSignMatrix := t • P
  have pLo := lo.trans ha
  have pHi := hb.trans hi
  have pPos : 0 < p := by linarith only [pLo]
  have ht : 0 < t := inv_pos.mpr massPos
  have totalScaled : pairOrbitTotal R = t • pairOrbitTotal P := pairOrbitTotal_smul t P
  have rowScaled (h : Fin 3) : pairOrbitRow R h = t • pairOrbitRow P h := pairOrbitRow_smul t P h
  have fourScaled (h : Fin 4) : endpointFourRows R h = t • endpointFourRows P h := by
    fin_cases h
    · change -pairOrbitTotal R = t • (-pairOrbitTotal P)
      rw [totalScaled,smul_neg]
    · exact rowScaled 0
    · exact rowScaled 1
    · exact rowScaled 2
  have fourWeights (h : Fin 4) : lpNorm p (endpointFourRows R h) = w h := by
    rw [fourScaled,lpNorm_smul pPos,abs_of_pos ht]
    simp only [w,endpointNormalizedFourWeights,t,div_eq_mul_inv,mul_comm]
  have wMass : ∑ h,w h=1 := by
    simp only [w,endpointNormalizedFourWeights,←Finset.sum_div]
    exact div_self massPos.ne'
  have mass : endpointFourMass p R=1 := by
    unfold endpointFourMass
    simp_rw [fourWeights]
    exact wMass
  have total : lpNorm p (pairOrbitTotal R) = w 0 := by
    simpa only [endpointFourRows, Matrix.cons_val_zero, lpNorm_neg] using fourWeights 0
  have moved : tripleDeficit p (cyclicConstant p) (pairOrbitRow R)<0 := by
    have negative := state.negative
    unfold tripleDeficit at negative ⊢
    rw [rowScaled,rowScaled,rowScaled,
      HlawkaSchatten.DiagonalFailureBundle.Failure.hlawkaDeficit_smul pPos,abs_of_pos ht]
    exact mul_neg_of_pos_of_neg ht negative
  have absScaled (h s : Fin 3) : |R h s| = t*|P h s| := by
    change |t*P h s|=t*|P h s|
    rw [abs_mul,abs_of_pos ht]
  have topI (s : Fin 3) : |R i s| ≤ |R i (orders i 0)| := by
    simp_rw [absScaled]
    exact mul_le_mul_of_nonneg_left (ordered_pair_abs_le_top chart i s) ht.le
  have topK (s : Fin 3) : |R k s| ≤ |R k (orders i 0)| := by
    rw [shared]
    simp_rw [absScaled]
    exact mul_le_mul_of_nonneg_left (ordered_pair_abs_le_top chart k s) ht.le
  obtain ⟨h,allocation⟩ := absolute_collision_row_allocation_271 pLo pHi R different topI topK
  have kPos := zero_lt_one.trans_le kOne
  have cyclicPos := kPos.trans_le kBound
  have gain : (k₀-1)/k₀ ≤ (cyclicConstant p-1)/cyclicConstant p := by
    have reciprocal := one_div_le_one_div_of_le kPos kBound
    rw [show (k₀-1)/k₀=1-1/k₀ by field_simp [kPos.ne'],
      show (cyclicConstant p-1)/cyclicConstant p=1-1/cyclicConstant p by field_simp [cyclicPos.ne']]
    linarith only [reciprocal]
  have gain₀ : 0 ≤ (k₀-1)/k₀ := div_nonneg (sub_nonneg.mpr kOne) kPos.le
  have anchor : M ≤ 1+(cyclicConstant p-1)/cyclicConstant p*(1-2*w 0) := by
    refine massAnchor.trans (add_le_add (le_refl 1) (mul_le_mul gain ?_ ?_ (gain₀.trans gain)))
    · linarith only [peakCap]
    · linarith only [half]
  have lowerMass := sharp_normalized_pair_mass_lower (by linarith only [pLo]) R mass moved
  rw [total] at lowerMass
  have invLarge : 1 ≤ 1/η := (le_div_iff₀ etaPos).mpr (by linarith only [etaOne])
  have factor : (1/η)^(p-1) ≤ 1+(61/100 : ℝ)*((2 : ℝ)^(p-1)-2) := by
    have upper := (Real.rpow_le_rpow_of_exponent_le invLarge (sub_le_sub_right hb 1)).trans etaPower
    have lower := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (sub_le_sub_right ha 1)
    linarith only [upper,lower]
  have result := dominant_weighted_power (by linarith only [pLo] : 2 ≤ p) etaPos massPosM h
    (fun u => lpNorm p (R u)) (fun u => lpNorm_nonneg p _) (anchor.trans_lt lowerMass) factor
  have moment := activation_walsh_moment_identity pPos R
  simp only [fourWeights] at moment
  have η₂ : 0 < 2+η := by linarith only [etaPos]
  have ratio : M/(2+η) ≤ 1 := (div_le_iff₀ η₂).mpr (by linarith only [massCap,etaPos])
  have bound := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (div_pos massPosM η₂) ratio hb) η₂.le
  change (2+η)*(M/(2+η))^b < (1/4 : ℝ)*(∑ h,(2*w h)^p)
  linarith only [bound,result,allocation,moment]

/-- Store only the arithmetic hypotheses of the four-weight exclusion. -/
def Dominant271Cell (a b U V W T M η : ℝ) : Prop :=
  0 < M ∧ M ≤ 2 ∧ (∃ k₀ : ℝ, 1 ≤ k₀ ∧ (∀ p, a ≤ p → k₀ ≤ cyclicConstant p) ∧ M ≤ 1+(k₀-1)/k₀*(1-2*U)) ∧
  0 < η ∧ η ≤ 1 ∧ (1/η)^(b-1) ≤ 1+(61/100 : ℝ)*((2 : ℝ)^(a-1)-2) ∧
  ((2*U)^a+(2*V)^a+(2*W)^a+(2*T)^a)/4 ≤ (2+η)*(M/(2+η))^b

def Dominant271Cover (U V W T : ℝ) : Prop :=
  U+V+W+T=1 ∧ U ∈ Ioc (0 : ℝ) (1/2) ∧ V ∈ Ioc (0 : ℝ) (1/2) ∧
  W ∈ Ioc (0 : ℝ) (1/2) ∧ T ∈ Ioc (0 : ℝ) (1/2) ∧
  ∀ p : ℝ, 677/250 ≤ p → p ≤ 29/10 → ∃ a b M η : ℝ,
    677/250 ≤ a ∧ a ≤ p ∧ p ≤ b ∧ b ≤ 29/10 ∧ Dominant271Cell a b U V W T M η

theorem ordered_collision_271_excluded_of_majorant {p U V W T κ K A d : ℝ}
    {P : PairSignMatrix} {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (lo : (677/250 : ℝ) ≤ p) (hi : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p K A d (pairOrbitRow P) orders signs)
    {i k : Fin 3} (different : i ≠ k) (shared : orders i 0=orders k 0)
    (σ : Fin 4 ≃ Fin 4) (order : Antitone (endpointNormalizedFourWeights p P ∘ σ))
    (mass : (∑ j,endpointNormalizedFourWeights p P (σ j))=1)
    (top : endpointNormalizedFourWeights p P (σ 0) = endpointNormalizedFourWeights p P 0)
    (cover : Dominant271Cover U V W T)
    (first : endpointNormalizedFourWeights p P (σ 0) ≤ U)
    (second : endpointNormalizedFourWeights p P (σ 0) + endpointNormalizedFourWeights p P (σ 1) ≤ U + V)
    (last : T ≤ endpointNormalizedFourWeights p P (σ 3)) : False := by
  obtain ⟨sum,u,v,w,t,cells⟩ := cover
  obtain ⟨a,b,M,η,left,ha,hb,right,mpos,mcap,⟨k₀,kOne,kBound,anchor⟩,epos,eone,epower,margin⟩ := cells p lo hi
  have lower := ordered_collision_271_moment_gt left ha hb right state chart different shared
    (top.symm.trans_le first) u.2 mpos mcap kOne (kBound p ha) anchor epos eone epower
  have upper := sorted_four_power_majorant (by linarith only [lo] : 2 ≤ p)
    (endpointNormalizedFourWeights p P ∘ σ) order mass (t.1.trans_le last)
    first second last sum u.1.le v.1.le w.1.le t.1.le
  have perm := Equiv.sum_comp σ (fun j => (2 * endpointNormalizedFourWeights p P j)^p)
  simp only [Function.comp_apply] at upper
  rw [perm] at upper
  have mono {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) : (2*x)^p ≤ (2*x)^a :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith only [hx.1]) (by linarith only [hx.2]) ha
  linarith only [margin,lower,upper,mono u,mono v,mono w,mono t]

private theorem dominant271_cell_of_bounds {U V W T a b M η k₀ ep c u v w t r : ℝ}
    (mpos : 0 < M) (mcap : M ≤ 2)
    (kOne : 1 ≤ k₀) (kBound : ∀ p, a ≤ p → k₀ ≤ cyclicConstant p)
    (anchor : M ≤ 1+(k₀-1)/k₀*(1-2*U))
    (epos : 0 < η) (eone : η ≤ 1) (ecap : (1/η)^(b-1) ≤ ep)
    (clo : c ≤ (2 : ℝ)^(a-1)) (fit : ep ≤ 1+(61/100 : ℝ)*(c-2))
    (ucap : (2*U)^a ≤ u) (vcap : (2*V)^a ≤ v) (wcap : (2*W)^a ≤ w) (tcap : (2*T)^a ≤ t)
    (ref : r ≤ (M/(2+η))^b) (sep : (u+v+w+t)/4 ≤ (2+η)*r) :
    Dominant271Cell a b U V W T M η := by
  refine ⟨mpos,mcap,⟨k₀,kOne,kBound,anchor⟩,epos,eone,?_,?_⟩
  · linarith only [fit,ecap,clo]
  · have prod := mul_le_mul_of_nonneg_left ref (by linarith only [epos] : 0 ≤ 2+η)
    linarith only [prod,ucap,vcap,wcap,tcap,sep]

theorem dominant271CoverPeak290 : Dominant271Cover (29/100 : ℝ) (29/100 : ℝ) (29/100 : ℝ) (13/100 : ℝ) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro p ha hb
  rcases le_or_gt p (109/40 : ℝ) with hi0 | lo0
  · exact ⟨(677/250 : ℝ), (109/40 : ℝ), (1 : ℝ), (359/500 : ℝ), by norm_num, ha, hi0, by norm_num,
      dominant271_cell_of_bounds (k₀ := 1) (ep := (1770865/1000000 : ℝ)) (c := (3267075/1000000 : ℝ)) (u := (228752/1000000 : ℝ)) (v := (228752/1000000 : ℝ)) (w := (228752/1000000 : ℝ)) (t := (26047/1000000 : ℝ)) (r := (65564/1000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => one_le_cyclicConstant (by linarith only [ha]))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (109/40 : ℝ)-1=(69/40 : ℝ) by norm_num,show 1/(359/500 : ℝ)=(500/359 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(500/359 : ℝ)) (X:=(1770865/1000000 : ℝ)) (by norm_num) (by norm_num) 69 40 (by decide) (by norm_num)))
       (by simpa only [show (677/250 : ℝ)-1=(427/250 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(3267075/1000000 : ℝ)) (by norm_num) 427 250 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(228752/1000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(228752/1000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(228752/1000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(26047/1000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
       (by simpa only [show (1 : ℝ)/(2+(359/500 : ℝ))=(500/1359 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(500/1359 : ℝ)) (X:=(65564/1000000 : ℝ)) (by norm_num) 109 40 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (137/50 : ℝ) with hi1 | lo1
  · exact ⟨(109/40 : ℝ), (137/50 : ℝ), (374861884/374136775 : ℝ), (71413/100000 : ℝ), by norm_num, lo0.le, hi1, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14965471/10000000 : ℝ)/(3*((14965471/10000000 : ℝ)-1))) (ep := (8982507/5000000 : ℝ)) (c := (8264503/2500000 : ℝ)) (u := (90657/400000 : ℝ)) (v := (90657/400000 : ℝ)) (w := (90657/400000 : ℝ)) (t := (31821/1250000 : ℝ)) (r := (325931/5000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(109/40 : ℝ)=(40/109 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14965471/10000000 : ℝ)) (by norm_num) (by norm_num) 40 109 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (137/50 : ℝ)-1=(87/50 : ℝ) by norm_num,show 1/(71413/100000 : ℝ)=(100000/71413 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/71413 : ℝ)) (X:=(8982507/5000000 : ℝ)) (by norm_num) (by norm_num) 87 50 (by decide) (by norm_num)))
       (by simpa only [show (109/40 : ℝ)-1=(69/40 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(8264503/2500000 : ℝ)) (by norm_num) 69 40 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(90657/400000 : ℝ)) (by norm_num) (by norm_num) 109 40 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(90657/400000 : ℝ)) (by norm_num) (by norm_num) 109 40 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(90657/400000 : ℝ)) (by norm_num) (by norm_num) 109 40 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(31821/1250000 : ℝ)) (by norm_num) (by norm_num) 109 40 (by decide) (by norm_num)))
       (by simpa only [show (374861884/374136775 : ℝ)/(2+(71413/100000 : ℝ))=(1499447536000/4061823380523 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1499447536000/4061823380523 : ℝ)) (X:=(325931/5000000 : ℝ)) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (551/200 : ℝ) with hi2 | lo2
  · exact ⟨(137/50 : ℝ), (551/200 : ℝ), (53532844/53330275 : ℝ), (14229/20000 : ℝ), by norm_num, lo1.le, hi2, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14932477/10000000 : ℝ)/(3*((14932477/10000000 : ℝ)-1))) (ep := (18175511/10000000 : ℝ)) (c := (8350879/2500000 : ℝ)) (u := (1123991/5000000 : ℝ)) (v := (1123991/5000000 : ℝ)) (w := (1123991/5000000 : ℝ)) (t := (9979/400000 : ℝ)) (r := (16181/250000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(137/50 : ℝ)=(50/137 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14932477/10000000 : ℝ)) (by norm_num) (by norm_num) 50 137 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (551/200 : ℝ)-1=(351/200 : ℝ) by norm_num,show 1/(14229/20000 : ℝ)=(20000/14229 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(20000/14229 : ℝ)) (X:=(18175511/10000000 : ℝ)) (by norm_num) (by norm_num) 351 200 (by decide) (by norm_num)))
       (by simpa only [show (137/50 : ℝ)-1=(87/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(8350879/2500000 : ℝ)) (by norm_num) 87 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(1123991/5000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(1123991/5000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(1123991/5000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(9979/400000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show (53532844/53330275 : ℝ)/(2+(14229/20000 : ℝ))=(42826275200/115681899319 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(42826275200/115681899319 : ℝ)) (X:=(16181/250000 : ℝ)) (by norm_num) 551 200 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (277/100 : ℝ) with hi3 | lo3
  · exact ⟨(551/200 : ℝ), (277/100 : ℝ), (20811092/20694325 : ℝ), (35441/50000 : ℝ), by norm_num, lo2.le, hi3, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7449957/5000000 : ℝ)/(3*((7449957/5000000 : ℝ)-1))) (ep := (9194357/5000000 : ℝ)) (c := (33752631/10000000 : ℝ)) (u := (2229689/10000000 : ℝ)) (v := (2229689/10000000 : ℝ)) (w := (2229689/10000000 : ℝ)) (t := (48897/2000000 : ℝ)) (r := (8033/125000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(551/200 : ℝ)=(200/551 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7449957/5000000 : ℝ)) (by norm_num) (by norm_num) 200 551 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (277/100 : ℝ)-1=(177/100 : ℝ) by norm_num,show 1/(35441/50000 : ℝ)=(50000/35441 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/35441 : ℝ)) (X:=(9194357/5000000 : ℝ)) (by norm_num) (by norm_num) 177 100 (by decide) (by norm_num)))
       (by simpa only [show (551/200 : ℝ)-1=(351/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(33752631/10000000 : ℝ)) (by norm_num) 351 200 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2229689/10000000 : ℝ)) (by norm_num) (by norm_num) 551 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2229689/10000000 : ℝ)) (by norm_num) (by norm_num) 551 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2229689/10000000 : ℝ)) (by norm_num) (by norm_num) 551 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(48897/2000000 : ℝ)) (by norm_num) (by norm_num) 551 200 (by decide) (by norm_num)))
       (by simpa only [show (20811092/20694325 : ℝ)/(2+(35441/50000 : ℝ))=(41622184000/112114402893 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(41622184000/112114402893 : ℝ)) (X:=(8033/125000 : ℝ)) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (557/200 : ℝ) with hi4 | lo4
  · exact ⟨(277/100 : ℝ), (557/200 : ℝ), (187235548/185847175 : ℝ), (35313/50000 : ℝ), by norm_num, lo3.le, hi4, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7433887/5000000 : ℝ)/(3*((7433887/5000000 : ℝ)-1))) (ep := (18603651/10000000 : ℝ)) (c := (6821079/2000000 : ℝ)) (u := (276443/1250000 : ℝ)) (v := (276443/1250000 : ℝ)) (w := (276443/1250000 : ℝ)) (t := (47919/2000000 : ℝ)) (r := (638047/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(277/100 : ℝ)=(100/277 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7433887/5000000 : ℝ)) (by norm_num) (by norm_num) 100 277 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (557/200 : ℝ)-1=(357/200 : ℝ) by norm_num,show 1/(35313/50000 : ℝ)=(50000/35313 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/35313 : ℝ)) (X:=(18603651/10000000 : ℝ)) (by norm_num) (by norm_num) 357 200 (by decide) (by norm_num)))
       (by simpa only [show (277/100 : ℝ)-1=(177/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(6821079/2000000 : ℝ)) (by norm_num) 177 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(276443/1250000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(276443/1250000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(276443/1250000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(47919/2000000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show (187235548/185847175 : ℝ)/(2+(35313/50000 : ℝ))=(374471096000/1005901551631 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(374471096000/1005901551631 : ℝ)) (X:=(638047/10000000 : ℝ)) (by norm_num) 557 200 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (14/5 : ℝ) with hi5 | lo5
  · exact ⟨(557/200 : ℝ), (14/5 : ℝ), (23396512/23181325 : ℝ), (563/800 : ℝ), by norm_num, lo4.le, hi5, by norm_num,
      dominant271_cell_of_bounds (k₀ := (927253/625000 : ℝ)/(3*((927253/625000 : ℝ)-1))) (ep := (18821181/10000000 : ℝ)) (c := (17230923/5000000 : ℝ)) (u := (548387/2500000 : ℝ)) (v := (548387/2500000 : ℝ)) (w := (548387/2500000 : ℝ)) (t := (117401/5000000 : ℝ)) (r := (25339/400000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(557/200 : ℝ)=(200/557 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(927253/625000 : ℝ)) (by norm_num) (by norm_num) 200 557 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (14/5 : ℝ)-1=(9/5 : ℝ) by norm_num,show 1/(563/800 : ℝ)=(800/563 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(800/563 : ℝ)) (X:=(18821181/10000000 : ℝ)) (by norm_num) (by norm_num) 9 5 (by decide) (by norm_num)))
       (by simpa only [show (557/200 : ℝ)-1=(357/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(17230923/5000000 : ℝ)) (by norm_num) 357 200 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(548387/2500000 : ℝ)) (by norm_num) (by norm_num) 557 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(548387/2500000 : ℝ)) (by norm_num) (by norm_num) 557 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(548387/2500000 : ℝ)) (by norm_num) (by norm_num) 557 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(117401/5000000 : ℝ)) (by norm_num) (by norm_num) 557 200 (by decide) (by norm_num)))
       (by simpa only [show (23396512/23181325 : ℝ)/(2+(563/800 : ℝ))=(748688384/2005648239 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(748688384/2005648239 : ℝ)) (X:=(25339/400000 : ℝ)) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (563/200 : ℝ) with hi6 | lo6
  · exact ⟨(14/5 : ℝ), (563/200 : ℝ), (374218916/370118225 : ℝ), (7013/10000 : ℝ), by norm_num, lo5.le, hi6, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14804729/10000000 : ℝ)/(3*((14804729/10000000 : ℝ)-1))) (ep := (4760193/2500000 : ℝ)) (c := (17411011/5000000 : ℝ)) (u := (2175697/10000000 : ℝ)) (v := (2175697/10000000 : ℝ)) (w := (2175697/10000000 : ℝ)) (t := (46021/2000000 : ℝ)) (r := (157229/2500000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(14/5 : ℝ)=(5/14 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14804729/10000000 : ℝ)) (by norm_num) (by norm_num) 5 14 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (563/200 : ℝ)-1=(363/200 : ℝ) by norm_num,show 1/(7013/10000 : ℝ)=(10000/7013 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(10000/7013 : ℝ)) (X:=(4760193/2500000 : ℝ)) (by norm_num) (by norm_num) 363 200 (by decide) (by norm_num)))
       (by simpa only [show (14/5 : ℝ)-1=(9/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(17411011/5000000 : ℝ)) (by norm_num) 9 5 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2175697/10000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2175697/10000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2175697/10000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(46021/2000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show (374218916/370118225 : ℝ)/(2+(7013/10000 : ℝ))=(149687566400/399920144477 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(149687566400/399920144477 : ℝ)) (X:=(157229/2500000 : ℝ)) (by norm_num) 563 200 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (283/100 : ℝ) with hi7 | lo7
  · exact ⟨(563/200 : ℝ), (283/100 : ℝ), (124698412/123115075 : ℝ), (6989/10000 : ℝ), by norm_num, lo6.le, hi7, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14773809/10000000 : ℝ)/(3*((14773809/10000000 : ℝ)-1))) (ep := (150491/78125 : ℝ)) (c := (35185963/10000000 : ℝ)) (u := (269749/1250000 : ℝ)) (v := (269749/1250000 : ℝ)) (w := (269749/1250000 : ℝ)) (t := (112751/5000000 : ℝ)) (r := (624377/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(563/200 : ℝ)=(200/563 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14773809/10000000 : ℝ)) (by norm_num) (by norm_num) 200 563 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (283/100 : ℝ)-1=(183/100 : ℝ) by norm_num,show 1/(6989/10000 : ℝ)=(10000/6989 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(10000/6989 : ℝ)) (X:=(150491/78125 : ℝ)) (by norm_num) (by norm_num) 183 100 (by decide) (by norm_num)))
       (by simpa only [show (563/200 : ℝ)-1=(363/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(35185963/10000000 : ℝ)) (by norm_num) 363 200 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(269749/1250000 : ℝ)) (by norm_num) (by norm_num) 563 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(269749/1250000 : ℝ)) (by norm_num) (by norm_num) 563 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(269749/1250000 : ℝ)) (by norm_num) (by norm_num) 563 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(112751/5000000 : ℝ)) (by norm_num) (by norm_num) 563 200 (by decide) (by norm_num)))
       (by simpa only [show (124698412/123115075 : ℝ)/(2+(6989/10000 : ℝ))=(49879364800/132910110367 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(49879364800/132910110367 : ℝ)) (X:=(624377/10000000 : ℝ)) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (569/200 : ℝ) with hi8 | lo8
  · exact ⟨(283/100 : ℝ), (569/200 : ℝ), (373973116/368581975 : ℝ), (13931/20000 : ℝ), by norm_num, lo7.le, hi8, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14743279/10000000 : ℝ)/(3*((14743279/10000000 : ℝ)-1))) (ep := (19487361/10000000 : ℝ)) (c := (35553707/10000000 : ℝ)) (u := (2140431/10000000 : ℝ)) (v := (2140431/10000000 : ℝ)) (w := (2140431/10000000 : ℝ)) (t := (220991/10000000 : ℝ)) (r := (38741/625000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(283/100 : ℝ)=(100/283 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14743279/10000000 : ℝ)) (by norm_num) (by norm_num) 100 283 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (569/200 : ℝ)-1=(369/200 : ℝ) by norm_num,show 1/(13931/20000 : ℝ)=(20000/13931 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(20000/13931 : ℝ)) (X:=(19487361/10000000 : ℝ)) (by norm_num) (by norm_num) 369 200 (by decide) (by norm_num)))
       (by simpa only [show (283/100 : ℝ)-1=(183/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(35553707/10000000 : ℝ)) (by norm_num) 183 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2140431/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2140431/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2140431/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(220991/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show (373973116/368581975 : ℝ)/(2+(13931/20000 : ℝ))=(299178492800/795119779749 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(299178492800/795119779749 : ℝ)) (X:=(38741/625000 : ℝ)) (by norm_num) 569 200 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (143/50 : ℝ) with hi9 | lo9
  · exact ⟨(569/200 : ℝ), (143/50 : ℝ), (62308756/61304725 : ℝ), (34713/50000 : ℝ), by norm_num, lo8.le, hi9, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7356567/5000000 : ℝ)/(3*((7356567/5000000 : ℝ)-1))) (ep := (19713731/10000000 : ℝ)) (c := (17962647/5000000 : ℝ)) (u := (2123013/10000000 : ℝ)) (v := (2123013/10000000 : ℝ)) (w := (2123013/10000000 : ℝ)) (t := (216571/10000000 : ℝ)) (r := (615347/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(569/200 : ℝ)=(200/569 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7356567/5000000 : ℝ)) (by norm_num) (by norm_num) 200 569 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (143/50 : ℝ)-1=(93/50 : ℝ) by norm_num,show 1/(34713/50000 : ℝ)=(50000/34713 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/34713 : ℝ)) (X:=(19713731/10000000 : ℝ)) (by norm_num) (by norm_num) 93 50 (by decide) (by norm_num)))
       (by simpa only [show (569/200 : ℝ)-1=(369/200 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(17962647/5000000 : ℝ)) (by norm_num) 369 200 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2123013/10000000 : ℝ)) (by norm_num) (by norm_num) 569 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2123013/10000000 : ℝ)) (by norm_num) (by norm_num) 569 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2123013/10000000 : ℝ)) (by norm_num) (by norm_num) 569 200 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(216571/10000000 : ℝ)) (by norm_num) (by norm_num) 569 200 (by decide) (by norm_num)))
       (by simpa only [show (62308756/61304725 : ℝ)/(2+(34713/50000 : ℝ))=(124617512000/330341736757 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(124617512000/330341736757 : ℝ)) (X:=(615347/10000000 : ℝ)) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (23/8 : ℝ) with hi10 | lo10
  · exact ⟨(143/50 : ℝ), (23/8 : ℝ), (186866732/183542075 : ℝ), (69201/100000 : ℝ), by norm_num, lo9.le, hi10, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7341683/5000000 : ℝ)/(3*((7341683/5000000 : ℝ)-1))) (ep := (9971473/5000000 : ℝ)) (c := (18150383/5000000 : ℝ)) (u := (2105737/10000000 : ℝ)) (v := (2105737/10000000 : ℝ)) (w := (2105737/10000000 : ℝ)) (t := (212239/10000000 : ℝ)) (r := (610863/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(143/50 : ℝ)=(50/143 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7341683/5000000 : ℝ)) (by norm_num) (by norm_num) 50 143 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (23/8 : ℝ)-1=(15/8 : ℝ) by norm_num,show 1/(69201/100000 : ℝ)=(100000/69201 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69201 : ℝ)) (X:=(9971473/5000000 : ℝ)) (by norm_num) (by norm_num) 15 8 (by decide) (by norm_num)))
       (by simpa only [show (143/50 : ℝ)-1=(93/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18150383/5000000 : ℝ)) (by norm_num) 93 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2105737/10000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2105737/10000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2105737/10000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(212239/10000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show (186866732/183542075 : ℝ)/(2+(69201/100000 : ℝ))=(747466928000/1976388405283 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(747466928000/1976388405283 : ℝ)) (X:=(610863/10000000 : ℝ)) (by norm_num) 23 8 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (289/100 : ℝ) with hi11 | lo11
  · exact ⟨(23/8 : ℝ), (289/100 : ℝ), (1111952/1090325 : ℝ), (68981/100000 : ℝ), by norm_num, lo10.le, hi11, by norm_num,
      dominant271_cell_of_bounds (k₀ := (915873/625000 : ℝ)/(3*((915873/625000 : ℝ)-1))) (ep := (2017443/1000000 : ℝ)) (c := (36680161/10000000 : ℝ)) (u := (2088601/10000000 : ℝ)) (v := (2088601/10000000 : ℝ)) (w := (2088601/10000000 : ℝ)) (t := (207993/10000000 : ℝ)) (r := (151599/2500000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(23/8 : ℝ)=(8/23 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(915873/625000 : ℝ)) (by norm_num) (by norm_num) 8 23 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (289/100 : ℝ)-1=(189/100 : ℝ) by norm_num,show 1/(68981/100000 : ℝ)=(100000/68981 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/68981 : ℝ)) (X:=(2017443/1000000 : ℝ)) (by norm_num) (by norm_num) 189 100 (by decide) (by norm_num)))
       (by simpa only [show (23/8 : ℝ)-1=(15/8 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(36680161/10000000 : ℝ)) (by norm_num) 15 8 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2088601/10000000 : ℝ)) (by norm_num) (by norm_num) 23 8 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2088601/10000000 : ℝ)) (by norm_num) (by norm_num) 23 8 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(2088601/10000000 : ℝ)) (by norm_num) (by norm_num) 23 8 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(207993/10000000 : ℝ)) (by norm_num) (by norm_num) 23 8 (by decide) (by norm_num)))
       (by simpa only [show (1111952/1090325 : ℝ)/(2+(68981/100000 : ℝ))=(4447808000/11731068353 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(4447808000/11731068353 : ℝ)) (X:=(151599/2500000 : ℝ)) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  exact ⟨(289/100 : ℝ), (29/10 : ℝ), (373499732/365623325 : ℝ), (34349/50000 : ℝ), by norm_num, lo11.le, hb, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14624933/10000000 : ℝ)/(3*((14624933/10000000 : ℝ)-1))) (ep := (1275517/625000 : ℝ)) (c := (18531761/5000000 : ℝ)) (u := (414321/2000000 : ℝ)) (v := (414321/2000000 : ℝ)) (w := (414321/2000000 : ℝ)) (t := (203833/10000000 : ℝ)) (r := (151327/2500000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(289/100 : ℝ)=(100/289 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14624933/10000000 : ℝ)) (by norm_num) (by norm_num) 100 289 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (29/10 : ℝ)-1=(19/10 : ℝ) by norm_num,show 1/(34349/50000 : ℝ)=(50000/34349 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/34349 : ℝ)) (X:=(1275517/625000 : ℝ)) (by norm_num) (by norm_num) 19 10 (by decide) (by norm_num)))
       (by simpa only [show (289/100 : ℝ)-1=(189/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18531761/5000000 : ℝ)) (by norm_num) 189 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(414321/2000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(414321/2000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(29/100 : ℝ)=(29/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(29/50 : ℝ)) (X:=(414321/2000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(13/100 : ℝ)=(13/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(13/50 : ℝ)) (X:=(203833/10000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show (373499732/365623325 : ℝ)/(2+(34349/50000 : ℝ))=(746999464000/1964845123617 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(746999464000/1964845123617 : ℝ)) (X:=(151327/2500000 : ℝ)) (by norm_num) 29 10 (by decide) (by norm_num)))
       (by norm_num)⟩

end HlawkaSchatten.MiddlePrimal
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open scoped NNReal
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.DiagonalRealBundle
set_option exponentiation.threshold 10000
namespace HlawkaSchatten.MiddlePrimal
theorem dominant271CoverCumulative62 : Dominant271Cover (8/25 : ℝ) (3/10 : ℝ) (23/100 : ℝ) (3/20 : ℝ) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro p ha hb
  rcases le_or_gt p (68/25 : ℝ) with hi0 | lo0
  · exact ⟨(677/250 : ℝ), (68/25 : ℝ), 1, (17921/25000 : ℝ), by norm_num, ha, hi0, by norm_num,
      dominant271_cell_of_bounds (k₀ := 1) (ep := (17728573/10000000 : ℝ)) (c := (32670759/10000000 : ℝ)) (u := (1493157/5000000 : ℝ)) (v := (1253729/5000000 : ℝ)) (w := (305273/2500000 : ℝ)) (t := (383747/10000000 : ℝ)) (r := (329849/5000000 : ℝ))
        (by norm_num) (by norm_num) le_rfl
        (fun p hp => one_le_cyclicConstant (by linarith only [hp]))
        (by norm_num) (by norm_num) (by norm_num)
        (by simpa only [show (68/25 : ℝ)-1=(43/25 : ℝ) by norm_num,show 1/(17921/25000 : ℝ)=(25000/17921 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(25000/17921 : ℝ)) (X:=(17728573/10000000 : ℝ)) (by norm_num) (by norm_num) 43 25 (by decide) (by norm_num)))
        (by simpa only [show (677/250 : ℝ)-1=(427/250 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(32670759/10000000 : ℝ)) (by norm_num) 427 250 (by decide) (by norm_num)))
        (by norm_num)
        (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(1493157/5000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
        (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(1253729/5000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
        (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(305273/2500000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
        (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(383747/10000000 : ℝ)) (by norm_num) (by norm_num) 677 250 (by decide) (by norm_num)))
        (by simpa only [show (1:ℝ)/(2+(17921/25000 : ℝ))=(25000/67921 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(25000/67921 : ℝ)) (X:=(329849/5000000 : ℝ)) (by norm_num) 68 25 (by decide) (by norm_num)))
        (by norm_num)⟩
  rcases le_or_gt p (273/100 : ℝ) with hi1 | lo1
  · exact ⟨(68/25 : ℝ), (273/100 : ℝ), (187417981/187207075 : ℝ), (14287/20000 : ℝ), by norm_num, lo0.le, hi1, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7488283/5000000 : ℝ)/(3*((7488283/5000000 : ℝ)-1))) (ep := (1789509/1000000 : ℝ)) (c := (823591/250000 : ℝ)) (u := (742591/2500000 : ℝ)) (v := (498427/2000000 : ℝ)) (w := (604883/5000000 : ℝ)) (t := (378243/10000000 : ℝ)) (r := (656791/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(68/25 : ℝ)=(25/68 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7488283/5000000 : ℝ)) (by norm_num) (by norm_num) 25 68 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (273/100 : ℝ)-1=(173/100 : ℝ) by norm_num,show 1/(14287/20000 : ℝ)=(20000/14287 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(20000/14287 : ℝ)) (X:=(1789509/1000000 : ℝ)) (by norm_num) (by norm_num) 173 100 (by decide) (by norm_num)))
       (by simpa only [show (68/25 : ℝ)-1=(43/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(823591/250000 : ℝ)) (by norm_num) 43 25 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(742591/2500000 : ℝ)) (by norm_num) (by norm_num) 68 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(498427/2000000 : ℝ)) (by norm_num) (by norm_num) 68 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(604883/5000000 : ℝ)) (by norm_num) (by norm_num) 68 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(378243/10000000 : ℝ)) (by norm_num) (by norm_num) 68 25 (by decide) (by norm_num)))
       (by simpa only [show (187417981/187207075 : ℝ)/(2+(14287/20000 : ℝ))=(149934384800/406516419221 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(149934384800/406516419221 : ℝ)) (X:=(656791/10000000 : ℝ)) (by norm_num) 273 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (137/50 : ℝ) with hi2 | lo2
  · exact ⟨(273/100 : ℝ), (137/50 : ℝ), (14987239/14954425 : ℝ), (35627/50000 : ℝ), by norm_num, lo1.le, hi2, by norm_num,
      dominant271_cell_of_bounds (k₀ := (598177/400000 : ℝ)/(3*((598177/400000 : ℝ)-1))) (ep := (2254353/1250000 : ℝ)) (c := (33172781/10000000 : ℝ)) (u := (2957137/10000000 : ℝ)) (v := (2479437/10000000 : ℝ)) (w := (150051/1250000 : ℝ)) (t := (93429/2500000 : ℝ)) (r := (653367/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(273/100 : ℝ)=(100/273 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(598177/400000 : ℝ)) (by norm_num) (by norm_num) 100 273 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (137/50 : ℝ)-1=(87/50 : ℝ) by norm_num,show 1/(35627/50000 : ℝ)=(50000/35627 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/35627 : ℝ)) (X:=(2254353/1250000 : ℝ)) (by norm_num) (by norm_num) 87 50 (by decide) (by norm_num)))
       (by simpa only [show (273/100 : ℝ)-1=(173/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(33172781/10000000 : ℝ)) (by norm_num) 173 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(2957137/10000000 : ℝ)) (by norm_num) (by norm_num) 273 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2479437/10000000 : ℝ)) (by norm_num) (by norm_num) 273 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(150051/1250000 : ℝ)) (by norm_num) (by norm_num) 273 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(93429/2500000 : ℝ)) (by norm_num) (by norm_num) 273 100 (by decide) (by norm_num)))
       (by simpa only [show (14987239/14954425 : ℝ)/(2+(35627/50000 : ℝ))=(29974478000/81128951979 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(29974478000/81128951979 : ℝ)) (X:=(653367/10000000 : ℝ)) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (11/4 : ℝ) with hi3 | lo3
  · exact ⟨(137/50 : ℝ), (11/4 : ℝ), (374527339/373311925 : ℝ), (2843/4000 : ℝ), by norm_num, lo2.le, hi3, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14932477/10000000 : ℝ)/(3*((14932477/10000000 : ℝ)-1))) (ep := (9087941/5000000 : ℝ)) (c := (8350879/2500000 : ℝ)) (u := (2943969/10000000 : ℝ)) (v := (2466803/10000000 : ℝ)) (w := (1191123/10000000 : ℝ)) (t := (369243/10000000 : ℝ)) (r := (649959/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(137/50 : ℝ)=(50/137 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14932477/10000000 : ℝ)) (by norm_num) (by norm_num) 50 137 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (11/4 : ℝ)-1=(7/4 : ℝ) by norm_num,show 1/(2843/4000 : ℝ)=(4000/2843 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(4000/2843 : ℝ)) (X:=(9087941/5000000 : ℝ)) (by norm_num) (by norm_num) 7 4 (by decide) (by norm_num)))
       (by simpa only [show (137/50 : ℝ)-1=(87/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(8350879/2500000 : ℝ)) (by norm_num) 87 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(2943969/10000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2466803/10000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1191123/10000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(369243/10000000 : ℝ)) (by norm_num) (by norm_num) 137 50 (by decide) (by norm_num)))
       (by simpa only [show (374527339/373311925 : ℝ)/(2+(2843/4000 : ℝ))=(59924374240/161912848111 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(59924374240/161912848111 : ℝ)) (X:=(649959/10000000 : ℝ)) (by norm_num) 11 4 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (69/25 : ℝ) with hi4 | lo4
  · exact ⟨(11/4 : ℝ), (69/25 : ℝ), (374375047/372768025 : ℝ), (709/1000 : ℝ), by norm_num, lo3.le, hi4, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14910721/10000000 : ℝ)/(3*((14910721/10000000 : ℝ)-1))) (ep := (366347/200000 : ℝ)) (c := (2102241/625000 : ℝ)) (u := (146543/500000 : ℝ)) (v := (1227117/5000000 : ℝ)) (w := (1181909/10000000 : ℝ)) (t := (14593/400000 : ℝ)) (r := (80819/1250000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(11/4 : ℝ)=(4/11 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14910721/10000000 : ℝ)) (by norm_num) (by norm_num) 4 11 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (69/25 : ℝ)-1=(44/25 : ℝ) by norm_num,show 1/(709/1000 : ℝ)=(1000/709 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(1000/709 : ℝ)) (X:=(366347/200000 : ℝ)) (by norm_num) (by norm_num) 44 25 (by decide) (by norm_num)))
       (by simpa only [show (11/4 : ℝ)-1=(7/4 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(2102241/625000 : ℝ)) (by norm_num) 7 4 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(146543/500000 : ℝ)) (by norm_num) (by norm_num) 11 4 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(1227117/5000000 : ℝ)) (by norm_num) (by norm_num) 11 4 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1181909/10000000 : ℝ)) (by norm_num) (by norm_num) 11 4 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(14593/400000 : ℝ)) (by norm_num) (by norm_num) 11 4 (by decide) (by norm_num)))
       (by simpa only [show (374375047/372768025 : ℝ)/(2+(709/1000 : ℝ))=(14975001880/40393143189 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(14975001880/40393143189 : ℝ)) (X:=(80819/1250000 : ℝ)) (by norm_num) 69 25 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (277/100 : ℝ) with hi5 | lo5
  · exact ⟨(69/25 : ℝ), (277/100 : ℝ), (187112039/186114425 : ℝ), (70727/100000 : ℝ), by norm_num, lo4.le, hi5, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7444577/5000000 : ℝ)/(3*((7444577/5000000 : ℝ)-1))) (ep := (2307513/1250000 : ℝ)) (c := (8467453/2500000 : ℝ)) (u := (2917809/10000000 : ℝ)) (v := (2441729/10000000 : ℝ)) (w := (1172767/10000000 : ℝ)) (t := (180229/5000000 : ℝ)) (r := (643159/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(69/25 : ℝ)=(25/69 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7444577/5000000 : ℝ)) (by norm_num) (by norm_num) 25 69 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (277/100 : ℝ)-1=(177/100 : ℝ) by norm_num,show 1/(70727/100000 : ℝ)=(100000/70727 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/70727 : ℝ)) (X:=(2307513/1250000 : ℝ)) (by norm_num) (by norm_num) 177 100 (by decide) (by norm_num)))
       (by simpa only [show (69/25 : ℝ)-1=(44/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(8467453/2500000 : ℝ)) (by norm_num) 44 25 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(2917809/10000000 : ℝ)) (by norm_num) (by norm_num) 69 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2441729/10000000 : ℝ)) (by norm_num) (by norm_num) 69 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1172767/10000000 : ℝ)) (by norm_num) (by norm_num) 69 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(180229/5000000 : ℝ)) (by norm_num) (by norm_num) 69 25 (by decide) (by norm_num)))
       (by simpa only [show (187112039/186114425 : ℝ)/(2+(70727/100000 : ℝ))=(748448156000/2015447997479 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(748448156000/2015447997479 : ℝ)) (X:=(643159/10000000 : ℝ)) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (139/50 : ℝ) with hi6 | lo6
  · exact ⟨(277/100 : ℝ), (139/50 : ℝ), (187037209/185847175 : ℝ), (70557/100000 : ℝ), by norm_num, lo5.le, hi6, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7433887/5000000 : ℝ)/(3*((7433887/5000000 : ℝ)-1))) (ep := (1860367/1000000 : ℝ)) (c := (6821079/2000000 : ℝ)) (u := (181551/625000 : ℝ)) (v := (303661/1250000 : ℝ)) (w := (72731/625000 : ℝ)) (t := (71229/2000000 : ℝ)) (r := (319887/5000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(277/100 : ℝ)=(100/277 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7433887/5000000 : ℝ)) (by norm_num) (by norm_num) 100 277 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (139/50 : ℝ)-1=(89/50 : ℝ) by norm_num,show 1/(70557/100000 : ℝ)=(100000/70557 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/70557 : ℝ)) (X:=(1860367/1000000 : ℝ)) (by norm_num) (by norm_num) 89 50 (by decide) (by norm_num)))
       (by simpa only [show (277/100 : ℝ)-1=(177/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(6821079/2000000 : ℝ)) (by norm_num) 177 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(181551/625000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(303661/1250000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(72731/625000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(71229/2000000 : ℝ)) (by norm_num) (by norm_num) 277 100 (by decide) (by norm_num)))
       (by simpa only [show (187037209/185847175 : ℝ)/(2+(70557/100000 : ℝ))=(748148836000/2011290165059 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(748148836000/2011290165059 : ℝ)) (X:=(319887/5000000 : ℝ)) (by norm_num) 139 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (279/100 : ℝ) with hi7 | lo7
  · exact ⟨(139/50 : ℝ), (279/100 : ℝ), (186963023/185582225 : ℝ), (70389/100000 : ℝ), by norm_num, lo6.le, hi7, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7423289/5000000 : ℝ)/(3*((7423289/5000000 : ℝ)-1))) (ep := (1171781/625000 : ℝ)) (c := (34342617/10000000 : ℝ)) (u := (2891881/10000000 : ℝ)) (v := (241691/1000000 : ℝ)) (w := (577347/5000000 : ℝ)) (t := (351883/10000000 : ℝ)) (r := (636403/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(139/50 : ℝ)=(50/139 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7423289/5000000 : ℝ)) (by norm_num) (by norm_num) 50 139 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (279/100 : ℝ)-1=(179/100 : ℝ) by norm_num,show 1/(70389/100000 : ℝ)=(100000/70389 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/70389 : ℝ)) (X:=(1171781/625000 : ℝ)) (by norm_num) (by norm_num) 179 100 (by decide) (by norm_num)))
       (by simpa only [show (139/50 : ℝ)-1=(89/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(34342617/10000000 : ℝ)) (by norm_num) 89 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(2891881/10000000 : ℝ)) (by norm_num) (by norm_num) 139 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(241691/1000000 : ℝ)) (by norm_num) (by norm_num) 139 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(577347/5000000 : ℝ)) (by norm_num) (by norm_num) 139 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(351883/10000000 : ℝ)) (by norm_num) (by norm_num) 139 50 (by decide) (by norm_num)))
       (by simpa only [show (186963023/185582225 : ℝ)/(2+(70389/100000 : ℝ))=(747852092000/2007175689421 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(747852092000/2007175689421 : ℝ)) (X:=(636403/10000000 : ℝ)) (by norm_num) 279 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (14/5 : ℝ) with hi8 | lo8
  · exact ⟨(279/100 : ℝ), (14/5 : ℝ), (93444737/92659775 : ℝ), (4389/6250 : ℝ), by norm_num, lo7.le, hi8, by norm_num,
      dominant271_cell_of_bounds (k₀ := (3706391/2500000 : ℝ)/(3*((3706391/2500000 : ℝ)-1))) (ep := (18894091/10000000 : ℝ)) (c := (34581489/10000000 : ℝ)) (u := (719751/2500000 : ℝ)) (v := (601149/2500000 : ℝ)) (w := (572881/5000000 : ℝ)) (t := (347671/10000000 : ℝ)) (r := (633039/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(279/100 : ℝ)=(100/279 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(3706391/2500000 : ℝ)) (by norm_num) (by norm_num) 100 279 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (14/5 : ℝ)-1=(9/5 : ℝ) by norm_num,show 1/(4389/6250 : ℝ)=(6250/4389 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(6250/4389 : ℝ)) (X:=(18894091/10000000 : ℝ)) (by norm_num) (by norm_num) 9 5 (by decide) (by norm_num)))
       (by simpa only [show (279/100 : ℝ)-1=(179/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(34581489/10000000 : ℝ)) (by norm_num) 179 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(719751/2500000 : ℝ)) (by norm_num) (by norm_num) 279 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(601149/2500000 : ℝ)) (by norm_num) (by norm_num) 279 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(572881/5000000 : ℝ)) (by norm_num) (by norm_num) 279 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(347671/10000000 : ℝ)) (by norm_num) (by norm_num) 279 100 (by decide) (by norm_num)))
       (by simpa only [show (93444737/92659775 : ℝ)/(2+(4389/6250 : ℝ))=(23361184250/62597237599 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(23361184250/62597237599 : ℝ)) (X:=(633039/10000000 : ℝ)) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (281/100 : ℝ) with hi9 | lo9
  · exact ⟨(14/5 : ℝ), (281/100 : ℝ), (373633103/370118225 : ℝ), (70061/100000 : ℝ), by norm_num, lo8.le, hi9, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14804729/10000000 : ℝ)/(3*((14804729/10000000 : ℝ)-1))) (ep := (19040917/10000000 : ℝ)) (c := (17411011/5000000 : ℝ)) (u := (358273/1250000 : ℝ)) (v := (299043/1250000 : ℝ)) (w := (11369/100000 : ℝ)) (t := (343511/10000000 : ℝ)) (r := (62969/1000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(14/5 : ℝ)=(5/14 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14804729/10000000 : ℝ)) (by norm_num) (by norm_num) 5 14 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (281/100 : ℝ)-1=(181/100 : ℝ) by norm_num,show 1/(70061/100000 : ℝ)=(100000/70061 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/70061 : ℝ)) (X:=(19040917/10000000 : ℝ)) (by norm_num) (by norm_num) 181 100 (by decide) (by norm_num)))
       (by simpa only [show (14/5 : ℝ)-1=(9/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(17411011/5000000 : ℝ)) (by norm_num) 9 5 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(358273/1250000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(299043/1250000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(11369/100000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(343511/10000000 : ℝ)) (by norm_num) (by norm_num) 14 5 (by decide) (by norm_num)))
       (by simpa only [show (373633103/370118225 : ℝ)/(2+(70061/100000 : ℝ))=(1494532412000/3998179918469 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1494532412000/3998179918469 : ℝ)) (X:=(62969/1000000 : ℝ)) (by norm_num) 281 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (141/50 : ℝ) with hi10 | lo10
  · exact ⟨(281/100 : ℝ), (141/50 : ℝ), (15562021/15400075 : ℝ), (69901/100000 : ℝ), by norm_num, lo9.le, hi10, by norm_num,
      dominant271_cell_of_bounds (k₀ := (1848009/1250000 : ℝ)/(3*((1848009/1250000 : ℝ)-1))) (ep := (3837693/2000000 : ℝ)) (c := (8766057/2500000 : ℝ)) (u := (2853421/10000000 : ℝ)) (v := (1190077/5000000 : ℝ)) (w := (225621/2000000 : ℝ)) (t := (1697/50000 : ℝ)) (r := (626347/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(281/100 : ℝ)=(100/281 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(1848009/1250000 : ℝ)) (by norm_num) (by norm_num) 100 281 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (141/50 : ℝ)-1=(91/50 : ℝ) by norm_num,show 1/(69901/100000 : ℝ)=(100000/69901 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69901 : ℝ)) (X:=(3837693/2000000 : ℝ)) (by norm_num) (by norm_num) 91 50 (by decide) (by norm_num)))
       (by simpa only [show (281/100 : ℝ)-1=(181/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(8766057/2500000 : ℝ)) (by norm_num) 181 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(2853421/10000000 : ℝ)) (by norm_num) (by norm_num) 281 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(1190077/5000000 : ℝ)) (by norm_num) (by norm_num) 281 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(225621/2000000 : ℝ)) (by norm_num) (by norm_num) 281 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(1697/50000 : ℝ)) (by norm_num) (by norm_num) 281 100 (by decide) (by norm_num)))
       (by simpa only [show (15562021/15400075 : ℝ)/(2+(69901/100000 : ℝ))=(62248084000/166259825703 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(62248084000/166259825703 : ℝ)) (X:=(626347/10000000 : ℝ)) (by norm_num) 141 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (283/100 : ℝ) with hi11 | lo11
  · exact ⟨(141/50 : ℝ), (283/100 : ℝ), (373345123/369089725 : ℝ), (69743/100000 : ℝ), by norm_num, lo10.le, hi11, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14763589/10000000 : ℝ)/(3*((14763589/10000000 : ℝ)-1))) (ep := (4834303/2500000 : ℝ)) (c := (35308119/10000000 : ℝ)) (u := (568143/2000000 : ℝ)) (v := (2368027/10000000 : ℝ)) (w := (1119379/10000000 : ℝ)) (t := (167669/5000000 : ℝ)) (r := (623017/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(141/50 : ℝ)=(50/141 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14763589/10000000 : ℝ)) (by norm_num) (by norm_num) 50 141 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (283/100 : ℝ)-1=(183/100 : ℝ) by norm_num,show 1/(69743/100000 : ℝ)=(100000/69743 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69743 : ℝ)) (X:=(4834303/2500000 : ℝ)) (by norm_num) (by norm_num) 183 100 (by decide) (by norm_num)))
       (by simpa only [show (141/50 : ℝ)-1=(91/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(35308119/10000000 : ℝ)) (by norm_num) 91 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(568143/2000000 : ℝ)) (by norm_num) (by norm_num) 141 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2368027/10000000 : ℝ)) (by norm_num) (by norm_num) 141 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1119379/10000000 : ℝ)) (by norm_num) (by norm_num) 141 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(167669/5000000 : ℝ)) (by norm_num) (by norm_num) 141 50 (by decide) (by norm_num)))
       (by simpa only [show (373345123/369089725 : ℝ)/(2+(69743/100000 : ℝ))=(1493380492000/3982374787627 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1493380492000/3982374787627 : ℝ)) (X:=(623017/10000000 : ℝ)) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (71/25 : ℝ) with hi12 | lo12
  · exact ⟨(283/100 : ℝ), (71/25 : ℝ), (373202953/368581975 : ℝ), (69587/100000 : ℝ), by norm_num, lo11.le, hi12, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14743279/10000000 : ℝ)/(3*((14743279/10000000 : ℝ)-1))) (ep := (4871787/2500000 : ℝ)) (c := (35553707/10000000 : ℝ)) (u := (565613/2000000 : ℝ)) (v := (2355961/10000000 : ℝ)) (w := (1110721/10000000 : ℝ)) (t := (13253/400000 : ℝ)) (r := (6197/100000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(283/100 : ℝ)=(100/283 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14743279/10000000 : ℝ)) (by norm_num) (by norm_num) 100 283 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (71/25 : ℝ)-1=(46/25 : ℝ) by norm_num,show 1/(69587/100000 : ℝ)=(100000/69587 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69587 : ℝ)) (X:=(4871787/2500000 : ℝ)) (by norm_num) (by norm_num) 46 25 (by decide) (by norm_num)))
       (by simpa only [show (283/100 : ℝ)-1=(183/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(35553707/10000000 : ℝ)) (by norm_num) 183 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(565613/2000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2355961/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1110721/10000000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(13253/400000 : ℝ)) (by norm_num) (by norm_num) 283 100 (by decide) (by norm_num)))
       (by simpa only [show (373202953/368581975 : ℝ)/(2+(69587/100000 : ℝ))=(1492811812000/3974596355773 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1492811812000/3974596355773 : ℝ)) (X:=(6197/100000 : ℝ)) (by norm_num) 71 25 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (57/20 : ℝ) with hi13 | lo13
  · exact ⟨(71/25 : ℝ), (57/20 : ℝ), (373061987/368078525 : ℝ), (69433/100000 : ℝ), by norm_num, lo12.le, hi13, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14723141/10000000 : ℝ)/(3*((14723141/10000000 : ℝ)-1))) (ep := (9819131/5000000 : ℝ)) (c := (17900501/5000000 : ℝ)) (u := (175967/625000 : ℝ)) (v := (2343957/10000000 : ℝ)) (w := (1102129/10000000 : ℝ)) (t := (1023/31250 : ℝ)) (r := (616397/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(71/25 : ℝ)=(25/71 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14723141/10000000 : ℝ)) (by norm_num) (by norm_num) 25 71 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (57/20 : ℝ)-1=(37/20 : ℝ) by norm_num,show 1/(69433/100000 : ℝ)=(100000/69433 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69433 : ℝ)) (X:=(9819131/5000000 : ℝ)) (by norm_num) (by norm_num) 37 20 (by decide) (by norm_num)))
       (by simpa only [show (71/25 : ℝ)-1=(46/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(17900501/5000000 : ℝ)) (by norm_num) 46 25 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(175967/625000 : ℝ)) (by norm_num) (by norm_num) 71 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2343957/10000000 : ℝ)) (by norm_num) (by norm_num) 71 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1102129/10000000 : ℝ)) (by norm_num) (by norm_num) 71 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(1023/31250 : ℝ)) (by norm_num) (by norm_num) 71 25 (by decide) (by norm_num)))
       (by simpa only [show (373061987/368078525 : ℝ)/(2+(69433/100000 : ℝ))=(1492247948000/3966900049053 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1492247948000/3966900049053 : ℝ)) (X:=(616397/10000000 : ℝ)) (by norm_num) 57 20 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (143/50 : ℝ) with hi14 | lo14
  · exact ⟨(57/20 : ℝ), (143/50 : ℝ), (37292219/36757925 : ℝ), (34641/50000 : ℝ), by norm_num, lo13.le, hi14, by norm_num,
      dominant271_cell_of_bounds (k₀ := (1470317/1000000 : ℝ)/(3*((1470317/1000000 : ℝ)-1))) (ep := (19790011/10000000 : ℝ)) (c := (18025009/5000000 : ℝ)) (u := (560587/2000000 : ℝ)) (v := (1166007/5000000 : ℝ)) (w := (273401/2500000 : ℝ)) (t := (161721/5000000 : ℝ)) (r := (6131/100000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(57/20 : ℝ)=(20/57 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(1470317/1000000 : ℝ)) (by norm_num) (by norm_num) 20 57 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (143/50 : ℝ)-1=(93/50 : ℝ) by norm_num,show 1/(34641/50000 : ℝ)=(50000/34641 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/34641 : ℝ)) (X:=(19790011/10000000 : ℝ)) (by norm_num) (by norm_num) 93 50 (by decide) (by norm_num)))
       (by simpa only [show (57/20 : ℝ)-1=(37/20 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18025009/5000000 : ℝ)) (by norm_num) 37 20 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(560587/2000000 : ℝ)) (by norm_num) (by norm_num) 57 20 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(1166007/5000000 : ℝ)) (by norm_num) (by norm_num) 57 20 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(273401/2500000 : ℝ)) (by norm_num) (by norm_num) 57 20 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(161721/5000000 : ℝ)) (by norm_num) (by norm_num) 57 20 (by decide) (by norm_num)))
       (by simpa only [show (37292219/36757925 : ℝ)/(2+(34641/50000 : ℝ))=(74584438000/197964951197 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(74584438000/197964951197 : ℝ)) (X:=(6131/100000 : ℝ)) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (287/100 : ℝ) with hi15 | lo15
  · exact ⟨(143/50 : ℝ), (287/100 : ℝ), (186391781/183542075 : ℝ), (69133/100000 : ℝ), by norm_num, lo14.le, hi15, by norm_num,
      dominant271_cell_of_bounds (k₀ := (7341683/5000000 : ℝ)/(3*((7341683/5000000 : ℝ)-1))) (ep := (199429/100000 : ℝ)) (c := (18150383/5000000 : ℝ)) (u := (1395227/5000000 : ℝ)) (v := (580033/2500000 : ℝ)) (w := (217029/2000000 : ℝ)) (t := (319571/10000000 : ℝ)) (r := (121963/2000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(143/50 : ℝ)=(50/143 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(7341683/5000000 : ℝ)) (by norm_num) (by norm_num) 50 143 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (287/100 : ℝ)-1=(187/100 : ℝ) by norm_num,show 1/(69133/100000 : ℝ)=(100000/69133 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/69133 : ℝ)) (X:=(199429/100000 : ℝ)) (by norm_num) (by norm_num) 187 100 (by decide) (by norm_num)))
       (by simpa only [show (143/50 : ℝ)-1=(93/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18150383/5000000 : ℝ)) (by norm_num) 93 50 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(1395227/5000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(580033/2500000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(217029/2000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(319571/10000000 : ℝ)) (by norm_num) (by norm_num) 143 50 (by decide) (by norm_num)))
       (by simpa only [show (186391781/183542075 : ℝ)/(2+(69133/100000 : ℝ))=(745567124000/1975889170839 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(745567124000/1975889170839 : ℝ)) (X:=(121963/2000000 : ℝ)) (by norm_num) 287 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (72/25 : ℝ) with hi16 | lo16
  · exact ⟨(287/100 : ℝ), (72/25 : ℝ), (13801707/13577525 : ℝ), (34493/50000 : ℝ), by norm_num, lo15.le, hi16, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14663727/10000000 : ℝ)/(3*((14663727/10000000 : ℝ)-1))) (ep := (4019383/2000000 : ℝ)) (c := (18276629/5000000 : ℝ)) (u := (694507/2500000 : ℝ)) (v := (230831/1000000 : ℝ)) (w := (1076751/10000000 : ℝ)) (t := (315747/10000000 : ℝ)) (r := (606543/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(287/100 : ℝ)=(100/287 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14663727/10000000 : ℝ)) (by norm_num) (by norm_num) 100 287 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (72/25 : ℝ)-1=(47/25 : ℝ) by norm_num,show 1/(34493/50000 : ℝ)=(50000/34493 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/34493 : ℝ)) (X:=(4019383/2000000 : ℝ)) (by norm_num) (by norm_num) 47 25 (by decide) (by norm_num)))
       (by simpa only [show (287/100 : ℝ)-1=(187/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18276629/5000000 : ℝ)) (by norm_num) 187 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(694507/2500000 : ℝ)) (by norm_num) (by norm_num) 287 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(230831/1000000 : ℝ)) (by norm_num) (by norm_num) 287 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1076751/10000000 : ℝ)) (by norm_num) (by norm_num) 287 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(315747/10000000 : ℝ)) (by norm_num) (by norm_num) 287 100 (by decide) (by norm_num)))
       (by simpa only [show (13801707/13577525 : ℝ)/(2+(34493/50000 : ℝ))=(9201138000/24347760931 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(9201138000/24347760931 : ℝ)) (X:=(606543/10000000 : ℝ)) (by norm_num) 72 25 (by decide) (by norm_num)))
       (by norm_num)⟩
  rcases le_or_gt p (289/100 : ℝ) with hi17 | lo17
  · exact ⟨(72/25 : ℝ), (289/100 : ℝ), (372509743/366106225 : ℝ), (68841/100000 : ℝ), by norm_num, lo16.le, hi17, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14644249/10000000 : ℝ)/(3*((14644249/10000000 : ℝ)-1))) (ep := (5063011/2500000 : ℝ)) (c := (18403753/5000000 : ℝ)) (u := (1382829/5000000 : ℝ)) (v := (2296549/10000000 : ℝ)) (w := (534211/5000000 : ℝ)) (t := (9749/312500 : ℝ)) (r := (603283/10000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(72/25 : ℝ)=(25/72 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14644249/10000000 : ℝ)) (by norm_num) (by norm_num) 25 72 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (289/100 : ℝ)-1=(189/100 : ℝ) by norm_num,show 1/(68841/100000 : ℝ)=(100000/68841 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(100000/68841 : ℝ)) (X:=(5063011/2500000 : ℝ)) (by norm_num) (by norm_num) 189 100 (by decide) (by norm_num)))
       (by simpa only [show (72/25 : ℝ)-1=(47/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18403753/5000000 : ℝ)) (by norm_num) 47 25 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(1382829/5000000 : ℝ)) (by norm_num) (by norm_num) 72 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2296549/10000000 : ℝ)) (by norm_num) (by norm_num) 72 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(534211/5000000 : ℝ)) (by norm_num) (by norm_num) 72 25 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(9749/312500 : ℝ)) (by norm_num) (by norm_num) 72 25 (by decide) (by norm_num)))
       (by simpa only [show (372509743/366106225 : ℝ)/(2+(68841/100000 : ℝ))=(1490038972000/3936974545409 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(1490038972000/3936974545409 : ℝ)) (X:=(603283/10000000 : ℝ)) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by norm_num)⟩
  exact ⟨(289/100 : ℝ), (29/10 : ℝ), (372374531/365623325 : ℝ), (34349/50000 : ℝ), by norm_num, lo17.le, hb, by norm_num,
      dominant271_cell_of_bounds (k₀ := (14624933/10000000 : ℝ)/(3*((14624933/10000000 : ℝ)-1))) (ep := (1275517/625000 : ℝ)) (c := (18531761/5000000 : ℝ)) (u := (1376671/5000000 : ℝ)) (v := (2284847/10000000 : ℝ)) (w := (1060157/10000000 : ℝ)) (t := (154117/5000000 : ℝ)) (r := (120007/2000000 : ℝ))
       (by norm_num) (by norm_num) (by norm_num)
       (fun _ ha => sharp_cyclic_floor_of_anchor_root (by norm_num) ha (by norm_num) (by simpa only [show 1/(289/100 : ℝ)=(100/289 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3 : ℝ)) (X:=(14624933/10000000 : ℝ)) (by norm_num) (by norm_num) 100 289 (by decide) (by norm_num))))
       (by norm_num) (by norm_num) (by norm_num)
       (by simpa only [show (29/10 : ℝ)-1=(19/10 : ℝ) by norm_num,show 1/(34349/50000 : ℝ)=(50000/34349 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(50000/34349 : ℝ)) (X:=(1275517/625000 : ℝ)) (by norm_num) (by norm_num) 19 10 (by decide) (by norm_num)))
       (by simpa only [show (289/100 : ℝ)-1=(189/100 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(2 : ℝ)) (X:=(18531761/5000000 : ℝ)) (by norm_num) 189 100 (by decide) (by norm_num)))
       (by norm_num)
       (by simpa only [show 2*(8/25 : ℝ)=(16/25 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(16/25 : ℝ)) (X:=(1376671/5000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/10 : ℝ)=(3/5 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/5 : ℝ)) (X:=(2284847/10000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(23/100 : ℝ)=(23/50 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(23/50 : ℝ)) (X:=(1060157/10000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show 2*(3/20 : ℝ)=(3/10 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (rpow_le_of_pow_le (x:=(3/10 : ℝ)) (X:=(154117/5000000 : ℝ)) (by norm_num) (by norm_num) 289 100 (by decide) (by norm_num)))
       (by simpa only [show (372374531/365623325 : ℝ)/(2+(34349/50000 : ℝ))=(744749062000/1964845123617 : ℝ) by norm_num,Nat.cast_ofNat,Nat.cast_one,div_one] using
        (le_rpow_of_pow_le (x:=(744749062000/1964845123617 : ℝ)) (X:=(120007/2000000 : ℝ)) (by norm_num) 29 10 (by decide) (by norm_num)))
       (by norm_num)⟩


end HlawkaSchatten.MiddlePrimal
end

section
section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFactsPeakUpper0_ :
    (4049/4000 : ℝ)<cyclicRatio (11/4 : ℝ) (24461/25000 : ℝ) ∧
    scalarEnvelope (11/4 : ℝ) (972713/1000000 : ℝ)<cyclicRatio (11/4 : ℝ) (24461/25000 : ℝ) ∧
    (335329/500000 : ℝ)*(3:ℝ)^(1/(11/4 : ℝ))≤1 := by
  let v0:ℝ:= (11/4 : ℝ)
  have h0:RatInterval.Contains ⟨11/4,11/4⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11/4:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (24461/25000 : ℝ)
  have h8:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v10:ℝ:= (539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨539/25000,539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v12:ℝ:= (25539/25000 : ℝ)
  have h12:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨4/11,4/11⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (972713/1000000 : ℝ)
  have h16:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨4709112344677/5000000000000,9418224689357/10000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9418224689354,9418224689357)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9418224689354,9418224689357)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨130768783/5000000000000,261537569/10000000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (261537566,261537569)) (right:=powerIntervalFromScaled (539/25000:ℚ) (261537566,261537569)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨8408964152537/1250000000000,67271713220299/10000000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67271713220296,67271713220299)) (right:=powerIntervalFromScaled (2:ℚ) (67271713220296,67271713220299)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨2316850383401/2500000000000,9267401533607/10000000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9267401533604,9267401533607)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9267401533604,9267401533607)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨14709112344677/5000000000000,29418224689357/10000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨130768783/2500000000000,261537569/5000000000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨16818059073857/2500000000000,67272236295437/10000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨4816850383401/2500000000000,19267401533607/10000000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨4816850383401/5000000000000,2408425191701/2500000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨14804917297637/10000000000000,14804917297641/10000000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14709112344677/5000000000000:ℚ) (14804917297637,14804917297640)) (right:=powerIntervalFromScaled (29418224689357/10000000000000:ℚ) (14804917297638,14804917297641)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨10000028274687/5000000000000,10000028274689/5000000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (16818059073857/2500000000000:ℚ) (20000056549374,20000056549377)) (right:=powerIntervalFromScaled (67272236295437/10000000000000:ℚ) (20000056549375,20000056549378)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨1973043210457/2000000000000,9865216052289/10000000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4816850383401/5000000000000:ℚ) (9865216052285,9865216052288)) (right:=powerIntervalFromScaled (2408425191701/2500000000000:ℚ) (9865216052286,9865216052289)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨13509063338409/10000000000000,844316458651/625000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨3727680198843/2500000000000,119285766363/80000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14910720795372,14910720795375)) (right:=powerIntervalFromScaled (3:ℚ) (14910720795372,14910720795375)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨380804898393/250000000000,3808048983931/2500000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨126934966131/250000000000,2538699322621/5000000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨3429535297741/10000000000000,214345956109/625000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨405683541349/625000000000,6490936661591/10000000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨134783947711/10000000000000,26956789543/2000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨410654043891/625000000000,6570464702259/10000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨10122521671079/10000000000000,1265315208887/1250000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨134783947711/5000000000000,26956789543/1000000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨5061248105319/5000000000000,506124810547/500000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (10122521671079/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(506124810547/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(119285766363/80000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(24461/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num] using ((by norm_num : (4049/4000 : ℝ)<(10122521671079/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (506124810547/500000000000 : ℝ)<(10122521671079/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(335329/500000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellPeakUpper0_0 (p : ℝ) (ha : (11/4 : ℝ)≤p) (hb : p≤(1101/400 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(11/4:ℚ), (1101/400:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨400/1101,4/11⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,4/12111⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨9417711508691/10000000000000,9418224689357/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9417711508691,9418224689357)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9417711508691,9418224689357)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨16190051/625000000000,261537569/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (259040816,261537569)) (right:=powerIntervalFromScaled (539/25000:ℚ) (259040816,261537569)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨8408964152537/1250000000000,13477677455469/2000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67271713220296,67388387277345)) (right:=powerIntervalFromScaled (2:ℚ) (67271713220296,67388387277345)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨9266760571209/10000000000000,9267401533607/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9266760571209,9267401533607)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9266760571209,9267401533607)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨29417711508691/10000000000000,29418224689357/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨16190051/312500000000,261537569/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨8409028912741/1250000000000,67388910352483/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨19266760571209/10000000000000,19267401533607/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨2408345071401/2500000000000,2408425191701/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14799548267479/10000000000000,14804917297641/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (29417711508691/10000000000000:ℚ) (14799548267479,14804823383816)) (right:=powerIntervalFromScaled (29418224689357/10000000000000:ℚ) (14799642062573,14804917297641)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19987468656647/10000000000000,2501582891823/1250000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (8409028912741/1250000000000:ℚ) (19987468656647,20000056009533)) (right:=powerIntervalFromScaled (67388910352483/10000000000000:ℚ) (20000056400194,20012663134584)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9865096711771/10000000000000,2466334410967/2500000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2408345071401/2500000000000:ℚ) (9865096711771,9865218410275)) (right:=powerIntervalFromScaled (2408425191701/2500000000000:ℚ) (9865216052286,9865337643868)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6750280415221/5000000000000,6761241212531/5000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨1863163931907/1250000000000,119285766363/80000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14905311455256,14910720795375)) (right:=powerIntervalFromScaled (3:ℚ) (14905311455256,14910720795375)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15226669970231/10000000000000,3808048983931/2500000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5075556656743/10000000000000,2538699322621/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨685658224859/2000000000000,686155895231/2000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨3238758787469/5000000000000,3249719584779/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨33665589033/2500000000000,134903288229/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205277858193/10000000000000,-205266673001/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-565027304677/10000000000000,-17640104711/312500000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-96035224309/5000000000000,-95941097179/5000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2158023664459/2000000000000,10790292766929/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨29417711508691, 20000000000000, 1⟩ ⟨29418224689357, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10982363215547/10000000000000,-10982000516653/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-1003497561/10000000000000,-99391773/1000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-1003497561/5000000000000,-99391773/500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨23314599175041/5000000000000,23355035321889/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨582839891937/125000000000,23354041404159/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨6411238811307/500000000000,16070499741237/1250000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨3805515642127/2000000000000,9555502726889/5000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19061624478397/10000000000000,19078953765573/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨8409028912741, 5000000000000, 2⟩ ⟨67388910352483, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-25687777469/5000000000000,49380975381/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨1879835567/5000000000000,4122370029/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1288924717/10000000000000,1414294249/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨3339613/40000000000,114901493/1250000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1313844104769/2000000000000,1314341775141/2000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨354752645163/400000000000,1777316355487/2000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨2186124992343/2000000000000,689484011933/625000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨2423542574033/2500000000000,9803449690043/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨4847502599691/5000000000000,9804368901987/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4195823393363/10000000000000,4224270951879/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨11475359073581/5000000000000,23366972302733/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256393824487/10000000000000,-256376091489/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-705724001901/10000000000000,-352517125797/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨7/4,701/400⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨2381679018171/2500000000000,9527375015659/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9526716072684,9527375015659)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9526716072684,9527375015659)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-705724001901/10000000000000,-352517125797/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨2408345071401/1250000000000,2408425191701/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-45786368659/1250000000000,-365920775753/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-11672160193/312500000000,-373176453883/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨2408345071401, 1250000000000, -1⟩ ⟨2408425191701, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨6885504611/10000000000000,7588350423/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨134594446987/5000000000000,269195468289/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨185350137/10000000000000,40854991/2000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨185350137/10000000000000,40854991/2000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨362679003/2000000000000,909944859/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨362679003/1000000000000,909944859/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨509234529891/10000000000000,140809747263/2500000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(6761241212531/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(2466334410967/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (11475359073581/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(140809747263/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (6761241212531/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2466334410967/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(11475359073581/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (140809747263/2500000000000 : ℝ)≤(11475359073581/5000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_1 (p : ℝ) (ha : (1101/400 : ℝ)≤p) (hb : p≤(551/200 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(1101/400:ℚ), (551/200:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨200/551,400/1101⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨4/12111,4/6061⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨9417198355989/10000000000000,4708855754347/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9417198355989,9417711508694)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9417198355989,9417711508694)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨256567901/10000000000000,259040819/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (256567901,259040819)) (right:=powerIntervalFromScaled (539/25000:ℚ) (256567901,259040819)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨33694193638671/5000000000000,67505263690403/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67388387277342,67505263690403)) (right:=powerIntervalFromScaled (2:ℚ) (67388387277342,67505263690403)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨1853223930629/2000000000000,2316690142803/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9266119653145,9266760571212)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9266119653145,9266760571212)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨29417198355989/10000000000000,14708855754347/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨256567901/5000000000000,259040819/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨8423612551643/1250000000000,67505781772041/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨3853223930629/2000000000000,4816690142803/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨2408264956643/2500000000000,4816690142803/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14794190926739/10000000000000,14799548267483/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (29417198355989/10000000000000:ℚ) (14794190926739,14799454476458)) (right:=powerIntervalFromScaled (14708855754347/5000000000000:ℚ) (14794284599327,14799548267483)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9993739697673/5000000000000,10006325496963/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (8423612551643/1250000000000:ℚ) (19987479395346,20000055328498)) (right:=powerIntervalFromScaled (67505781772041/10000000000000:ℚ) (20000055714454,20012650993926)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9865099182401/10000000000000,4932669944703/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2408264956643/2500000000000:ℚ) (9865099182401,9865220768259)) (right:=powerIntervalFromScaled (4816690142803/5000000000000:ℚ) (9865218410273,9865339889406)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨2701093173129/2000000000000,13527371042479/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14899913889527/10000000000000,14905311455259/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14899913889527,14905311455259)) (right:=powerIntervalFromScaled (3:ℚ) (14899913889527,14905311455259)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨3044231206597/2000000000000,3045333994047/2000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5073718677661/10000000000000,1015111331349/2000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨857073233919/2500000000000,1715388385171/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6472628957521/10000000000000,1298906826871/2000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨67330055297/5000000000000,134900817599/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205266673003/10000000000000,-205255488421/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-141377421031/2500000000000,-282482865939/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-192237777807/10000000000000,-192049518097/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2697485971031/2500000000000,10790118322297/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨29417198355989, 20000000000000, 1⟩ ⟨14708855754347, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-1372794512513/1250000000000,-10981993402221/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-993917743/10000000000000,-246107341/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-993917743/5000000000000,-246107341/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨5838758830471/1250000000000,46791083199963/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨23354041404141/5000000000000,9357822868247/2000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨32140999482449/2500000000000,128904010010103/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9522443452617/5000000000000,1912837414171/1000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨381579045813/200000000000,19096281570983/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨8423612551643, 5000000000000, 2⟩ ⟨67505781772041, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-51394665749/10000000000000,2471092553/500000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨3766786577/10000000000000,4129484461/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1291364781/10000000000000,1416733937/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨835852507/10000000000000,230025673/2500000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3284611614829/5000000000000,1642926766081/2500000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4436021004597/5000000000000,55561199901/62500000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1366324842059/1250000000000,2757944487791/2500000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4848836558781/5000000000000,980702112013/1000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9698508970069/10000000000000,4903970611411/5000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4189492562173/10000000000000,4217897362231/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨11496852741029/5000000000000,11705404744453/5000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256376091491/10000000000000,-256358359719/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-353158066029/5000000000000,-352813192563/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨701/400,351/200⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9526057175287/10000000000000,9526716072687/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9526057175287,9526716072687)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9526057175287,9526716072687)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-353158066029/5000000000000,-352813192563/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨2408264956643/1250000000000,4816690142803/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-366610477239/10000000000000,-366240283371/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-186920893261/5000000000000,-373509126173/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨2408264956643, 1250000000000, -1⟩ ⟨4816690142803, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨3449324467/5000000000000,7601503151/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨26918896139/1000000000000,269195529563/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨92852007/5000000000000,204629067/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨92852007/5000000000000,204629067/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨906667269/5000000000000,1819823059/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨906667269/2500000000000,1819823059/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨20409018677/400000000000,564234184901/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13527371042479/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4932669944703/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (11496852741029/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(564234184901/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13527371042479/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4932669944703/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(11496852741029/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (564234184901/10000000000000 : ℝ)≤(11496852741029/5000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_2 (p : ℝ) (ha : (551/200 : ℝ)≤p) (hb : p≤(1103/400 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(551/200:ℚ), (1103/400:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨400/1103,200/551⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨4/6061,12/12133⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨588542826953/625000000000,1177149794499/1250000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9416685231248,9417198355992)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9416685231248,9417198355992)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨127059297/5000000000000,8017747/312500000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (254118594,256567904)) (right:=powerIntervalFromScaled (539/25000:ℚ) (254118594,256567904)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨84381579613/12500000000,67622342810433/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67505263690400,67622342810433)) (right:=powerIntervalFromScaled (2:ℚ) (67505263690400,67622342810433)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨9265478779409/10000000000000,2316529913287/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9265478779409,9266119653148)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9265478779409,9266119653148)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨1838542826953/625000000000,3677149794499/1250000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨127059297/2500000000000,8017747/156250000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨16876442981897/2500000000000,67622855946241/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨19265478779409/10000000000000,4816529913287/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨1204092423713/1250000000000,4816529913287/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14788845237643/10000000000000,14794190926743/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1838542826953/625000000000:ℚ) (14788845237643,14794097258219)) (right:=powerIntervalFromScaled (3677149794499/1250000000000:ℚ) (14788938788023,14794190926743)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9993745060829/5000000000000,1000631944123/500000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (16876442981897/2500000000000:ℚ) (19987490121658,20000054655788)) (right:=powerIntervalFromScaled (67622855946241/10000000000000:ℚ) (20000055037098,20012638882460)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨394604066113/400000000000,4932671067573/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1204092423713/1250000000000:ℚ) (9865101652825,9865223126241)) (right:=powerIntervalFromScaled (4816529913287/5000000000000:ℚ) (9865220768257,9865342135146)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨3377590944417/2500000000000,13532252559869/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨2978905612027/2000000000000,1489991388953/1000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14894528060135,14899913889530)) (right:=powerIntervalFromScaled (3:ℚ) (14894528060135,14899913889530)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15215654085111/10000000000000,15221156032989/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5071884695037/10000000000000,5073718677663/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3428294740923/10000000000000,1715387035341/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6467747440131/10000000000000,1622409055583/2500000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨67328932427/5000000000000,5395933887/400000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205255488423/10000000000000,-205244304451/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-565992009327/10000000000000,-282724029381/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-192405094211/10000000000000,-192216829053/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨84295073847/78125000000,5394971942063/5000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨1838542826953, 1250000000000, 1⟩ ⟨3677149794499, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10982348978337/10000000000000,-10981986281469/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-984429377/10000000000000,-48751579/500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-984429377/5000000000000,-48751579/250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨46791083199953/10000000000000,23436118130957/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨46789114341199/10000000000000,23435143099377/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨128904010010003/10000000000000,25848962838613/2000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨4765548874203/2500000000000,957287136363/500000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨1909628011267/1000000000000,19113609386237/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨16876442981897, 10000000000000, 2⟩ ⟨67622855946241, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-2056555577/400000000000,4946261459/1000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨471738543/1250000000000,4136605213/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨323451753/2500000000000,1419175791/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨418400849/5000000000000,460496731/5000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3284612964659/5000000000000,6571705259077/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8875263204277/10000000000000,1778599506297/2000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨2732643098011/2500000000000,11031811592927/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9701170695279/10000000000000,9810587326371/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9702007496977/10000000000000,9811508319833/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨1045793923733/2500000000000,4211537829821/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨4607346717049/2000000000000,5863672144897/2500000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256358359721/10000000000000,-10253625167/400000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-706908176931/10000000000000,-706218433377/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨351/200,703/400⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4762699161731/5000000000000,952605717529/1000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9525398323462,9526057175290)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9525398323462,9526057175290)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-706908176931/10000000000000,-706218433377/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨1204092423713/625000000000,4816529913287/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-73385996271/2000000000000,-366559767141/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-187087217463/5000000000000,-373841786519/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨1204092423713, 625000000000, -1⟩ ⟨4816529913287, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨1727951291/2500000000000,1522933557/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨168243143/6250000000,134597795421/5000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨186058211/10000000000000,409967/20000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨186058211/10000000000000,409967/20000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨226659257/1250000000000,227469551/1250000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨226659257/625000000000,227469551/625000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨127804338387/2500000000000,70653791729/1250000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13532252559869/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4932671067573/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (4607346717049/2000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(70653791729/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13532252559869/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4932671067573/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(4607346717049/2000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (70653791729/1250000000000 : ℝ)≤(4607346717049/2000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_3 (p : ℝ) (ha : (1103/400 : ℝ)≤p) (hb : p≤(69/25 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(1103/400:ℚ), (69/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨25/69,400/1103⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨12/12133,1/759⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨4708086067233/5000000000000,9416685231251/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9416172134466,9416685231251)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9416172134466,9416685231251)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨251692669/10000000000000,254118597/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (251692669,254118597)) (right:=powerIntervalFromScaled (539/25000:ℚ) (251692669,254118597)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨6762234281043/1000000000000,16934906247251/2500000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67622342810430,67739624989004)) (right:=powerIntervalFromScaled (2:ℚ) (67622342810430,67739624989004)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨4632418974999/5000000000000,2316369694853/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9264837949998,9265478779412)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9264837949998,9265478779412)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨14708086067233/5000000000000,29416685231251/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨251692669/5000000000000,254118597/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨8452855774471/1250000000000,33870066613099/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨9632418974999/5000000000000,4816369694853/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9632418974999/10000000000000,4816369694853/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨7391755581289/5000000000000,14788845237647/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14708086067233/5000000000000:ℚ) (14783511162578,14788751691325)) (right:=powerIntervalFromScaled (29416685231251/10000000000000:ℚ) (14783604591047,14788845237647)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19987500835537/10000000000000,800505072001/400000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (8452855774471/1250000000000:ℚ) (19987500835537,20000053991302)) (right:=powerIntervalFromScaled (33870066613099/5000000000000:ℚ) (20000054368020,20012626800025)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9865104123043/10000000000000,4932672190543/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9632418974999/10000000000000:ℚ) (9865104123043,9865225484221)) (right:=powerIntervalFromScaled (4816369694853/5000000000000:ℚ) (9865223126239,9865344381086)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6757627290823/5000000000000,3384281748081/2500000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨7444576964597/5000000000000,7447264030069/5000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14889153929194,14894528060138)) (right:=powerIntervalFromScaled (3:ℚ) (14889153929194,14894528060138)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15210164087907/10000000000000,3043130817023/2000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5070054695969/10000000000000,5071884695039/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1714148270029/5000000000000,3430771377153/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨1615718251919/2500000000000,3242372709177/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨67327809457/5000000000000,134895876957/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205244304453/10000000000000,-20523312109/1000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-566474280291/10000000000000,-113186066281/2000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-19257239783/1000000000000,-24048015903/1250000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10789595027169/10000000000000,5394884726209/5000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨14708086067233, 10000000000000, 1⟩ ⟨29416685231251, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-1372792731281/1250000000000,-10981979154393/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-975031593/10000000000000,-965723511/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-975031593/5000000000000,-965723511/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨2929514766369/625000000000,1173838251833/250000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨23435143099359/5000000000000,23475799313149/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨32311203548241/2500000000000,129586412208583/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨1192468999151/625000000000,19163111211473/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9556803972173/5000000000000,19130937211223/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨8452855774471, 5000000000000, 2⟩ ⟨33870066613099, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-51433224807/10000000000000,49503267127/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨3781036433/10000000000000,4143732289/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨324062853/2500000000000,710809907/5000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨418875413/5000000000000,460942129/5000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6569228622847/10000000000000,3285851729971/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8878479724281/10000000000000,8896198429313/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5465272964793/5000000000000,88254760939/80000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨1940932608223/2000000000000,4907074160281/5000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9705500791941/10000000000000,490753510241/500000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨2088436375667/5000000000000,4205192314087/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨1442487653809/625000000000,1468663098739/625000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256340629177/10000000000000,-128161449929/5000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-707500136529/10000000000000,-353405198179/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨703/400,44/25⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨2381184879301/2500000000000,1905079664693/2000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9524739517204,9525398323465)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9524739517204,9525398323465)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-707500136529/10000000000000,-353405198179/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9632418974999/5000000000000,4816369694853/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-183624730809/5000000000000,-183439613531/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-374507071387/10000000000000,-374174434923/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9632418974999, 5000000000000, -1⟩ ⟨4816369694853, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨1384994661/2000000000000,305113773/400000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨53837819241/2000000000000,269195652127/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨18641273/1000000000000,205338253/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨18641273/1000000000000,205338253/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨181321357/1000000000000,909844881/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨181321357/500000000000,909844881/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨51221019619/1000000000000,283113716439/5000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3384281748081/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4932672190543/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (1442487653809/625000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(283113716439/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3384281748081/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4932672190543/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(1442487653809/625000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (283113716439/5000000000000 : ℝ)≤(1442487653809/625000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_4 (p : ℝ) (ha : (69/25 : ℝ)≤p) (hb : p≤(553/200 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(69/25:ℚ), (553/200:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨200/553,25/69⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨1/759,12/6083⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨4707573012387/5000000000000,9416172134469/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9415146024774,9416172134469)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9415146024774,9416172134469)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨123455037/5000000000000,1966349/78125000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (246910074,251692672)) (right:=powerIntervalFromScaled (539/25000:ℚ) (246910074,251692672)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨67739624989001/10000000000000,33987399965547/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67739624989001,67974799931094)) (right:=powerIntervalFromScaled (2:ℚ) (67739624989001,67974799931094)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨4631778212069/5000000000000,9264837950001/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9263556424138,9264837950001)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9263556424138,9264837950001)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨14707573012387/5000000000000,29416172134469/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨123455037/2500000000000,1966349/39062500000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨67740118809149/10000000000000,33987651658219/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨9631778212069/5000000000000,19264837950001/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9631778212069/10000000000000,9632418975001/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14772877704889/10000000000000,14783511162581/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14707573012387/5000000000000:ℚ) (14772877704889,14783324317799)) (right:=powerIntervalFromScaled (29416172134469/10000000000000:ℚ) (14773064079999,14783511162581)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19974999754399/10000000000000,2503147941609/1250000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (67740118809149/10000000000000:ℚ) (19974999754399,20000052825782)) (right:=powerIntervalFromScaled (33987651658219/5000000000000:ℚ) (20000053565659,20025183532872)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨1233123463449/1250000000000,2466366888163/2500000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9631778212069/10000000000000:ℚ) (9864987707592,9865230200172)) (right:=powerIntervalFromScaled (9632418975001/10000000000000:ℚ) (9865225484219,9865467552652)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13511674956459/10000000000000,13555370817323/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨1859805076491/1250000000000,14889153929197/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14878440611928,14889153929197)) (right:=powerIntervalFromScaled (3:ℚ) (14878440611928,14889153929197)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15199219791521/10000000000000,15210164087911/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5066406597173/10000000000000,5070054695971/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1713532915643/5000000000000,686400415309/2000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6444629182677/10000000000000,6488325043541/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨33633111837/2500000000000,16876536551/1250000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-51308280273/2500000000000,-41042151239/2000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-28373478991/500000000000,-283190843549/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-48229369603/2500000000000,-192540920861/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5394623098031/5000000000000,2697398756793/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨14707573012387, 10000000000000, 1⟩ ⟨29416172134469, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-686407031599/625000000000,-10981787116923/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-965723523/10000000000000,-473686549/5000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-965723523/5000000000000,-473686549/2500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨4695353007331/1000000000000,5889567615171/1250000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨5868949828283/1250000000000,11778661543793/2500000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨16198301526061/1250000000000,130271996674351/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19063749021499/10000000000000,19231143813223/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9565467541467/5000000000000,19165593596909/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨67740118809149, 40000000000000, 2⟩ ⟨33987651658219, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-10184457541/1000000000000,100208730289/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨3610381097/10000000000000,4335769759/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1237301369/10000000000000,744018541/5000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨797394851/10000000000000,965486827/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1313599584691/2000000000000,3286467084357/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4437232652821/5000000000000,4454928000739/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10879942541513/10000000000000,11082721235873/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9655367261203/10000000000000,154289766119/156250000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨4828082328027/5000000000000,9875510518443/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4153324530221/10000000000000,841967237413/2000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨5734287646229/2500000000000,5944340760387/2500000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-12816144993/500000000000,-256287444901/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-708732818113/10000000000000,-353676673963/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨44/25,353/200⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4761711020691/5000000000000,9524739517207/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9523422041382,9524739517207)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9523422041382,9524739517207)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-708732818113/10000000000000,-353676673963/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9631778212069/5000000000000,9632418975001/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-183956898329/5000000000000,-367173266529/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-93793077121/2500000000000,-46813383923/1250000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9631778212069, 5000000000000, -1⟩ ⟨9632418975001, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨3296637363/5000000000000,1599808391/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨269185919577/10000000000000,26919901311/1000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨22185209/1250000000000,215333421/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨22185209/1250000000000,215333421/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨904948969/5000000000000,1822831911/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨904948969/2500000000000,1822831911/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨121707376671/2500000000000,594877248267/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13555370817323/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(2466366888163/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (5734287646229/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(594877248267/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13555370817323/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2466366888163/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(5734287646229/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (594877248267/10000000000000 : ℝ)≤(5734287646229/2500000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_5 (p : ℝ) (ha : (553/200 : ℝ)≤p) (hb : p≤(277/100 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(553/200:ℚ), (277/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨100/277,200/553⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨12/6083,8/3047⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨94141200269/100000000000,9415146024777/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9414120026900,9415146024777)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9414120026900,9415146024777)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨60554589/2500000000000,246910077/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (242218356,246910077)) (right:=powerIntervalFromScaled (539/25000:ℚ) (242218356,246910077)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨67974799931091/10000000000000,34105395670719/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (67974799931091,68210791341438)) (right:=powerIntervalFromScaled (2:ℚ) (67974799931091,68210791341438)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨9262275075541/10000000000000,9263556424141/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9262275075541,9263556424141)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9262275075541,9263556424141)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨294141200269/100000000000,29415146024777/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨60554589/1250000000000,246910077/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨67975284367803/10000000000000,8526410645199/1250000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨19262275075541/10000000000000,19263556424141/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨963113753777/1000000000000,9631778212071/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14762290255961/10000000000000,3693219426223/2500000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (294141200269/100000000000:ℚ) (14762290255961,14772691345942)) (right:=powerIntervalFromScaled (29415146024777/10000000000000:ℚ) (14762476147548,14772877704892)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9987521837853/5000000000000,10012568381639/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (67975284367803/10000000000000:ℚ) (19975043675706,20000051549326)) (right:=powerIntervalFromScaled (8526410645199/1250000000000:ℚ) (20000052271496,20025136763278)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9864992870443/10000000000000,9865471823253/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (963113753777/1000000000000:ℚ) (9864992870443,9865234916113)) (right:=powerIntervalFromScaled (9631778212071/10000000000000:ℚ) (9865230200170,9865471823253)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13521430336549/10000000000000,2713012197439/2000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14867773637853/10000000000000,14878440611931/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14867773637853,14878440611931)) (right:=powerIntervalFromScaled (3:ℚ) (14867773637853,14878440611931)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨3037664567497/2000000000000,607968791661/400000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5062774279161/10000000000000,202656263887/400000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3427073844579/10000000000000,1715996132487/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨1286987802561/2000000000000,6478569663451/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨134528176747/10000000000000,135007129557/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-205210756197/10000000000000,-102594196869/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-284216897333/5000000000000,-113469181737/2000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-193252014389/10000000000000,-96437717529/5000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5394448695401/5000000000000,337163943627/312500000000⟩ v72:= contains_log_of_witnesses h34 ⟨294141200269, 200000000000, 1⟩ ⟨29415146024777, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10982498210453/10000000000000,-549088641293/500000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-94737311/1000000000000,-232342843/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-94737311/500000000000,-232342843/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨47116540921359/10000000000000,9456023540417/2000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨47114646175139/10000000000000,47278258959341/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨130271996674259/10000000000000,1047686218539/80000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19098305561263/10000000000000,4816485084813/2500000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨4791397702333/2500000000000,19200249297441/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨67975284367803, 40000000000000, 2⟩ ⟨8526410645199, 5000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-50971868089/5000000000000,313592281/31250000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨906169057/2500000000000,2175030411/5000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1242203309/10000000000000,149293751/1000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨799350253/10000000000000,967209967/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3284003867513/5000000000000,6572926155421/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4440442951953/5000000000000,4458107208131/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5439914544841/5000000000000,11082847740373/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4831126039973/5000000000000,2470426169899/2500000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9663051430199/10000000000000,9882671889563/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4140844009851/10000000000000,4197186488419/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨5755671958383/2500000000000,23866322580741/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256287444903/10000000000000,-256251994849/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-354958111191/5000000000000,-708536765757/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨353/200,177/100⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4761052373897/5000000000000,1904684408277/2000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9522104747794,9523422041385)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9522104747794,9523422041385)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-354958111191/5000000000000,-708536765757/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨963113753777/500000000000,9631778212071/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-36855263441/1000000000000,-367812022949/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-93959374453/2500000000000,-375172308481/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨963113753777, 500000000000, -1⟩ ⟨9631778212071, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨6619674071/10000000000000,8025474863/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨53837212091/2000000000000,134599564821/5000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨89096199/5000000000000,43209017/2000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨89096199/5000000000000,43209017/2000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨1809783033/10000000000000,227836563/1250000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨1809783033/5000000000000,227836563/625000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨97763280207/2000000000000,596881175977/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(2713012197439/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9865471823253/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (5755671958383/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(596881175977/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (2713012197439/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9865471823253/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(5755671958383/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (596881175977/10000000000000 : ℝ)≤(5755671958383/2500000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_6 (p : ℝ) (ha : (277/100 : ℝ)≤p) (hb : p≤(111/40 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(277/100:ℚ), (111/40:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨40/111,100/277⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨8/3047,4/1221⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨294159191901/312500000000,9414120026903/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9413094140832,9414120026903)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9413094140832,9414120026903)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨23761579/1000000000000,242218359/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (237615790,242218359)) (right:=powerIntervalFromScaled (539/25000:ℚ) (237615790,242218359)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨13642158268287/2000000000000,6844760205461/1000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (68210791341435,68447602054610)) (right:=powerIntervalFromScaled (2:ℚ) (68210791341435,68447602054610)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨4630496952091/5000000000000,1157784384443/1250000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9260993904182,9262275075544)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9260993904182,9262275075544)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨919159191901/312500000000,29414120026903/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨23761579/500000000000,242218359/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨13642253314603/2000000000000,1069501351427/156250000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨9630496952091/5000000000000,2407784384443/1250000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9630496952091/10000000000000,2407784384443/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨3687937130153/2500000000000,2952458051193/2000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (919159191901/312500000000:ℚ) (14751748520612,14762104380493)) (right:=powerIntervalFromScaled (29414120026903/10000000000000:ℚ) (14751933931012,14762290255965)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨3995017493031/2000000000000,1251568136843/625000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (13642253314603/2000000000000:ℚ) (19975087465155,20000050303879)) (right:=powerIntervalFromScaled (1069501351427/156250000000:ℚ) (20000051008767,20025090189488)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9864998031671/10000000000000,197309521909/200000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9630496952091/10000000000000:ℚ) (9864998031671,9865239632043)) (right:=powerIntervalFromScaled (2407784384443/2500000000000:ℚ) (9865234916110,9865476095450)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨2706231501861/2000000000000,3393680783249/2500000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨371428817741/250000000000,464617926183/312500000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14857152709640,14867773637856)) (right:=powerIntervalFromScaled (3:ℚ) (14857152709640,14867773637856)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15177472922059/10000000000000,15188322837489/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨2529578820343/5000000000000,5062774279163/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨214192613111/625000000000,3431982501661/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨1606319216751/2500000000000,1293768498139/2000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨2690478091/200000000000,135001968329/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-10259419687/500000000000,-102583016859/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-569397792629/10000000000000,-284154956699/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-6049578101/312500000000,-193209898129/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5394274305693/5000000000000,2697224347701/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨919159191901, 625000000000, 1⟩ ⟨29414120026903, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2745620972509/2500000000000,-2196351701903/2000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-185874277/2000000000000,-182342343/2000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-185874277/1000000000000,-182342343/1000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨1891204708083/400000000000,23722131190123/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨9455651791861/2000000000000,2965152434801/625000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨65480388658637/5000000000000,26330553621033/2000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨4783215427573/2500000000000,19300736479397/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19200246572293/10000000000000,4808726258779/2500000000000⟩ v92:= contains_log_of_witnesses h38 ⟨13642253314603, 8000000000000, 2⟩ ⟨1069501351427, 625000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-12755415603/1250000000000,3140309597/312500000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨727799329/2000000000000,4364377167/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨3897231/31250000000,1497846607/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨400652611/5000000000000,484466689/5000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6568017498339/10000000000000,410807386889/625000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8887287929389/10000000000000,8922554460813/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10879715184691/10000000000000,554148689857/500000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9669116143609/10000000000000,395553749171/400000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9669917448831/10000000000000,9889812662653/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨825683656353/2000000000000,4184592316943/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨11554192997103/5000000000000,374303939929/156250000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256251994851/10000000000000,-256216549701/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-44443705357/625000000000,-709719842671/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨177/100,71/40⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9520787636417/10000000000000,9522104747797/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9520787636417,9522104747797)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9520787636417,9522104747797)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-44443705357/625000000000,-709719842671/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9630496952091/5000000000000,2407784384443/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-184595688377/5000000000000,-73690136797/2000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-37650263937/1000000000000,-375837497809/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9630496952091, 5000000000000, -1⟩ ⟨2407784384443, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨1329224211/2000000000000,1610391077/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨26918620129/1000000000000,269199246217/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨22363051/1250000000000,216758033/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨22363051/1250000000000,216758033/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨1809668089/10000000000000,911276573/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨1809668089/5000000000000,911276573/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨490807108677/10000000000000,299444459343/5000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3393680783249/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(197309521909/200000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (11554192997103/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(299444459343/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3393680783249/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (197309521909/200000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(11554192997103/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (299444459343/5000000000000 : ℝ)≤(11554192997103/5000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_7 (p : ℝ) (ha : (111/40 : ℝ)≤p) (hb : p≤(139/50 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(111/40:ℚ), (139/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨50/139,40/111⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨4/1221,6/1529⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨9412068366559/10000000000000,1882618828167/2000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9412068366559,9413094140835)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9412068366559,9413094140835)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨5827517/250000000000,237615793/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (233100680,237615793)) (right:=powerIntervalFromScaled (539/25000:ℚ) (233100680,237615793)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨68447602054607/10000000000000,34342617457511/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (68447602054607,68685234915022)) (right:=powerIntervalFromScaled (2:ℚ) (68447602054607,68685234915022)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨2314928227509/2500000000000,1852198780837/2000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9259712910036,9260993904185)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9259712910036,9260993904185)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨29412068366559/10000000000000,5882618828167/2000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨5827517/125000000000,237615793/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨68448068255967/10000000000000,4292856884163/625000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨4814928227509/2500000000000,3852198780837/2000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨4814928227509/5000000000000,9630496952093/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨7370626103079/5000000000000,1843968565077/1250000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (29412068366559/10000000000000:ℚ) (14741252206158,14751563126286)) (right:=powerIntervalFromScaled (5882618828167/2000000000000:ℚ) (14741437137691,14751748520616)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9987565561433/5000000000000,20025043809843/10000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (68448068255967/10000000000000:ℚ) (19975131122866,20000049088682)) (right:=powerIntervalFromScaled (4292856884163/625000000000:ℚ) (20000049776704,20025043809843)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨2466250797821/2500000000000,616592523077/625000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4814928227509/5000000000000:ℚ) (9865003191284,9865244347964)) (right:=powerIntervalFromScaled (9630496952093/10000000000000:ℚ) (9865239632041,9865480369232)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨423151768563/312500000000,13584357373303/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14846577532479/10000000000000,14857152709643/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14846577532479,14857152709643)) (right:=powerIntervalFromScaled (3:ℚ) (14846577532479,14857152709643)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15166669744079/10000000000000,15177472922063/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5055556581359/10000000000000,316197352543/625000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3427089727223/10000000000000,3431972786257/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6415642626697/10000000000000,201848231437/312500000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨8407476923/625000000000,33749202179/2500000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-5129150843/250000000000,-102571838067/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-285180786871/5000000000000,-569273701271/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-193920932943/10000000000000,-48386077519/2500000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨1348524982227/1250000000000,2697137152847/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨29412068366559, 20000000000000, 1⟩ ⟨5882618828167, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10982469544331/10000000000000,-2745436041973/2500000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-56981983/625000000000,-894387619/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-56981983/312500000000,-894387619/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨11861065595059/2500000000000,47608976927449/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨2372121947839/500000000000,47607188152211/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨16456596013133/1250000000000,132347983063147/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨1916741747651/1000000000000,9667766120749/5000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19234902370999/10000000000000,9634780404551/5000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨68448068255967, 40000000000000, 2⟩ ⟨4292856884163, 2500000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-6383958287/625000000000,100629870499/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨73066847/200000000000,437871879/1000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1252033203/10000000000000,1502764373/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨401629879/5000000000000,48532853/500000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6568027213743/10000000000000,6572910272777/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨555854466293/625000000000,4464438106403/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨108796008353/100000000000,1108309941483/1000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4837979772629/5000000000000,2473990568231/2500000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨1209595350627/1250000000000,154639577031/156250000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4116047031349/10000000000000,4172053353907/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨463884901949/200000000000,24044751808243/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256216549703/10000000000000,-51236221891/2000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-28491280327/400000000000,-710902578737/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨71/40,89/50⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨1189933838403/1250000000000,476039381821/500000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9519470707224,9520787636420)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9519470707224,9520787636420)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-28491280327/400000000000,-710902578737/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨4814928227509/2500000000000,9630496952093/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-369830023689/10000000000000,-369089249637/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-377167733161/10000000000000,-376502639367/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨4814928227509, 2500000000000, -1⟩ ⟨9630496952093, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨3336307839/5000000000000,2019620881/2500000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨841207319/31250000000,67299840709/2500000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨1796177/100000000000,108736131/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨1796177/100000000000,108736131/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨904776553/5000000000000,1822413837/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨904776553/2500000000000,1822413837/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨492801624837/10000000000000,600900468959/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13584357373303/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(616592523077/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (463884901949/200000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(600900468959/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13584357373303/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (616592523077/625000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(463884901949/200000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (600900468959/10000000000000 : ℝ)≤(463884901949/200000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper0_8 (p : ℝ) (ha : (139/50 : ℝ)≤p) (hb : p≤(279/100 : ℝ)) :
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (24461/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (229/100 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (24461/25000 : ℝ) := by
  have hpI : (⟨(139/50:ℚ), (279/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (24461/25000 : ℝ)
  have h6:RatInterval.Contains ⟨24461/25000,24461/25000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (24461/25000:ℚ)
  let v8:ℝ:= (539/25000 : ℝ)
  have h8:RatInterval.Contains ⟨539/25000,539/25000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (539/25000:ℚ)
  let v10:ℝ:= (25539/25000 : ℝ)
  have h10:RatInterval.Contains ⟨25539/25000,25539/25000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (25539/25000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨100/279,50/139⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (972713/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (972713/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (4/11 : ℝ)
  have h18:RatInterval.Contains ⟨4/11,4/11⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (4/11:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨6/1529,16/3069⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨972713/1000000,972713/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨1882003430669/2000000000000,4706034183281/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (24461/25000:ℚ) (9410017153345,9412068366562)) (right:=powerIntervalFromScaled (24461/25000:ℚ) (9410017153345,9412068366562)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨44865243/2000000000000,233100683/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (539/25000:ℚ) (224326215,233100683)) (right:=powerIntervalFromScaled (539/25000:ℚ) (224326215,233100683)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨68685234915019/10000000000000,69162978504631/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (68685234915019,69162978504631)) (right:=powerIntervalFromScaled (2:ℚ) (68685234915019,69162978504631)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨4628575726643/5000000000000,9259712910039/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9257151453286,9259712910039)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9257151453286,9259712910039)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨5882003430669/2000000000000,14706034183281/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨44865243/1000000000000,233100683/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨68685683567449/10000000000000,69163444705997/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨9628575726643/5000000000000,19259712910039/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9628575726643/10000000000000,481492822751/500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨7360197340771/5000000000000,7370626103081/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (5882003430669/2000000000000:ℚ) (14720394681542,14740882391167)) (right:=powerIntervalFromScaled (14706034183281/5000000000000:ℚ) (14720762658872,14741252206162)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨498760510237/250000000000,2004997753717/1000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (68685683567449/10000000000000:ℚ) (19950420409480,20000046992759)) (right:=powerIntervalFromScaled (69163444705997/10000000000000:ℚ) (20000048319752,20049977537170)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨1972954474643/2000000000000,2466431021441/2500000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9628575726643/10000000000000:ℚ) (9864772373215,9865253779773)) (right:=powerIntervalFromScaled (481492822751/500000000000:ℚ) (9865244347961,9865724085764)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨1691716901867/1250000000000,13620543450721/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14825563264499/10000000000000,7423288766241/5000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14825563264499,14846577532482)) (right:=powerIntervalFromScaled (3:ℚ) (14825563264499,14846577532482)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15145202408481/10000000000000,15166669744083/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5048400802827/10000000000000,5055556581361/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨428084460891/1250000000000,686877857657/2000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6379456549279/10000000000000,808283098133/1250000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨33568978559/2500000000000,27045525357/2000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-43591624741/2000000000000,-27244765463/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨24461, 12500, -1⟩ ⟨24461, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-25642959517/1250000000000,-51274742069/2500000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-28617542821/500000000000,-570175131807/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-38922170867/2000000000000,-193857543339/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2696875607051/2500000000000,5394099928909/5000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨5882003430669, 4000000000000, 1⟩ ⟨14706034183281, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10982810712153/10000000000000,-10981359971543/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-19184577664707/5000000000000,-38369155329413/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4312, 3125, -6⟩ ⟨4312, 3125, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-55899227/625000000000,-430360369/5000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-55899227/312500000000,-430360369/2500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨47608976927439/10000000000000,47940123549617/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨1904287526087/400000000000,47938402108141/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨66173991531523/5000000000000,66874070940857/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9567769768093/5000000000000,19472491927721/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9634778469711/5000000000000,19338873743597/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨68685683567449, 40000000000000, 2⟩ ⟨69163444705997, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-203334207411/10000000000000,202934988299/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨51752727/156250000000,4762915139/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1134312357/10000000000000,817885237/5000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨723629639/10000000000000,528866251/5000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1313122142343/2000000000000,821915539109/1250000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8885723689669/10000000000000,4477974525303/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨2694506441033/2500000000000,2796436425113/2500000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9577055886021/10000000000000,10017896858629/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨478888975783/500000000000,10018954591131/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨4069746586413/10000000000000,261328626691/625000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨22906454119033/10000000000000,1230906443239/500000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-138331021677/5000000000000,-276662043353/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨972713, 500000, -1⟩ ⟨972713, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-256181109457/10000000000000,-256110243669/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-357372647693/5000000000000,-711986477399/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨89/50,179/100⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨2379209348823/2500000000000,9519470707227/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (972713/1000000:ℚ) (9516837395292,9519470707227)) (right:=powerIntervalFromScaled (972713/1000000:ℚ) (9516837395292,9519470707227)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-357372647693/5000000000000,-711986477399/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9628575726643/5000000000000,481492822751/250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-742316741/20000000000,-36967657863/1000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-2365611109/62500000000,-188583866579/5000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9628575726643, 5000000000000, -1⟩ ⟨481492822751, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨3004681329/5000000000000,882119881/1000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨27287/1000000,27287/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨269180043747/10000000000000,269206013129/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3235201/200000000000,237471977/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3235201/200000000000,237471977/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨901501057/5000000000000,365730221/2000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨901501057/2500000000000,365730221/1000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨442293364649/10000000000000,658546030413/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (972713/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13620543450721/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(2466431021441/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (22906454119033/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(658546030413/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(972713/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13620543450721/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2466431021441/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using ((by norm_num : (229/100 : ℝ)≤(22906454119033/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(24461/25000 : ℝ)|=(539/25000 : ℝ) by norm_num, show |(2:ℝ)-(24461/25000 : ℝ)|=(25539/25000 : ℝ) by norm_num, show (1:ℝ)/(11/4 : ℝ)=(4/11 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (658546030413/10000000000000 : ℝ)≤(22906454119033/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandPeakUpper0 (p : ℝ) (ha : (11/4 : ℝ)≤p) (hb : p≤(279/100 : ℝ)) :
    1<affineFrameK (11/4 : ℝ) (4049/4000 : ℝ) (229/100 : ℝ) p ∧ affineFrameK (11/4 : ℝ) (4049/4000 : ℝ) (229/100 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (335329/500000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (11/4 : ℝ) (279/100 : ℝ),
      0<affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (24461/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (229/100 : ℝ)≤scaledCyclicExponentRate x (24461/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (11/4 : ℝ) (972713/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (24461/25000 : ℝ) := by
    intro x hx
    by_cases cut0 : x≤(1101/400 : ℝ)
    · exact rateCellPeakUpper0_0 x hx.1 cut0
    by_cases cut1 : x≤(551/200 : ℝ)
    · exact rateCellPeakUpper0_1 x (le_of_not_ge cut0) cut1
    by_cases cut2 : x≤(1103/400 : ℝ)
    · exact rateCellPeakUpper0_2 x (le_of_not_ge cut1) cut2
    by_cases cut3 : x≤(69/25 : ℝ)
    · exact rateCellPeakUpper0_3 x (le_of_not_ge cut2) cut3
    by_cases cut4 : x≤(553/200 : ℝ)
    · exact rateCellPeakUpper0_4 x (le_of_not_ge cut3) cut4
    by_cases cut5 : x≤(277/100 : ℝ)
    · exact rateCellPeakUpper0_5 x (le_of_not_ge cut4) cut5
    by_cases cut6 : x≤(111/40 : ℝ)
    · exact rateCellPeakUpper0_6 x (le_of_not_ge cut5) cut6
    by_cases cut7 : x≤(139/50 : ℝ)
    · exact rateCellPeakUpper0_7 x (le_of_not_ge cut6) cut7
    exact rateCellPeakUpper0_8 x (le_of_not_ge cut7) hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsPeakUpper0_.1 anchorFactsPeakUpper0_.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(11/4 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(335329/500000 : ℝ))).trans anchorFactsPeakUpper0_.2.2


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFactsPeakUpper1_ :
    (102461/100000 : ℝ)<cyclicRatio (279/100 : ℝ) (47901/50000 : ℝ) ∧
    scalarEnvelope (279/100 : ℝ) (9477/10000 : ℝ)<cyclicRatio (279/100 : ℝ) (47901/50000 : ℝ) ∧
    (67451/100000 : ℝ)*(3:ℝ)^(1/(279/100 : ℝ))≤1 := by
  let v0:ℝ:= (279/100 : ℝ)
  have h0:RatInterval.Contains ⟨279/100,279/100⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (279/100:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (47901/50000 : ℝ)
  have h8:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v10:ℝ:= (2099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v12:ℝ:= (52099/50000 : ℝ)
  have h12:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨100/279,100/279⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (9477/10000 : ℝ)
  have h16:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨8872276463483/10000000000000,4436138231743/5000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8872276463483,8872276463486)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8872276463483,8872276463486)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨1439754323/10000000000000,719877163/5000000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1439754323,1439754326)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1439754323,1439754326)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨17290744626157/2500000000000,69162978504631/10000000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69162978504628,69162978504631)) (right:=powerIntervalFromScaled (2:ℚ) (69162978504628,69162978504631)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨8608188270921/10000000000000,2152047067731/2500000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8608188270921,8608188270924)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8608188270921,8608188270924)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨28872276463483/10000000000000,14436138231743/5000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨1439754323/5000000000000,719877163/2500000000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨34582929006637/5000000000000,69165858013283/10000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨18608188270921/10000000000000,4652047067731/2500000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨465204706773/500000000000,4652047067731/5000000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨14623352984583/10000000000000,14623352984587/10000000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28872276463483/10000000000000:ℚ) (14623352984583,14623352984586)) (right:=powerIntervalFromScaled (14436138231743/5000000000000:ℚ) (14623352984584,14623352984587)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨10000149222631/5000000000000,10000149222633/5000000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (34582929006637/5000000000000:ℚ) (20000298445262,20000298445265)) (right:=powerIntervalFromScaled (69165858013283/10000000000000:ℚ) (20000298445263,20000298445266)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨9744780863637/10000000000000,9744780863641/10000000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (465204706773/500000000000:ℚ) (9744780863637,9744780863640)) (right:=powerIntervalFromScaled (4652047067731/5000000000000:ℚ) (9744780863638,9744780863641)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨1709619748831/1250000000000,2735391598131/2000000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨14825563264499/10000000000000,7412781632251/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14825563264499,14825563264502)) (right:=powerIntervalFromScaled (3:ℚ) (14825563264499,14825563264502)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨7723970205171/5000000000000,7723970205173/5000000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨2574656735057/5000000000000,1287328367529/2500000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨1760647327443/5000000000000,3521294654889/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨1264608401869/2000000000000,790380251169/1250000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨255219136359/10000000000000,255219136363/10000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨6478705345111/10000000000000,3239352672557/5000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨5123092125221/5000000000000,10246184250459/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨523/10000,523/10000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨255219136359/5000000000000,255219136363/5000000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨10246096892517/10000000000000,10246096892679/10000000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5123092125221/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(10246096892679/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7412781632251/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(47901/50000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num] using ((by norm_num : (102461/100000 : ℝ)<(5123092125221/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (10246096892679/10000000000000 : ℝ)<(5123092125221/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(67451/100000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellPeakUpper1_0 (p : ℝ) (ha : (279/100 : ℝ)≤p) (hb : p≤(447/160 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(279/100:ℚ), (447/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨160/447,100/279⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,20/41571⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨110885621197/125000000000,4436138231743/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8870849695760,8872276463486)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8870849695760,8872276463486)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1422737571/10000000000000,719877163/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1422737571,1439754326)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1422737571,1439754326)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨17290744626157/2500000000000,34671493907933/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69162978504628,69342987815866)) (right:=powerIntervalFromScaled (2:ℚ) (69162978504628,69342987815866)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8606454413757/10000000000000,2152047067731/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8606454413757,8608188270924)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8606454413757,8608188270924)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨360885621197/125000000000,14436138231743/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1422737571/5000000000000,719877163/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨6916582397977/1000000000000,34672933662259/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18606454413757/10000000000000,4652047067731/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨4651613603439/5000000000000,4652047067731/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14615636781133/10000000000000,14623352984587/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (360885621197/125000000000:ℚ) (14615636781133,14623093971389)) (right:=powerIntervalFromScaled (14436138231743/5000000000000:ℚ) (14615895314750,14623352984587)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19981694923897/10000000000000,5004734904779/2500000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (6916582397977/1000000000000:ℚ) (19981694923897,20000294917926)) (right:=powerIntervalFromScaled (34672933662259/5000000000000:ℚ) (20000297270971,20018939619116)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9744455409287/10000000000000,487255951813/500000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4651613603439/5000000000000:ℚ) (9744455409287,9744794007474)) (right:=powerIntervalFromScaled (4652047067731/5000000000000:ℚ) (9744780863638,9745119036260)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨3416059050369/2500000000000,13696932893789/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨592709172857/400000000000,7412781632251/5000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14817729321425,14825563264502)) (right:=powerIntervalFromScaled (3:ℚ) (14817729321425,14825563264502)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7719888799169/5000000000000,7723970205173/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5146592532779/10000000000000,1287328367529/2500000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨351943397537/1000000000000,880788423253/2500000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6303067106211/10000000000000,1583940949631/2500000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨12744048187/500000000000,255544590713/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-76100397657/2000000000000,-47555099879/1250000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-265756857443/2500000000000,-1061429829299/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-368200950431/10000000000000,-91907355369/2500000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨1060247332037/1000000000000,2120593499577/2000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨360885621197, 250000000000, 1⟩ ⟨14436138231743, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2742792112079/2500000000000,-5485051370923/5000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-912966061/2000000000000,-1127719407/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-912966061/1000000000000,-1127719407/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨47940123549607/10000000000000,24032448248087/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨47930993888997/10000000000000,24027937370459/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨133727472950301/10000000000000,839100625359/62500000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9642065065283/5000000000000,3882151395947/2000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19339217745093/10000000000000,19365214604197/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨6916582397977, 4000000000000, 2⟩ ⟨34672933662259, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-81084473631/10000000000000,35769617321/5000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨2990887673/2000000000000,4005036209/2500000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨2631557923/5000000000000,1128828649/2000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨829344309/2500000000000,715199169/2000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1619211576747/2500000000000,648056602463/1000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4425057888967/5000000000000,8876387795313/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨2177803653643/2000000000000,5521353841479/5000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4818453619087/5000000000000,4900967785211/5000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨964022461541/1000000000000,9805511566267/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3972865494539/10000000000000,4014190291069/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨6003841320663/2500000000000,12340603501107/5000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-92481696243/2000000000000,-462315343117/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-258370738879/2000000000000,-20154059489/156250000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨179/100,287/160⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨454070613789/500000000000,4541620909003/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9081412275780,9083241818006)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9081412275780,9083241818006)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-258370738879/2000000000000,-20154059489/156250000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨4651613603439/2500000000000,4652047067731/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-694304065497/10000000000000,-693167861651/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-180559353843/2500000000000,-360652800439/5000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨4651613603439, 2500000000000, -1⟩ ⟨4652047067731, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨27001535381/10000000000000,29069553721/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨101927003581/2000000000000,509669725597/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨344023199/2500000000000,1481587147/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨344023199/2500000000000,1481587147/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨6496430567/10000000000000,1306060757/2000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨6496430567/5000000000000,1306060757/1000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨1053620812527/10000000000000,1140308613877/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13696932893789/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(487255951813/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (6003841320663/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1140308613877/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13696932893789/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (487255951813/500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(6003841320663/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1140308613877/10000000000000 : ℝ)≤(6003841320663/2500000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_1 (p : ℝ) (ha : (447/160 : ℝ)≤p) (hb : p≤(1119/400 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(447/160:ℚ), (1119/400:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨400/1119,160/447⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨20/41571,100/104067⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨4434711578739/5000000000000,8870849695763/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8869423157478,8870849695763)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8869423157478,8870849695763)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1405921943/10000000000000,711368787/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1405921943,1422737574)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1405921943,1422737574)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨69342987815863/10000000000000,34761732817141/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69342987815863,69523465634282)) (right:=powerIntervalFromScaled (2:ℚ) (69342987815863,69523465634282)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨344188836233/400000000000,26895170043/31250000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8604720905825,8606454413760)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8604720905825,8606454413760)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨14434711578739/5000000000000,28870849695763/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1405921943/5000000000000,711368787/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨69345799659749/10000000000000,6952631110943/1000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨744188836233/400000000000,58145170043/31250000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨581397528307/625000000000,58145170043/62500000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14607945348501/10000000000000,913477298821/625000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14434711578739/5000000000000:ℚ) (14607945348501,14615378280893)) (right:=powerIntervalFromScaled (28870849695763/10000000000000:ℚ) (14608203370937,14615636781136)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨249771440293/125000000000,20018909904787/10000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (69345799659749/10000000000000:ℚ) (19981715223440,20000290285577)) (right:=powerIntervalFromScaled (6952631110943/1000000000000:ℚ) (20000292602190,20018909904787)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9744469024711/10000000000000,1218141463701/1250000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (581397528307/625000000000:ℚ) (9744469024711,9744807151226)) (right:=powerIntervalFromScaled (58145170043/62500000000:ℚ) (9744794007472,9745131709608)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6835732004927/5000000000000,6852062157681/5000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨7404960251883/5000000000000,3704432330357/2500000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14809920503766,14817729321428)) (right:=powerIntervalFromScaled (3:ℚ) (14809920503766,14817729321428)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7715820483257/5000000000000,7719888799171/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5143880322171/10000000000000,5146592532781/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨879859085033/2500000000000,1761573037823/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨3147937842319/5000000000000,3164267995073/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨31858536299/1250000000000,255530975289/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-190220399517/5000000000000,-19018980981/500000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-532141567649/5000000000000,-1062685562313/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-5760220389/156250000000,-368082537753/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10601979197911/10000000000000,2650618330093/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨14434711578739, 10000000000000, 1⟩ ⟨28870849695763, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2742781856317/2500000000000,-685628858479/625000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-2255438819/5000000000000,-4457562637/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-2255438819/2500000000000,-4457562637/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨12016224124041/2500000000000,48189994187163/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨6006984342611/1250000000000,48181079061889/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨26851220011471/2000000000000,26957313735127/2000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9655057050707/5000000000000,2429609459711/1250000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9682602423307/5000000000000,9695600825243/5000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨69345799659749, 40000000000000, 2⟩ ⟨6952631110943, 4000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-5067971817/625000000000,35835415537/5000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨14995461413/10000000000000,8030575509/5000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨5277557183/10000000000000,2829289059/5000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨1661342197/5000000000000,447631441/1250000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3238426962177/5000000000000,1620140914967/2500000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨2213701883097/2500000000000,1776209000569/2000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨340280443331/312500000000,5521399128171/5000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9641977064741/10000000000000,1225894853399/1250000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨1929059949827/2000000000000,30658562121/31250000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3963805063641/10000000000000,2002518388929/5000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨4816584857577/2000000000000,24750813224171/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-462315343119/10000000000000,-231111111891/5000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-161665896547/1250000000000,-129133333769/1000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨287/160,719/400⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9079583102063/10000000000000,9081412275783/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9079583102063,9081412275783)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9079583102063,9081412275783)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-161665896547/1250000000000,-129133333769/1000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨581397528307/312500000000,58145170043/31250000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-173790187303/2500000000000,-347012200437/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-723169128987/10000000000000,-722237415369/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨581397528307, 312500000000, -1⟩ ⟨58145170043, 31250000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨27076666157/10000000000000,29144728113/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨63704466249/1250000000000,509670388413/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨344980913/2500000000000,148542049/1000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨344980913/2500000000000,148542049/1000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨202993267/312500000000,3264803967/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨202993267/156250000000,3264803967/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨1056666545639/10000000000000,28584316489/250000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(6852062157681/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1218141463701/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (4816584857577/2000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(28584316489/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (6852062157681/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1218141463701/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(4816584857577/2000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (28584316489/250000000000 : ℝ)≤(4816584857577/2000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_2 (p : ℝ) (ha : (1119/400 : ℝ)≤p) (hb : p≤(2241/800 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(1119/400:ℚ), (2241/800:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨800/2241,400/1119⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨100/104067,100/69471⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8867996848601/10000000000000,8869423157481/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8867996848601,8869423157481)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8867996848601,8869423157481)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1389305063/10000000000000,702960973/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1389305063,1405921946)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1389305063,1405921946)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨69523465634279/10000000000000,8713051647407/1250000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69523465634279,69704413179256)) (right:=powerIntervalFromScaled (2:ℚ) (69523465634279,69704413179256)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨1720597549411/2000000000000,2151180226457/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8602987747055,8604720905828)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8602987747055,8604720905828)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28867996848601/10000000000000,28869423157481/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1389305063/5000000000000,702960973/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨13905248848881/2000000000000,17426806255787/2500000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨3720597549411/2000000000000,4651180226457/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9301493873527/10000000000000,4651180226457/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨7300139284387/5000000000000,2921589069701/2000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28867996848601/10000000000000:ℚ) (14600278568774,14607687359371)) (right:=powerIntervalFromScaled (28869423157481/10000000000000:ℚ) (14600536081864,14607945348505)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨4995433882343/2500000000000,10009440165823/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (13905248848881/2000000000000:ℚ) (19981735529372,20000285726504)) (right:=powerIntervalFromScaled (17426806255787/2500000000000:ℚ) (20000288007251,20018880331646)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨974448263879/1000000000000,9745144384133/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9301493873527/10000000000000:ℚ) (9744482638790,9744820294897)) (right:=powerIntervalFromScaled (4651180226457/5000000000000:ℚ) (9744807151224,9745144384133)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨3419669065817/2500000000000,2742260051731/2000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨185026708649/125000000000,14809920503769/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14802136691920,14809920503769)) (right:=powerIntervalFromScaled (3:ℚ) (14802136691920,14809920503769)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7711765195123/5000000000000,7715820483259/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨1285294199187/2500000000000,5143880322173/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3519438684971/10000000000000,70462769569/200000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨1257739948269/2000000000000,1580330934183/2500000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨254855615867/10000000000000,25551736121/1000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-190189809811/5000000000000,-380318450047/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1065538409467/10000000000000,-531970432003/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-369107151791/10000000000000,-73707109297/2000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10601485130501/10000000000000,10601979197913/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28867996848601, 20000000000000, 1⟩ ⟨28869423157481, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-1371385793713/1250000000000,-5485010338493/5000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-557195331/1250000000000,-4404877789/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-557195331/625000000000,-4404877789/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨48189994187153/10000000000000,48315417467791/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨48181079061857/10000000000000,48306607712213/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨16848321084443/1250000000000,135318884853837/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19336097317141/10000000000000,9731496812783/5000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9695596016627/5000000000000,1941718878269/1000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨13905248848881, 8000000000000, 2⟩ ⟨17426806255787, 10000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-81091465549/10000000000000,8975199039/1250000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨15036536977/10000000000000,503194053/312500000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨165375531/312500000000,5673031457/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨831997647/2500000000000,3586106841/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨129537230431/200000000000,6480561315029/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8859489195529/10000000000000,8885692203499/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10888929211437/10000000000000,86272562047/78125000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨241175876749/250000000000,9812370329049/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨2412590765137/2500000000000,981595643589/1000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3954774443679/10000000000000,1997956689229/5000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨24150581222739/10000000000000,24820521563699/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-57777777973/1250000000000,-462129123203/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-2071680007/16000000000,-16160077777/125000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨719/400,1441/800⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨1134719287097/1250000000000,4539791551033/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9077754296776,9079583102066)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9077754296776,9079583102066)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-2071680007/16000000000,-16160077777/125000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9301493873527/5000000000000,4651180226457/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-27840689291/400000000000,-694880739519/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-724100741727/10000000000000,-723169128983/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9301493873527, 5000000000000, -1⟩ ⟨4651180226457, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨6787974177/2500000000000,913125069/312500000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨63704555251/1250000000000,509671051291/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨1383759603/10000000000000,59570357/400000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨1383759603/10000000000000,59570357/400000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨6495138493/10000000000000,1632228047/2500000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨6495138493/5000000000000,1632228047/1250000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨264929203203/2500000000000,286610309889/2500000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(2742260051731/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9745144384133/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (24150581222739/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(286610309889/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (2742260051731/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9745144384133/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(24150581222739/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (286610309889/2500000000000 : ℝ)≤(24150581222739/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_3 (p : ℝ) (ha : (2241/800 : ℝ)≤p) (hb : p≤(561/200 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(2241/800:ℚ), (561/200:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨200/561,800/2241⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨100/69471,100/52173⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨886657076909/1000000000000,2216999212151/2500000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8866570769090,8867996848604)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8866570769090,8867996848604)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1372884581/10000000000000,694652533/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1372884581,1389305066)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1372884581,1389305066)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨69704413179253/10000000000000,69885831673337/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69704413179253,69885831673337)) (right:=powerIntervalFromScaled (2:ℚ) (69704413179253,69885831673337)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8601254937377/10000000000000,4301493873529/5000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8601254937377,8602987747058)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8601254937377,8602987747058)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨2886657076909/1000000000000,7216999212151/2500000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1372884581/5000000000000,694652533/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨13941431789683/2000000000000,69888610283469/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18601254937377/10000000000000,9301493873529/5000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨581289216793/625000000000,9301493873529/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨1824079540597/1250000000000,14600278568777/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2886657076909/1000000000000:ℚ) (14592636324776,14600021088918)) (right:=powerIntervalFromScaled (7216999212151/2500000000000:ℚ) (14592893330347,14600278568777)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨3996351168159/2000000000000,10009425449121/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (13941431789683/2000000000000:ℚ) (19981755840795,20000281239538)) (right:=powerIntervalFromScaled (69888610283469/10000000000000:ℚ) (20000283484977,20018850898242)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9744496251527/10000000000000,1218144632479/1250000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (581289216793/625000000000:ℚ) (9744496251527,9744833438486)) (right:=powerIntervalFromScaled (9301493873529/10000000000000:ℚ) (9744820294895,9745157059832)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨2737174602069/2000000000000,13718460772063/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨3698594441759/2500000000000,14802136691923/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14794377767036,14802136691923)) (right:=powerIntervalFromScaled (3:ℚ) (14794377767036,14802136691923)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨481732679553/312500000000,61694121561/40000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨160577559851/312500000000,20564707187/40000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨879860252499/2500000000000,1761565450659/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6281539227937/10000000000000,1262825397931/2000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨31855367521/1250000000000,255503748473/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-380318450049/10000000000000,-380257290311/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-266698313097/2500000000000,-1065195734483/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-2956480729/80000000000,-368988447681/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10600991118137/10000000000000,10601485130503/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨2886657076909, 2000000000000, 1⟩ ⟨7216999212151, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2742761305407/2500000000000,-5484989782909/5000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-22024389/50000000000,-2176407817/5000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-22024389/25000000000,-2176407817/2500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨48315417467781/10000000000000,9688233437093/2000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨48306607712181/10000000000000,48432461554197/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨135318884853747/10000000000000,135853054659523/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19362079787377/10000000000000,19489110832943/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19417179303791/10000000000000,4860793999893/2500000000000⟩ v92:= contains_log_of_witnesses h38 ⟨13941431789683, 8000000000000, 2⟩ ⟨69888610283469, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-16219242439/2000000000000,1123930143/156250000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨15077665053/10000000000000,504478777/312500000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨663311909/1250000000000,5687503259/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨3333295821/10000000000000,448895223/1250000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3238434549341/5000000000000,1620139747501/2500000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4432080399459/5000000000000,4445164714271/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10888883353623/10000000000000,552148837539/500000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9652081296717/10000000000000,9817570118617/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨4827707296269/5000000000000,9821161280401/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3945773507211/10000000000000,3986819964149/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨24218336115909/10000000000000,3111291506739/1250000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-92425824641/2000000000000,-14438626293/312500000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-1296272190591/10000000000000,-161784807613/1250000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨1441/800,361/200⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9075925859847/10000000000000,9077754296779/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9075925859847,9077754296779)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9075925859847,9077754296779)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-1296272190591/10000000000000,-161784807613/1250000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨581289216793/312500000000,9301493873529/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-348436757347/5000000000000,-695736877593/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-145006450719/2000000000000,-181025185431/2500000000000⟩ v136:= contains_log_of_witnesses h42 ⟨581289216793, 312500000000, -1⟩ ⟨9301493873529, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨2722722703/1000000000000,14647688001/5000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨254818576977/5000000000000,50967171423/1000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨1387600649/10000000000000,1493102451/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨1387600649/10000000000000,1493102451/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨1298898483/2000000000000,6528216549/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨1298898483/1000000000000,6528216549/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨531385807511/5000000000000,1149514354311/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13718460772063/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1218144632479/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (24218336115909/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1149514354311/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13718460772063/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1218144632479/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(24218336115909/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1149514354311/10000000000000 : ℝ)≤(24218336115909/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_4 (p : ℝ) (ha : (561/200 : ℝ)≤p) (hb : p≤(2247/800 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(561/200:ℚ), (2247/800:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨800/2247,200/561⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨100/52173,500/208971⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8865144918911/10000000000000,8866570769093/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8865144918911,8866570769093)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8865144918911,8866570769093)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1356658177/10000000000000,171610573/1250000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1356658177,1372884584)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1356658177,1372884584)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨34942915836667/5000000000000,4379232646391/625000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (69885831673334,70067722342256)) (right:=powerIntervalFromScaled (2:ℚ) (69885831673334,70067722342256)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8599522476721/10000000000000,430062746869/500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8599522476721,8601254937380)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8599522476721,8601254937380)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28865144918911/10000000000000,28866570769093/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1356658177/5000000000000,171610573/625000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨8736068123711/1250000000000,1094851064241/156250000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18599522476721/10000000000000,930062746869/500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨232494030959/250000000000,930062746869/1000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14585018500071/10000000000000,729631816239/500000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28865144918911/10000000000000:ℚ) (14585018500071,14592379352370)) (right:=powerIntervalFromScaled (28866570769093/10000000000000:ℚ) (14585274999938,14592636324780)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19981776156829/10000000000000,4003764320629/2000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (8736068123711/1250000000000:ℚ) (19981776156829,20000276823530)) (right:=powerIntervalFromScaled (1094851064241/156250000000:ℚ) (20000279034210,20018821603145)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨609031866433/625000000000,9745169736699/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (232494030959/250000000000:ℚ) (9744509862928,9744846581994)) (right:=powerIntervalFromScaled (930062746869/1000000000000:ℚ) (9744833438484,9745169736699)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨2738610859903/2000000000000,1372560590379/1000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨3696660902753/2500000000000,14794377767039/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14786643611012,14794377767039)) (right:=powerIntervalFromScaled (3:ℚ) (14786643611012,14794377767039)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7703693454901/5000000000000,154154457457/100000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨25678978183/50000000000,2569240957617/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨351944331531/1000000000000,1761561672071/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨627439409621/1000000000000,1261389140097/2000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨254830263301/10000000000000,15968133567/625000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-380257290313/10000000000000,-38019614041/1000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1068047664167/10000000000000,-21329003477/200000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-370012922911/10000000000000,-369441241351/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10600497160817/10000000000000,10600991118139/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28865144918911, 20000000000000, 1⟩ ⟨28866570769093, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-219420080821/200000000000,-1371242300271/1250000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-1088203911/2500000000000,-2150684407/5000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-1088203911/1250000000000,-2150684407/2500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨9688233437091/2000000000000,12141811047449/2500000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨48432461554167/10000000000000,6069830181521/1250000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨67926527329719/5000000000000,136389084178777/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19388061521639/10000000000000,19515227309269/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19443166657017/10000000000000,4867290824979/2500000000000⟩ v92:= contains_log_of_witnesses h38 ⟨8736068123711, 5000000000000, 2⟩ ⟨1094851064241, 625000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-81101778277/10000000000000,18015163063/2500000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨15118845631/10000000000000,8092242257/5000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨5320992019/10000000000000,5701993521/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨333860009/1000000000000,3596216353/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3238438327929/5000000000000,648055668469/1000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨1108602796749/1250000000000,8894956709123/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10888836623891/10000000000000,5521532346651/5000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨965711578767/1000000000000,9822758238297/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨120755679847/125000000000,196527089093/200000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨787360425491/2000000000000,3977756406887/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨6071547248993/2500000000000,24960244727877/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-231018020689/5000000000000,-461942978297/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-1297743731221/10000000000000,-1295750054123/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨361/200,1447/800⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9074097791201/10000000000000,181518517197/200000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9074097791201,9075925859850)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9074097791201,9075925859850)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-1297743731221/10000000000000,-1295750054123/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨232494030959/125000000000,930062746869/500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-69772959647/1000000000000,-6965928151/100000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-725963664591/10000000000000,-90629031699/1250000000000⟩ v136:= contains_log_of_witnesses h42 ⟨232494030959, 125000000000, -1⟩ ⟨930062746869, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨13651328561/5000000000000,29370849491/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨509637865831/10000000000000,50967237723/1000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨139144679/1000000000000,1496951069/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨139144679/1000000000000,1496951069/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨6493846309/10000000000000,1305504203/2000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨6493846309/5000000000000,1305504203/1000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨133228869237/1250000000000,1152592006163/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(1372560590379/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9745169736699/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (6071547248993/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1152592006163/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (1372560590379/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9745169736699/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(6071547248993/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1152592006163/10000000000000 : ℝ)≤(6071547248993/2500000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_5 (p : ℝ) (ha : (2247/800 : ℝ)≤p) (hb : p≤(45/16 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(2247/800:ℚ), (45/16:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨16/45,800/2247⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨500/208971,4/1395⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨354548771921/400000000000,4432572459457/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8863719298025,8865144918914)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8863719298025,8865144918914)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨268124711/2000000000000,67832909/500000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1340623555,1356658180)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1340623555,1356658180)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨70067722342253/10000000000000,70250086414933/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (70067722342253,70250086414933)) (right:=powerIntervalFromScaled (2:ℚ) (70067722342253,70250086414933)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨1074723795627/1250000000000,2149880619181/2500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8597790365016,8599522476724)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8597790365016,8599522476724)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨1154548771921/400000000000,14432572459457/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨268124711/1000000000000,67832909/250000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨70070403589363/10000000000000,70252799731293/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨2324723795627/1250000000000,4649880619181/2500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨2324723795627/2500000000000,4649880619181/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14577424978951/10000000000000,583400740003/400000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1154548771921/400000000000:ℚ) (14577424978951,14584762033298)) (right:=powerIntervalFromScaled (14432572459457/5000000000000:ℚ) (14577680974922,14585018500075)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19981796476609/10000000000000,1251174527809/625000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (70070403589363/10000000000000:ℚ) (19981796476609,20000272477347)) (right:=powerIntervalFromScaled (70252799731293/10000000000000:ℚ) (20000274653810,20018792444944)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨4872261736499/5000000000000,1218147801841/1250000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2324723795627/2500000000000:ℚ) (9744523472998,9744859725419)) (right:=powerIntervalFromScaled (4649880619181/5000000000000:ℚ) (9744846581991,9745182414728)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6850110089509/5000000000000,1716591962731/1250000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨3694733526621/2500000000000,2957328722203/2000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14778934106484,14786643611015)) (right:=powerIntervalFromScaled (3:ℚ) (14778934106484,14786643611015)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7699676880137/5000000000000,7703693454903/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5133117920091/10000000000000,2567897818301/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3519445601021/10000000000000,3523115806817/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨783408037269/1250000000000,3149889910491/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨31852198159/1250000000000,127738263501/5000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-95049035103/2500000000000,-190067500171/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1069301644909/10000000000000,-106770418221/1000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-370465647157/10000000000000,-184946963753/5000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨1325000407317/1250000000000,10600497160819/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨1154548771921, 800000000000, 1⟩ ⟨14432572459457, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-1371370350997/1250000000000,-5484948593021/5000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-172054753/400000000000,-1062632513/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-172054753/200000000000,-1062632513/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨24283622094893/5000000000000,380419135411/78125000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨6069830181517/1250000000000,6085643534063/1250000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨68194542089343/5000000000000,68463489758209/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨4853510632329/2500000000000,19541343063879/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19469154091743/10000000000000,487378767063/250000000000⟩ v92:= contains_log_of_witnesses h38 ⟨70070403589363, 40000000000000, 2⟩ ⟨70252799731293, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-20277038301/2500000000000,9023621517/1250000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨3032015741/2000000000000,101410629/62500000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨533550723/1000000000000,5716502241/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨3343903397/10000000000000,3601270547/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6476884193183/10000000000000,6480554398979/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨443673697603/500000000000,8899574076263/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5444394516419/5000000000000,690196986257/625000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨2415534646309/2500000000000,9827934730253/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9665482488633/10000000000000,12289420001/12500000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3927860178289/10000000000000,1984361289643/5000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨1217706994573/500000000000,12515129809283/5000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-461942978299/10000000000000,-115462483491/2500000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-649607313233/5000000000000,-1297221002021/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨1447/800,29/16⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨9072270090763/10000000000000,2268524447801/2500000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9072270090763,9074097791204)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9072270090763,9074097791204)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-649607313233/5000000000000,-1297221002021/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨2324723795627/1250000000000,4649880619181/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-174646369403/2500000000000,-697448552049/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-726894974717/10000000000000,-181490916147/2500000000000⟩ v136:= contains_log_of_witnesses h42 ⟨2324723795627, 1250000000000, -1⟩ ⟨4649880619181, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨855568343/312500000000,7361605667/2500000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨509638577637/10000000000000,509673040291/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨697649013/5000000000000,1500804777/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨697649013/5000000000000,1500804777/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨405825011/625000000000,1305365117/2000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨405825011/312500000000,1305365117/1000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨1068894830901/10000000000000,1155674194789/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(1716591962731/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1218147801841/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (1217706994573/500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1155674194789/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (1716591962731/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1218147801841/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(1217706994573/500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1155674194789/10000000000000 : ℝ)≤(1217706994573/500000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper1_6 (p : ℝ) (ha : (45/16 : ℝ)≤p) (hb : p≤(141/50 : ℝ)) :
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (47901/50000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<1 ∧
    (12/5 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (47901/50000 : ℝ) := by
  have hpI : (⟨(45/16:ℚ), (141/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (47901/50000 : ℝ)
  have h6:RatInterval.Contains ⟨47901/50000,47901/50000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (47901/50000:ℚ)
  let v8:ℝ:= (2099/50000 : ℝ)
  have h8:RatInterval.Contains ⟨2099/50000,2099/50000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2099/50000:ℚ)
  let v10:ℝ:= (52099/50000 : ℝ)
  have h10:RatInterval.Contains ⟨52099/50000,52099/50000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (52099/50000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨50/141,16/45⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (9477/10000 : ℝ)
  have h14:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (9477/10000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (100/279 : ℝ)
  have h18:RatInterval.Contains ⟨100/279,100/279⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (100/279:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨4/1395,50/13113⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨9477/10000,9477/10000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8860868743987/10000000000000,2215929824507/2500000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (47901/50000:ℚ) (8860868743987,8863719298028)) (right:=powerIntervalFromScaled (47901/50000:ℚ) (8860868743987,8863719298028)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨654560311/5000000000000,670311779/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2099/50000:ℚ) (1309120622,1340623558)) (right:=powerIntervalFromScaled (2099/50000:ℚ) (1309120622,1340623558)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨7025008641493/1000000000000,35308119851627/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (70250086414930,70616239703254)) (right:=powerIntervalFromScaled (2:ℚ) (70250086414930,70616239703254)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨429716359409/500000000000,8597790365019/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (8594327188180,8597790365019)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (8594327188180,8597790365019)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28860868743987/10000000000000,7215929824507/2500000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨654560311/2500000000000,670311779/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨35126352328087/5000000000000,7061892095037/1000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨929716359409/500000000000,18597790365019/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨929716359409/1000000000000,929889518251/1000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨58249241553/40000000000,2915484995791/2000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28860868743987/10000000000000:ℚ) (14562310388250,14576913086072)) (right:=powerIntervalFromScaled (7215929824507/2500000000000:ℚ) (14562820408257,14577424978955)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨1247714266913/625000000000,20037272536167/10000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (35126352328087/5000000000000:ℚ) (19963428270608,20000265030007)) (right:=powerIntervalFromScaled (7061892095037/1000000000000:ℚ) (20000269282307,20037272536167)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨4872107241847/5000000000000,974552958197/1000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (929716359409/1000000000000:ℚ) (9744214483694,9744886012024)) (right:=powerIntervalFromScaled (929889518251/1000000000000:ℚ) (9744859725417,9745529581970)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨273895126189/200000000000,214994993947/156250000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14763588586129/10000000000000,14778934106487/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14763588586129,14778934106487)) (right:=powerIntervalFromScaled (3:ℚ) (14763588586129,14778934106487)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨7691682017487/5000000000000,7699676880139/5000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨2563894005829/5000000000000,5133117920093/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨351762263847/1000000000000,1762466869349/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨97505006053/156250000000,126104873811/200000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨25447041803/1000000000000,127892758153/5000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-17154649761/400000000000,-53608280503/1250000000000⟩ v64:= contains_log_of_witnesses h6 ⟨47901, 25000, -1⟩ ⟨47901, 25000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-47516875043/1250000000000,-190006374851/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1071980700971/10000000000000,-133598232317/1250000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-92857625881/2500000000000,-370286950029/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5299507809539/5000000000000,5300001629269/5000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28860868743987, 20000000000000, 1⟩ ⟨7215929824507, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-5485716881031/5000000000000,-10969302569107/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-31705619645897/10000000000000,-3963202455737/1250000000000⟩ v76:= contains_log_of_witnesses h8 ⟨4198, 3125, -5⟩ ⟨4198, 3125, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-2125265031/5000000000000,-4150648051/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-2125265031/2500000000000,-4150648051/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨24346824666299/5000000000000,2447372372603/500000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨24342574136237/5000000000000,24469573077979/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨136926979516333/10000000000000,69004196079901/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨2423694982761/1250000000000,19644566402851/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨2436892143653/1250000000000,19547130177289/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨35126352328087, 20000000000000, 2⟩ ⟨7061892095037, 4000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-157570315201/10000000000000,149429253627/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨14689124619/10000000000000,672812703/400000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨5167079729/10000000000000,1482262623/2500000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨3224423297/10000000000000,3738410821/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨3237533130651/5000000000000,648237736153/1000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8867445453607/10000000000000,2229885890567/2500000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5405866126953/5000000000000,11120863015689/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9587244602051/10000000000000,4959651105923/5000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨2397617256337/2500000000000,9923040622667/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨389415985373/1000000000000,3975609799723/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨24123265381869/10000000000000,25481852300343/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-26858641253/500000000000,-537172825059/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨9477, 5000, -1⟩ ⟨9477, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-230924966983/5000000000000,-92332780303/2000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-260483362757/2000000000000,-129842972301/1000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨29/16,91/50⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4534307897109/5000000000000,4536135045383/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9477/10000:ℚ) (9068615794218,9072270090766)) (right:=powerIntervalFromScaled (9477/10000:ℚ) (9068615794218,9072270090766)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-260483362757/2000000000000,-129842972301/1000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨929716359409/500000000000,929889518251/500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-700437719851/10000000000000,-43635214773/625000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-364378646183/5000000000000,-726894974713/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨929716359409, 500000000000, -1⟩ ⟨929889518251, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨13228627431/5000000000000,15296927999/5000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨523/10000,523/10000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨509622417497/10000000000000,254845598569/5000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨674160509/5000000000000,1559341909/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨674160509/5000000000000,1559341909/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨1295103873/2000000000000,1635655759/2500000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨1295103873/1000000000000,1635655759/1250000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨1030413192523/10000000000000,1204028450157/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9477/10000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(214994993947/156250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(974552958197/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (24123265381869/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1204028450157/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(9477/10000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (214994993947/156250000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (974552958197/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using ((by norm_num : (12/5 : ℝ)≤(24123265381869/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(47901/50000 : ℝ)|=(2099/50000 : ℝ) by norm_num, show |(2:ℝ)-(47901/50000 : ℝ)|=(52099/50000 : ℝ) by norm_num, show (1:ℝ)/(279/100 : ℝ)=(100/279 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1204028450157/10000000000000 : ℝ)≤(24123265381869/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandPeakUpper1 (p : ℝ) (ha : (279/100 : ℝ)≤p) (hb : p≤(141/50 : ℝ)) :
    1<affineFrameK (279/100 : ℝ) (102461/100000 : ℝ) (12/5 : ℝ) p ∧ affineFrameK (279/100 : ℝ) (102461/100000 : ℝ) (12/5 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (67451/100000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (279/100 : ℝ) (141/50 : ℝ),
      0<affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (47901/50000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) x)<1 ∧
      (12/5 : ℝ)≤scaledCyclicExponentRate x (47901/50000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (279/100 : ℝ) (9477/10000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (47901/50000 : ℝ) := by
    intro x hx
    by_cases cut0 : x≤(447/160 : ℝ)
    · exact rateCellPeakUpper1_0 x hx.1 cut0
    by_cases cut1 : x≤(1119/400 : ℝ)
    · exact rateCellPeakUpper1_1 x (le_of_not_ge cut0) cut1
    by_cases cut2 : x≤(2241/800 : ℝ)
    · exact rateCellPeakUpper1_2 x (le_of_not_ge cut1) cut2
    by_cases cut3 : x≤(561/200 : ℝ)
    · exact rateCellPeakUpper1_3 x (le_of_not_ge cut2) cut3
    by_cases cut4 : x≤(2247/800 : ℝ)
    · exact rateCellPeakUpper1_4 x (le_of_not_ge cut3) cut4
    by_cases cut5 : x≤(45/16 : ℝ)
    · exact rateCellPeakUpper1_5 x (le_of_not_ge cut4) cut5
    exact rateCellPeakUpper1_6 x (le_of_not_ge cut5) hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsPeakUpper1_.1 anchorFactsPeakUpper1_.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(279/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(67451/100000 : ℝ))).trans anchorFactsPeakUpper1_.2.2


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFactsPeakUpper2_ :
    (20681/20000 : ℝ)<cyclicRatio (141/50 : ℝ) (18873/20000 : ℝ) ∧
    scalarEnvelope (141/50 : ℝ) (930083/1000000 : ℝ)<cyclicRatio (141/50 : ℝ) (18873/20000 : ℝ) ∧
    (338671/500000 : ℝ)*(3:ℝ)^(1/(141/50 : ℝ))≤1 := by
  let v0:ℝ:= (141/50 : ℝ)
  have h0:RatInterval.Contains ⟨141/50,141/50⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (141/50:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (18873/20000 : ℝ)
  have h8:RatInterval.Contains ⟨18873/20000,18873/20000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (18873/20000:ℚ)
  let v10:ℝ:= (1127/20000 : ℝ)
  have h10:RatInterval.Contains ⟨1127/20000,1127/20000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1127/20000:ℚ)
  let v12:ℝ:= (21127/20000 : ℝ)
  have h12:RatInterval.Contains ⟨21127/20000,21127/20000⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (21127/20000:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨50/141,50/141⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (930083/1000000 : ℝ)
  have h16:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (930083/1000000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨2122789209797/2500000000000,8491156839191/10000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (18873/20000:ℚ) (8491156839188,8491156839191)) (right:=powerIntervalFromScaled (18873/20000:ℚ) (8491156839188,8491156839191)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨3002761613/10000000000000,187672601/625000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1127/20000:ℚ) (3002761613,3002761616)) (right:=powerIntervalFromScaled (1127/20000:ℚ) (3002761613,3002761616)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨70616239703251/10000000000000,35308119851627/5000000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (70616239703251,70616239703254)) (right:=powerIntervalFromScaled (2:ℚ) (70616239703251,70616239703254)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨8151381363861/10000000000000,1018922670483/1250000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8151381363861,8151381363864)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8151381363861,8151381363864)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨7122789209797/2500000000000,28491156839191/10000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨3002761613/5000000000000,187672601/312500000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨70622245226477/10000000000000,35311122613243/5000000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨18151381363861/10000000000000,2268922670483/1250000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨907569068193/1000000000000,2268922670483/2500000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨14495884181549/10000000000000,905992761347/625000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (7122789209797/2500000000000:ℚ) (14495884181549,14495884181552)) (right:=powerIntervalFromScaled (28491156839191/10000000000000:ℚ) (14495884181549,14495884181552)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨5000150783993/2500000000000,2500075391997/1250000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (70622245226477/10000000000000:ℚ) (20000603135972,20000603135975)) (right:=powerIntervalFromScaled (35311122613243/5000000000000:ℚ) (20000603135973,20000603135976)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨1932385250919/2000000000000,9661926254599/10000000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (907569068193/1000000000000:ℚ) (9661926254595,9661926254598)) (right:=powerIntervalFromScaled (2268922670483/2500000000000:ℚ) (9661926254596,9661926254599)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨2759487160007/2000000000000,6898717900021/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨14763588586129/10000000000000,3690897146533/2500000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14763588586129,14763588586132)) (right:=powerIntervalFromScaled (3:ℚ) (14763588586129,14763588586132)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨15595516802957/10000000000000,15595516802961/10000000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨1039701120197/2000000000000,5198505600987/10000000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨3586194216149/10000000000000,448274277019/1250000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨3101282099979/5000000000000,1240512839993/2000000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨338073745401/10000000000000,67614749081/2000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨801725722981/1250000000000,6413805783851/10000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨517028568917/500000000000,5170285689179/5000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨69917/1000000,69917/1000000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨338073745401/5000000000000,67614749081/1000000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨2585123843181/2500000000000,10340495372847/10000000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (517028568917/500000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(10340495372847/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3690897146533/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(18873/20000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num] using ((by norm_num : (20681/20000 : ℝ)<(517028568917/500000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (10340495372847/10000000000000 : ℝ)<(517028568917/500000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(338671/500000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellPeakUpper2_0 (p : ℝ) (ha : (141/50 : ℝ)≤p) (hb : p≤(1131/400 : ℝ)) :
    0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (18873/20000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (489/200 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) := by
  have hpI : (⟨(141/50:ℚ), (1131/400:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (18873/20000 : ℝ)
  have h6:RatInterval.Contains ⟨18873/20000,18873/20000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (18873/20000:ℚ)
  let v8:ℝ:= (1127/20000 : ℝ)
  have h8:RatInterval.Contains ⟨1127/20000,1127/20000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1127/20000:ℚ)
  let v10:ℝ:= (21127/20000 : ℝ)
  have h10:RatInterval.Contains ⟨21127/20000,21127/20000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (21127/20000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨400/1131,50/141⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (930083/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (930083/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (50/141 : ℝ)
  have h18:RatInterval.Contains ⟨50/141,50/141⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50/141:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,50/53157⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8487463992761/10000000000000,8491156839191/10000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (18873/20000:ℚ) (8487463992761,8491156839191)) (right:=powerIntervalFromScaled (18873/20000:ℚ) (8487463992761,8491156839191)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨117547271/400000000000,187672601/625000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1127/20000:ℚ) (2938681775,3002761616)) (right:=powerIntervalFromScaled (1127/20000:ℚ) (2938681775,3002761616)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨70616239703251/10000000000000,7098430143379/1000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (70616239703251,70984301433790)) (right:=powerIntervalFromScaled (2:ℚ) (70616239703251,70984301433790)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8146951388537/10000000000000,1018922670483/1250000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8146951388537,8151381363864)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8146951388537,8151381363864)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28487463992761/10000000000000,28491156839191/10000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨117547271/200000000000,187672601/312500000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨70622117066801/10000000000000,35495153478511/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18146951388537/10000000000000,2268922670483/1250000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨2268368923567/2500000000000,2268922670483/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14480951404017/10000000000000,905992761347/625000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28487463992761/10000000000000:ℚ) (14480951404017,14495217889041)) (right:=powerIntervalFromScaled (28491156839191/10000000000000:ℚ) (14481615275094,14495884181552)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9981924833853/5000000000000,4007500930337/2000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (70622117066801/10000000000000:ℚ) (19963849667706,20000590265217)) (right:=powerIntervalFromScaled (35495153478511/5000000000000:ℚ) (20000598417170,20037504651685)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9661089996293/10000000000000,4831403855017/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2268368923567/2500000000000:ℚ) (9661089996293,9661973593738)) (right:=powerIntervalFromScaled (2268922670483/2500000000000:ℚ) (9661926254596,9662807710034)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6886040691851/5000000000000,13837146533153/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨7374170140829/5000000000000,3690897146533/2500000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14748340281658,14763588586132)) (right:=powerIntervalFromScaled (3:ℚ) (14748340281658,14763588586132)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15579409256529/10000000000000,15595516802961/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5193136418843/10000000000000,5198505600987/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨447811285069/1250000000000,358989230469/1000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6162853466847/10000000000000,3113959308149/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨168596144983/5000000000000,338910003707/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-28999972149/500000000000,-579999442979/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨18873, 10000, -1⟩ ⟨18873, 10000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-492486623699/10000000000000,-49227243881/1000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1392505928509/10000000000000,-347052069361/2500000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-244406790451/5000000000000,-487241808143/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨5234395188053/5000000000000,10470086597877/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28487463992761, 20000000000000, 1⟩ ⟨28491156839191, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10958900178779/10000000000000,-10956032184249/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-7190432596241/2500000000000,-28761730384963/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨1127, 625, -5⟩ ⟨1127, 625, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-8636462001/10000000000000,-8452157289/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-8636462001/5000000000000,-8452157289/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨978948949041/200000000000,49202568402853/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨3058135908003/625000000000,1967426563531/400000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨27596618433819/2000000000000,69536232604799/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9718445945911/5000000000000,9846240171337/5000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19547582753463/10000000000000,19599582529953/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨70622117066801, 40000000000000, 2⟩ ⟨35495153478511, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-162690638131/10000000000000,144897589211/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨13611353951/5000000000000,30090702433/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨4876254323/5000000000000,10802238111/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨6010328171/10000000000000,6727545983/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨641010769531/1000000000000,802188714931/1250000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨882805248581/1000000000000,4440001118297/5000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5396670773059/5000000000000,1110379776799/1000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨119105232083/125000000000,2465043725361/2500000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9534428894811/10000000000000,9866902447427/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨1899038142691/5000000000000,969674257281/2500000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨12290762623659/5000000000000,25978684223387/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-362407247527/5000000000000,-724814495053/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨930083, 500000, -1⟩ ⟨930083, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-23632957469/400000000000,-59050284569/1000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-167055468109/1000000000000,-333043604969/2000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨91/50,731/400⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4379690516081/5000000000000,8764144021409/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8759381032162,8764144021409)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8759381032162,8764144021409)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-167055468109/1000000000000,-333043604969/2000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨2268368923567/1250000000000,2268922670483/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-184114085647/2000000000000,-458702836843/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-972296945251/10000000000000,-969856075373/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨2268368923567, 1250000000000, -1⟩ ⟨2268922670483, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨24642823569/5000000000000,10978254313/2000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨69917/1000000,69917/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨67547442927/1000000000000,675594526663/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3329119437/10000000000000,463553033/1250000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3329119437/10000000000000,463553033/1250000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨11369864041/10000000000000,5742999531/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨11369864041/5000000000000,5742999531/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨1449207604419/10000000000000,1630812932603/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (930083/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13837146533153/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4831403855017/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (12290762623659/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1630812932603/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(930083/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13837146533153/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4831403855017/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (489/200 : ℝ)≤(12290762623659/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1630812932603/10000000000000 : ℝ)≤(12290762623659/5000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper2_1 (p : ℝ) (ha : (1131/400 : ℝ)≤p) (hb : p≤(567/200 : ℝ)) :
    0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (18873/20000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (489/200 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) := by
  have hpI : (⟨(1131/400:ℚ), (567/200:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (18873/20000 : ℝ)
  have h6:RatInterval.Contains ⟨18873/20000,18873/20000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (18873/20000:ℚ)
  let v8:ℝ:= (1127/20000 : ℝ)
  have h8:RatInterval.Contains ⟨1127/20000,1127/20000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1127/20000:ℚ)
  let v10:ℝ:= (21127/20000 : ℝ)
  have h10:RatInterval.Contains ⟨21127/20000,21127/20000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (21127/20000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨200/567,400/1131⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (930083/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (930083/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (50/141 : ℝ)
  have h18:RatInterval.Contains ⟨50/141,50/141⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50/141:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨50/53157,50/26649⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8483772752373/10000000000000,2121865998191/2500000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (18873/20000:ℚ) (8483772752373,8487463992764)) (right:=powerIntervalFromScaled (18873/20000:ℚ) (8483772752373,8487463992764)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨2875969421/10000000000000,1469340889/5000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1127/20000:ℚ) (2875969421,2938681778)) (right:=powerIntervalFromScaled (1127/20000:ℚ) (2875969421,2938681778)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨70984301433787/10000000000000,71354281553609/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (70984301433787,71354281553609)) (right:=powerIntervalFromScaled (2:ℚ) (70984301433787,71354281553609)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨407126191037/500000000000,407347569427/500000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8142523820740,8146951388540)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8142523820740,8146951388540)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28483772752373/10000000000000,7121865998191/2500000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨2875969421/5000000000000,1469340889/2500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨70990053372629/10000000000000,14272031783433/2000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨907126191037/500000000000,907347569427/500000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨907126191037/1000000000000,907347569427/1000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14466113098851/10000000000000,724047570201/500000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28483772752373/10000000000000:ℚ) (14466113098851,14480287766076)) (right:=powerIntervalFromScaled (7121865998191/2500000000000:ℚ) (14466774333186,14480951404020)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19963929736851/10000000000000,5009347310291/2500000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (70990053372629/10000000000000:ℚ) (19963929736851,20000573149553)) (right:=powerIntervalFromScaled (14272031783433/2000000000000:ℚ) (20000581069222,20037389241164)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9661139799241/10000000000000,1932570519247/2000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (907126191037/1000000000000:ℚ) (9661139799241,9662020931797)) (right:=powerIntervalFromScaled (907347569427/1000000000000:ℚ) (9661973593736,9662852596235)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨6893169233103/5000000000000,13851259909447/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨7366594140119/5000000000000,14748340281661/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14733188280238,14748340281661)) (right:=powerIntervalFromScaled (3:ℚ) (14733188280238,14748340281661)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15563403439829/10000000000000,15579409256533/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5187801146609/10000000000000,1038627283769/2000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1791250105697/5000000000000,3589863001457/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨6148740090553/10000000000000,3106830766897/5000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨67429480753/2000000000000,338860200759/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-28999972149/500000000000,-579999442979/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨18873, 10000, -1⟩ ⟨18873, 10000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-123068109703/2500000000000,-492058347073/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1395592364033/10000000000000,-347823744087/2500000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-30622531471/625000000000,-488388498429/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10467494550141/10000000000000,2617197594027/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28483772752373, 20000000000000, 1⟩ ⟨7121865998191, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2739687719911/2500000000000,-1095588304857/1000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-7190432596241/2500000000000,-28761730384963/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨1127, 625, -5⟩ ⟨1127, 625, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-8452157299/10000000000000,-2067946427/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-8452157299/5000000000000,-2067946427/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨49202568402843/10000000000000,49459019079769/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨9837132817649/2000000000000,49442475508353/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨17384058151189/1250000000000,140169418066181/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9744405514213/5000000000000,19744937692951/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨195995468089/100000000000,3930309244507/2000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨70990053372629, 40000000000000, 2⟩ ⟨14272031783433, 8000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-162735194109/10000000000000,145390884051/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨27372007037/10000000000000,944994941/312500000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨9806022099/10000000000000,10855687601/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨150736703/250000000000,6745356847/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6410136998543/10000000000000,3208749894303/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4418615913833/5000000000000,8889045754081/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨10793147854461/10000000000000,2220828352739/2000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4769077487007/5000000000000,9870522419729/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨4772092221067/5000000000000,154332309009/156250000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3780700470117/10000000000000,482619870707/1250000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨24719725143497/10000000000000,1632843545569/625000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-362407247527/5000000000000,-724814495053/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨930083, 500000, -1⟩ ⟨930083, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-147625711423/2500000000000,-295090964579/5000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-1674075567537/10000000000000,-834369702347/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨731/400,367/200⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨8754620631427/10000000000000,1751876206433/2000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8754620631427,8759381032165)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8754620631427,8759381032165)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-1674075567537/10000000000000,-834369702347/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨907126191037/500000000000,907347569427/500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-922735769333/10000000000000,-114946263491/1250000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-974737084047/10000000000000,-30384279539/312500000000⟩ v136:= contains_log_of_witnesses h42 ⟨907126191037, 500000000000, -1⟩ ⟨907347569427, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨9912235183/2000000000000,55166976119/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨69917/1000000,69917/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨675477911343/10000000000000,675597664971/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3347747959/10000000000000,149082721/400000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3347747959/10000000000000,149082721/400000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨5683418593/5000000000000,5741311783/5000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨5683418593/2500000000000,5741311783/2500000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨728872617777/5000000000000,20493101797/125000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (930083/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(13851259909447/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1932570519247/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (24719725143497/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(20493101797/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(930083/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (13851259909447/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1932570519247/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (489/200 : ℝ)≤(24719725143497/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (20493101797/125000000000 : ℝ)≤(24719725143497/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper2_2 (p : ℝ) (ha : (567/200 : ℝ)≤p) (hb : p≤(1137/400 : ℝ)) :
    0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (18873/20000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (489/200 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) := by
  have hpI : (⟨(567/200:ℚ), (1137/400:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (18873/20000 : ℝ)
  have h6:RatInterval.Contains ⟨18873/20000,18873/20000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (18873/20000:ℚ)
  let v8:ℝ:= (1127/20000 : ℝ)
  have h8:RatInterval.Contains ⟨1127/20000,1127/20000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1127/20000:ℚ)
  let v10:ℝ:= (21127/20000 : ℝ)
  have h10:RatInterval.Contains ⟨21127/20000,21127/20000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (21127/20000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨400/1137,200/567⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (930083/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (930083/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (50/141 : ℝ)
  have h18:RatInterval.Contains ⟨50/141,50/141⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50/141:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨50/26649,50/17813⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8480083117323/10000000000000,1060471594047/1250000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (18873/20000:ℚ) (8480083117323,8483772752376)) (right:=powerIntervalFromScaled (18873/20000:ℚ) (8480083117323,8483772752376)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨2814595367/10000000000000,179748089/625000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1127/20000:ℚ) (2814595367,2875969424)) (right:=powerIntervalFromScaled (1127/20000:ℚ) (2814595367,2875969424)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨35677140776803/5000000000000,573809520493/80000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (71354281553606,71726190061625)) (right:=powerIntervalFromScaled (2:ℚ) (71354281553606,71726190061625)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8138098659163/10000000000000,8142523820743/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8138098659163,8142523820743)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8138098659163,8142523820743)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28480083117323/10000000000000,3560471594047/1250000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨2814595367/5000000000000,179748089/312500000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨3567995537217/500000000000,71731942000473/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18138098659163/10000000000000,18142523820743/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9069049329581/10000000000000,2267815477593/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14451368381643/10000000000000,7233056549427/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28480083117323/10000000000000:ℚ) (14451368381643,14465452096662)) (right:=powerIntervalFromScaled (3560471594047/1250000000000:ℚ) (14452026997865,14466113098854)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19964009791587/10000000000000,10018637429547/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3567995537217/500000000000:ℚ) (19964009791587,20000556534090)) (right:=powerIntervalFromScaled (71731942000473/10000000000000:ℚ) (20000564228126,20037274859094)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9661189588061/10000000000000,4831448747151/5000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9069049329581/10000000000000:ℚ) (9661189588061,9662068268771)) (right:=powerIntervalFromScaled (2267815477593/2500000000000:ℚ) (9662020931794,9662897494302)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13800534846619/10000000000000,6932656593457/5000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨2943626336069/2000000000000,14733188280241/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14718131680345,14733188280241)) (right:=powerIntervalFromScaled (3:ℚ) (14718131680345,14733188280241)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨3886874600133/2500000000000,15563403439833/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨1295624866711/2500000000000,5187801146611/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1791254994147/5000000000000,448729231863/1250000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨3067343406543/5000000000000,6199465153381/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨168551252849/5000000000000,338810411939/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-28999972149/500000000000,-579999442979/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨18873, 10000, -1⟩ ⟨18873, 10000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-19682333883/400000000000,-245922174223/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1398675851561/10000000000000,-348594681961/2500000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-12277666517/250000000000,-19581376947/400000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2616549779977/2500000000000,10467494550143/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28480083117323, 20000000000000, 1⟩ ⟨3560471594047, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10958601210823/10000000000000,-10955733543583/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-7190432596241/2500000000000,-28761730384963/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨1127, 625, -5⟩ ⟨1127, 625, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-8271785717/10000000000000,-2023815827/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-8271785717/5000000000000,-2023815827/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨49459019079759/10000000000000,49716806413527/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨1977699020333/400000000000,49700615886911/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨140169418066101/10000000000000,28254800131709/2000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19540725394717/10000000000000,19797390325317/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19651511444969/10000000000000,4925877626333/2500000000000⟩ v92:= contains_log_of_witnesses h38 ⟨3567995537217, 2000000000000, 2⟩ ⟨71731942000473, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-32557022123/2000000000000,36469720087/2500000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨13760837929/5000000000000,30389343099/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨1971933573/2000000000000,10909269269/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨6048597443/10000000000000,6763163469/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨801270768137/1250000000000,3208745005853/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8846372125801/10000000000000,444902544431/500000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1349118554121/1250000000000,11104480091171/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9547843817261/10000000000000,9880822894291/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨597118275919/625000000000,61797412861/62500000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨752687645893/2000000000000,3843336818799/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨2485832719103/1000000000000,5254549406629/2000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-362407247527/5000000000000,-724814495053/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨930083, 500000, -1⟩ ⟨930083, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-14754548229/250000000000,-589861187033/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-838796066819/5000000000000,-836128232619/5000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨367/200,737/400⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨1749972563559/2000000000000,875462063143/1000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8749862817795,8754620631430)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8749862817795,8754620631430)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-838796066819/5000000000000,-836128232619/5000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9069049329581/5000000000000,2267815477593/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-924899662949/10000000000000,-9217330961/100000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-977176491807/10000000000000,-243684271011/2500000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9069049329581, 5000000000000, -1⟩ ⟨2267815477593, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨9967484219/2000000000000,55443395707/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨69917/1000000,69917/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨168870348107/2500000000000,67560080411/1000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3366425059/10000000000000,3745760273/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3366425059/10000000000000,3745760273/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨5681904967/5000000000000,2869812381/2500000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨5681904967/2500000000000,2869812381/1250000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨366577215257/2500000000000,824054673291/5000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (930083/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(6932656593457/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4831448747151/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (2485832719103/1000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(824054673291/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(930083/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (6932656593457/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4831448747151/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (489/200 : ℝ)≤(2485832719103/1000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (824054673291/5000000000000 : ℝ)≤(2485832719103/1000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper2_3 (p : ℝ) (ha : (1137/400 : ℝ)≤p) (hb : p≤(57/20 : ℝ)) :
    0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (18873/20000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (489/200 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (18873/20000 : ℝ) := by
  have hpI : (⟨(1137/400:ℚ), (57/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (18873/20000 : ℝ)
  have h6:RatInterval.Contains ⟨18873/20000,18873/20000⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (18873/20000:ℚ)
  let v8:ℝ:= (1127/20000 : ℝ)
  have h8:RatInterval.Contains ⟨1127/20000,1127/20000⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1127/20000:ℚ)
  let v10:ℝ:= (21127/20000 : ℝ)
  have h10:RatInterval.Contains ⟨21127/20000,21127/20000⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (21127/20000:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨20/57,400/1137⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (930083/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (930083/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (50/141 : ℝ)
  have h18:RatInterval.Contains ⟨50/141,50/141⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (50/141:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨50/17813,10/2679⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨930083/1000000,930083/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8476395086913/10000000000000,4240041558663/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (18873/20000:ℚ) (8476395086913,8480083117326)) (right:=powerIntervalFromScaled (18873/20000:ℚ) (8476395086913,8480083117326)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨1377265527/5000000000000,281459537/1000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1127/20000:ℚ) (2754531054,2814595370)) (right:=powerIntervalFromScaled (1127/20000:ℚ) (2754531054,2814595370)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨35863095030811/5000000000000,18025009252217/2500000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (71726190061622,72100037008868)) (right:=powerIntervalFromScaled (2:ℚ) (71726190061622,72100037008868)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨8133675902499/10000000000000,4069049329583/5000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8133675902499,8138098659166)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8133675902499,8138098659166)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28476395086913/10000000000000,14240041558663/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨1377265527/2500000000000,281459537/500000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨7173169912373/1000000000000,9013208274951/1250000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨18133675902499/10000000000000,9069049329583/5000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨9066837951249/10000000000000,9069049329583/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨14436716378907/10000000000000,7225684190823/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28476395086913/10000000000000:ℚ) (14436716378907,14450709996586)) (right:=powerIntervalFromScaled (14240041558663/5000000000000:ℚ) (14437372395454,14451368381646)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨2495511227661/1250000000000,10018580743167/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (7173169912373/1000000000000:ℚ) (19964089821288,20000540404079)) (right:=powerIntervalFromScaled (9013208274951/1250000000000:ℚ) (20000547878940,20037161486334)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9661239362853/10000000000000,301966950129/312500000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (9066837951249/10000000000000:ℚ) (9661239362853,9662115604657)) (right:=powerIntervalFromScaled (9069049329583/10000000000000:ℚ) (9662068268768,9662942404128)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13814670897631/10000000000000,2775861346921/2000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14703169591589/10000000000000,3679532920087/2500000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14703169591589,14718131680348)) (right:=powerIntervalFromScaled (3:ℚ) (14703169591589,14718131680348)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨621267727923/400000000000,1943437300067/1250000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨207089242641/400000000000,2591249733423/5000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨3582519612883/10000000000000,897451215849/2500000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨1224138653079/2000000000000,6185329102369/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨10533049871/312500000000,338760637147/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-28999972149/500000000000,-579999442979/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨18873, 10000, -1⟩ ⟨18873, 10000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-15370135889/312500000000,-491630442887/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1401756393077/10000000000000,-698729766953/5000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-492252052551/10000000000000,-490679584097/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10464904085337/10000000000000,1046619911991/1000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28476395086913, 20000000000000, 1⟩ ⟨14240041558663, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10958451172461/10000000000000,-5477791834717/5000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-7190432596241/2500000000000,-28761730384963/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨1127, 625, -5⟩ ⟨1127, 625, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-4047631659/5000000000000,-7922507951/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-4047631659/2500000000000,-7922507951/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨12429201603379/2500000000000,49975937370969/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨310628849293/62500000000,49960092355067/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨17659250082307/1250000000000,142386263211941/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨19592635101293/10000000000000,19849838349199/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨3940695329267/2000000000000,19755475362757/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨7173169912373, 4000000000000, 2⟩ ⟨9013208274951, 5000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-20355032683/1250000000000,9147606429/625000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨1383585711/500000000000,954350539/312500000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨9913445891/10000000000000,10962983061/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨121354323/200000000000,3390482909/5000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1602548784151/2500000000000,6417480387117/10000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8855473620177/10000000000000,8907017875611/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1079274340797/1000000000000,444192515013/400000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9557485453861/10000000000000,1236384584823/1250000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9563553170011/10000000000000,4948928822201/5000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨749257720981/2000000000000,1912914805231/5000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨4999466334757/2000000000000,2642043549833/1000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-362407247527/5000000000000,-724814495053/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨930083, 500000, -1⟩ ⟨930083, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-117972237407/2000000000000,-589540619219/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-33622087661/200000000000,-167576921013/1000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨737/400,37/20⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨8745107589859/10000000000000,4374931408899/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (930083/1000000:ℚ) (8745107589859,8749862817798)) (right:=powerIntervalFromScaled (930083/1000000:ℚ) (8745107589859,8749862817798)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-33622087661/200000000000,-167576921013/1000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨9066837951249/5000000000000,9069049329583/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-231765527311/2500000000000,-461947319181/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-122451896071/1250000000000,-244294122951/2500000000000⟩ v136:= contains_log_of_witnesses h42 ⟨9066837951249, 5000000000000, -1⟩ ⟨9069049329583, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨313214891/62500000000,27860265103/5000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨69917/1000000,69917/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨168871218133/2500000000000,67560394407/1000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3385150731/10000000000000,1882250499/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3385150731/10000000000000,1882250499/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨11360782293/10000000000000,11475876929/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨11360782293/5000000000000,11475876929/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨3687246247/25000000000,414199139297/2500000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (930083/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(2775861346921/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(301966950129/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (4999466334757/2000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(414199139297/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(930083/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (2775861346921/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (301966950129/312500000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using ((by norm_num : (489/200 : ℝ)≤(4999466334757/2000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(18873/20000 : ℝ)|=(1127/20000 : ℝ) by norm_num, show |(2:ℝ)-(18873/20000 : ℝ)|=(21127/20000 : ℝ) by norm_num, show (1:ℝ)/(141/50 : ℝ)=(50/141 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (414199139297/2500000000000 : ℝ)≤(4999466334757/2000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandPeakUpper2 (p : ℝ) (ha : (141/50 : ℝ)≤p) (hb : p≤(57/20 : ℝ)) :
    1<affineFrameK (141/50 : ℝ) (20681/20000 : ℝ) (489/200 : ℝ) p ∧ affineFrameK (141/50 : ℝ) (20681/20000 : ℝ) (489/200 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (338671/500000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (141/50 : ℝ) (57/20 : ℝ),
      0<affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (18873/20000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (489/200 : ℝ)≤scaledCyclicExponentRate x (18873/20000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (141/50 : ℝ) (930083/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (18873/20000 : ℝ) := by
    intro x hx
    by_cases cut0 : x≤(1131/400 : ℝ)
    · exact rateCellPeakUpper2_0 x hx.1 cut0
    by_cases cut1 : x≤(567/200 : ℝ)
    · exact rateCellPeakUpper2_1 x (le_of_not_ge cut0) cut1
    by_cases cut2 : x≤(1137/400 : ℝ)
    · exact rateCellPeakUpper2_2 x (le_of_not_ge cut1) cut2
    exact rateCellPeakUpper2_3 x (le_of_not_ge cut2) hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsPeakUpper2_.1 anchorFactsPeakUpper2_.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(141/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(338671/500000 : ℝ))).trans anchorFactsPeakUpper2_.2.2


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal
open RatInterval (contains_add contains_divPos contains_log_of_witnesses contains_mul contains_of_endpoints contains_reciprocal contains_rpow_of_certificates contains_sub point_contains)

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFactsPeakUpper3_ :
    (52181/50000 : ℝ)<cyclicRatio (57/20 : ℝ) (11627/12500 : ℝ) ∧
    scalarEnvelope (57/20 : ℝ) (913389/1000000 : ℝ)<cyclicRatio (57/20 : ℝ) (11627/12500 : ℝ) ∧
    (5441/8000 : ℝ)*(3:ℝ)^(1/(57/20 : ℝ))≤1 := by
  let v0:ℝ:= (57/20 : ℝ)
  have h0:RatInterval.Contains ⟨57/20,57/20⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (57/20:ℚ)
  let v2:ℝ:= (1 : ℝ)
  have h2:RatInterval.Contains ⟨1,1⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v4:ℝ:= (2 : ℝ)
  have h4:RatInterval.Contains ⟨2,2⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v6:ℝ:= (3 : ℝ)
  have h6:RatInterval.Contains ⟨3,3⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v8:ℝ:= (11627/12500 : ℝ)
  have h8:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v10:ℝ:= (873/12500 : ℝ)
  have h10:RatInterval.Contains ⟨873/12500,873/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v12:ℝ:= (13373/12500 : ℝ)
  have h12:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v12:= by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v14:ℝ:= 1/v0
  have h14:RatInterval.Contains ⟨20/57,20/57⟩ v14:= contains_of_endpoints (contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16:ℝ:= (913389/1000000 : ℝ)
  have h16:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v18:ℝ:= v8 ^ v0
  have h18:RatInterval.Contains ⟨8135595163327/10000000000000,813559516333/1000000000000⟩ v18:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8135595163327,8135595163330)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8135595163327,8135595163330)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20:ℝ:= v10 ^ v0
  have h20:RatInterval.Contains ⟨5078050989/10000000000000,317378187/625000000000⟩ v20:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (5078050989,5078050992)) (right:=powerIntervalFromScaled (873/12500:ℚ) (5078050989,5078050992)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v4 ^ v0
  have h22:RatInterval.Contains ⟨14420007401773/2000000000000,18025009252217/2500000000000⟩ v22:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (72100037008865,72100037008868)) (right:=powerIntervalFromScaled (2:ℚ) (72100037008865,72100037008868)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v16 ^ v0
  have h24:RatInterval.Contains ⟨193111871757/250000000000,7724474870283/10000000000000⟩ v24:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7724474870280,7724474870283)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7724474870280,7724474870283)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v18 + v4
  have h26:RatInterval.Contains ⟨28135595163327/10000000000000,2813559516333/1000000000000⟩ v26:= contains_of_endpoints (contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v4 * v20
  have h28:RatInterval.Contains ⟨5078050989/5000000000000,317378187/312500000000⟩ v28:= contains_of_endpoints (contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v28 + v22
  have h30:RatInterval.Contains ⟨72110193110843/10000000000000,18027548277713/2500000000000⟩ v30:= contains_of_endpoints (contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v2 + v24
  have h32:RatInterval.Contains ⟨443111871757/250000000000,17724474870283/10000000000000⟩ v32:= contains_of_endpoints (contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v32 / v4
  have h34:RatInterval.Contains ⟨443111871757/500000000000,4431118717571/5000000000000⟩ v34:= contains_of_endpoints (contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v26 ^ v14
  have h36:RatInterval.Contains ⟨1437585625343/1000000000000,7187928126717/5000000000000⟩ v36:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28135595163327/10000000000000:ℚ) (14375856253430,14375856253433)) (right:=powerIntervalFromScaled (2813559516333/1000000000000:ℚ) (14375856253431,14375856253434)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v30 ^ v14
  have h38:RatInterval.Contains ⟨2500123556859/1250000000000,5000247113719/2500000000000⟩ v38:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (72110193110843/10000000000000:ℚ) (20000988454872,20000988454875)) (right:=powerIntervalFromScaled (18027548277713/2500000000000:ℚ) (20000988454873,20000988454876)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v34 ^ v14
  have h40:RatInterval.Contains ⟨9585045281461/10000000000000,1198130660183/1250000000000⟩ v40:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (443111871757/500000000000:ℚ) (9585045281461,9585045281464)) (right:=powerIntervalFromScaled (4431118717571/5000000000000:ℚ) (9585045281461,9585045281464)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v38 / v36
  have h42:RatInterval.Contains ⟨13912902370663/10000000000000,13912902370671/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v6 ^ v14
  have h44:RatInterval.Contains ⟨14703169591589/10000000000000,1837896198949/1250000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14703169591589,14703169591592)) (right:=powerIntervalFromScaled (3:ℚ) (14703169591589,14703169591592)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v44 * v12
  have h46:RatInterval.Contains ⟨3146007791173/2000000000000,15730038955869/10000000000000⟩ v46:= contains_of_endpoints (contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v46 / v6
  have h48:RatInterval.Contains ⟨5243346318621/10000000000000,5243346318623/10000000000000⟩ v48:= contains_of_endpoints (contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v48 / v36
  have h50:RatInterval.Contains ⟨364732801037/1000000000000,3647328010373/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 - v42
  have h52:RatInterval.Contains ⟨6087097629329/10000000000000,6087097629337/10000000000000⟩ v52:= contains_of_endpoints (contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v2 - v40
  have h54:RatInterval.Contains ⟨51869339817/1250000000000,414954718539/10000000000000⟩ v54:= contains_of_endpoints (contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v2 - v50
  have h56:RatInterval.Contains ⟨6352671989627/10000000000000,635267198963/1000000000000⟩ v56:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v52
  have h58:RatInterval.Contains ⟨10436290620689/10000000000000,2609072655177/2500000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v16
  have h60:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v60:= contains_of_endpoints (contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v4 * v54
  have h62:RatInterval.Contains ⟨51869339817/625000000000,414954718539/5000000000000⟩ v62:= contains_of_endpoints (contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= v60 / v62
  have h64:RatInterval.Contains ⟨5218099477513/5000000000000,5218099477551/5000000000000⟩ v64:= contains_of_endpoints (contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (10436290620689/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(5218099477551/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(1837896198949/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(11627/12500 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num] using ((by norm_num : (52181/50000 : ℝ)<(10436290620689/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (5218099477551/5000000000000 : ℝ)<(10436290620689/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(5441/8000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCellPeakUpper3_0 (p : ℝ) (ha : (57/20 : ℝ)≤p) (hb : p≤(457/160 : ℝ)) :
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (11627/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (63/25 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) := by
  have hpI : (⟨(57/20:ℚ), (457/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (11627/12500 : ℝ)
  have h6:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v8:ℝ:= (873/12500 : ℝ)
  have h8:RatInterval.Contains ⟨873/12500,873/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v10:ℝ:= (13373/12500 : ℝ)
  have h10:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨160/457,20/57⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (913389/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (20/57 : ℝ)
  have h18:RatInterval.Contains ⟨20/57,20/57⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (20/57:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨0,20/26049⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8131914707167/10000000000000,813559516333/1000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8131914707167,8135595163330)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8131914707167,8135595163330)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨99885559/200000000000,317378187/625000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (4994277950,5078050992)) (right:=powerIntervalFromScaled (873/12500:ℚ) (4994277950,5078050992)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨14420007401773/2000000000000,18103266042823/2500000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (72100037008865,72413064171292)) (right:=powerIntervalFromScaled (2:ℚ) (72100037008865,72413064171292)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨1544020488393/2000000000000,7724474870283/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7720102441965,7724474870283)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7720102441965,7724474870283)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28131914707167/10000000000000,2813559516333/1000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨99885559/100000000000,317378187/312500000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨14422005112953/2000000000000,18105805068319/2500000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨3544020488393/2000000000000,17724474870283/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨4430025610491/5000000000000,4431118717571/5000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨3590946273469/2500000000000,7187928126717/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28131914707167/10000000000000:ℚ) (14363785093876,14375196391851)) (right:=powerIntervalFromScaled (2813559516333/1000000000000:ℚ) (14364442988863,14375856253434)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19970656875983/10000000000000,4006281997797/2000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (14422005112953/2000000000000:ℚ) (19970656875983,20000972148984)) (right:=powerIntervalFromScaled (18105805068319/2500000000000:ℚ) (20000982028550,20031409988985)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9584215557933/10000000000000,9585934214871/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (4430025610491/5000000000000:ℚ) (9584215557933,9585106230070)) (right:=powerIntervalFromScaled (4431118717571/5000000000000:ℚ) (9585045281461,9585934214871)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨13891803398641/10000000000000,1743221742917/1250000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14690772745511/10000000000000,1837896198949/1250000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14690772745511,14703169591592)) (right:=powerIntervalFromScaled (3:ℚ) (14690772745511,14703169591592)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15716776314057/10000000000000,15730038955869/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨5238925438019/10000000000000,5243346318623/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨728850559669/2000000000000,456299147853/1250000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨756778257083/1250000000000,6108196601359/10000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨414065785129/10000000000000,415784442067/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-361993323109/5000000000000,-723986646217/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨11627, 6250, -1⟩ ⟨11627, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-589006225729/10000000000000,-36796235351/625000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1682349032239/10000000000000,-335581666401/2000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-299010758733/5000000000000,-9318202631/156250000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2585798983919/2500000000000,1034450413509/1000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28131914707167, 20000000000000, 1⟩ ⟨2813559516333, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-2735631413139/2500000000000,-546978045203/500000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-6653870918627/2500000000000,-26615483674507/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3492, 3125, -4⟩ ⟨3492, 3125, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-1689434791/1250000000000,-3323128081/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-1689434791/625000000000,-3323128081/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨49975937370959/10000000000000,25096455633021/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨49948906414303/10000000000000,25083163120697/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨142354383280763/10000000000000,71643784663491/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨3931180710927/2000000000000,2483835780891/1250000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19756079924591/10000000000000,19799418769839/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨14422005112953, 8000000000000, 2⟩ ⟨18105805068319, 10000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-35878803801/2500000000000,114606322537/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨348777873/80000000000,23280991311/5000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨7943967123/5000000000000,3399390879/2000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨9618914549/10000000000000,10382073907/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨793700852147/1250000000000,1271149440331/2000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8820748956287/10000000000000,1107947671441/1250000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1349505711107/1250000000000,11057131975093/10000000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨47614604371/50000000000,9800578899697/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9532539788749/10000000000000,2452740243401/2500000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨1832682657259/5000000000000,1865503286043/5000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨12774756094063/5000000000000,13383333081077/5000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-226483553051/2500000000000,-905934212203/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨913389, 500000, -1⟩ ⟨913389, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-69978660563/1000000000000,-174847623097/2500000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-1998765492331/10000000000000,-398652580661/2000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨37/20,297/160⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4226075878933/5000000000000,1057117349547/1250000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (8452151757866,8456938796376)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (8452151757866,8456938796376)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-1998765492331/10000000000000,-398652580661/2000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨4430025610491/2500000000000,4431118717571/2500000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-1127964975867/10000000000000,-562291102527/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-605162736223/5000000000000,-301964570187/2500000000000⟩ v136:= contains_log_of_witnesses h42 ⟨4430025610491, 2500000000000, -1⟩ ⟨4431118717571, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨79893304881/10000000000000,1339738553/156250000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨103762311711/1250000000000,166049469657/2000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨6631931203/10000000000000,7118812039/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨6631931203/10000000000000,7118812039/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨17145047441/10000000000000,17287670227/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨17145047441/5000000000000,17287670227/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨959055083177/5000000000000,2076054925919/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (913389/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(1743221742917/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9585934214871/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (12774756094063/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2076054925919/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(913389/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (1743221742917/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9585934214871/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (63/25 : ℝ)≤(12774756094063/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2076054925919/10000000000000 : ℝ)≤(12774756094063/5000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper3_1 (p : ℝ) (ha : (457/160 : ℝ)≤p) (hb : p≤(229/80 : ℝ)) :
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (11627/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (63/25 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) := by
  have hpI : (⟨(457/160:ℚ), (229/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (11627/12500 : ℝ)
  have h6:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v8:ℝ:= (873/12500 : ℝ)
  have h8:RatInterval.Contains ⟨873/12500,873/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v10:ℝ:= (13373/12500 : ℝ)
  have h10:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨80/229,160/457⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (913389/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (20/57 : ℝ)
  have h18:RatInterval.Contains ⟨20/57,20/57⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (20/57:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨20/26049,20/13053⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨1625647183201/2000000000000,813191470717/1000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8128235916005,8131914707170)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8128235916005,8131914707170)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨2455943461/5000000000000,4994277953/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (4911886922,4994277953)) (right:=powerIntervalFromScaled (873/12500:ℚ) (4911886922,4994277953)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨72413064171289/10000000000000,36363725181103/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (72413064171289,72727450362206)) (right:=powerIntervalFromScaled (2:ℚ) (72413064171289,72727450362206)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨3857866244329/5000000000000,482506402623/625000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7715732488658,7720102441968)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7715732488658,7720102441968)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨5625647183201/2000000000000,2813191470717/1000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨2455943461/2500000000000,4994277953/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨72422887945133/10000000000000,2273044966191/312500000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨8857866244329/5000000000000,1107506402623/625000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨8857866244329/10000000000000,1107506402623/1250000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨7175888463717/5000000000000,359094627347/250000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (5625647183201/2000000000000:ℚ) (14351776927434,14363127440616)) (right:=powerIntervalFromScaled (2813191470717/1000000000000:ℚ) (14352432626162,14363785093880)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19970700845657/10000000000000,625978774957/312500000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (72422887945133/10000000000000:ℚ) (19970700845657,20000949896015)) (right:=powerIntervalFromScaled (2273044966191/312500000000:ℚ) (20000959554039,20031320798624)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9584278581273/10000000000000,9585993095037/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (8857866244329/10000000000000:ℚ) (9584278581273,9585167176847)) (right:=powerIntervalFromScaled (1107506402623/1250000000000:ℚ) (9585106230068,9585993095037)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨2780701704339/2000000000000,6978690130117/5000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨1467844041807/1000000000000,7345386372757/5000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14678440418070,14690772745514)) (right:=powerIntervalFromScaled (3:ℚ) (14678440418070,14690772745514)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨3925895674217/2500000000000,15716776314061/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨2617263782811/5000000000000,5238925438021/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨364425360823/1000000000000,146014684161/400000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨3021309869883/5000000000000,1219298295661/2000000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨414006904963/10000000000000,415721418727/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-361993323109/5000000000000,-723986646217/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨11627, 6250, -1⟩ ⟨11627, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-294369882809/5000000000000,-4597448641/78125000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-842633789541/5000000000000,-1680827223149/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-299568658361/5000000000000,-298740281393/5000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨2068377631407/2000000000000,5171597967839/5000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨5625647183201, 4000000000000, 1⟩ ⟨2813191470717, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-27355833131/25000000000,-10939368719821/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-6653870918627/2500000000000,-26615483674507/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3492, 3125, -4⟩ ⟨3492, 3125, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-13292512333/10000000000000,-6536612309/5000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-13292512333/5000000000000,-6536612309/2500000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨3137056954127/625000000000,50410827167881/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨25083163120683/5000000000000,10076936143729/2000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨143287569326901/10000000000000,72113074278561/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨3939857423031/2000000000000,2489305395181/1250000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨19799372882773/10000000000000,9921355686153/5000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨72422887945133, 40000000000000, 2⟩ ⟨2273044966191, 1250000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-143424257151/10000000000000,4602811147/400000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨43789634281/10000000000000,46754166861/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨15958053273/10000000000000,17066987269/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨9642844771/10000000000000,2080974849/2000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨253985315839/400000000000,635574639177/1000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨4414108753941/5000000000000,1774191384551/2000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨1079594446267/1000000000000,442296141243/400000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨4765447295973/5000000000000,9808975040169/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9540537436717/10000000000000,4909689957207/5000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨182566266597/500000000000,743344166901/2000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨25669233341781/10000000000000,6723161469973/2500000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-226483553051/2500000000000,-905934212203/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨913389, 500000, -1⟩ ⟨913389, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-69939049239/1000000000000,-87374325421/1250000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-2002005284467/10000000000000,-1996503335869/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨297/160,149/80⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨131990116079/156250000000,8452151757869/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (8447367429056,8452151757869)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (8447367429056,8452151757869)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-2002005284467/10000000000000,-1996503335869/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨8857866244329/5000000000000,1107506402623/625000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-1130071977407/10000000000000,-70418023203/625000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-48511675037/400000000000,-1210325472443/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨8857866244329, 5000000000000, -1⟩ ⟨1107506402623, 625000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨20063373759/2500000000000,86103504677/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨415051976101/5000000000000,166050489591/2000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨333093717/500000000000,3574382277/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨333093717/500000000000,3574382277/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨3428034347/2000000000000,17282429799/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨3428034347/1000000000000,17282429799/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨481838666313/2500000000000,1042691500489/5000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (913389/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(6978690130117/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9585993095037/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (25669233341781/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1042691500489/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(913389/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (6978690130117/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9585993095037/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (63/25 : ℝ)≤(25669233341781/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1042691500489/5000000000000 : ℝ)≤(25669233341781/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper3_2 (p : ℝ) (ha : (229/80 : ℝ)≤p) (hb : p≤(23/8 : ℝ)) :
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (11627/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (63/25 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) := by
  have hpI : (⟨(229/80:ℚ), (23/8:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (11627/12500 : ℝ)
  have h6:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v8:ℝ:= (873/12500 : ℝ)
  have h8:RatInterval.Contains ⟨873/12500,873/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v10:ℝ:= (13373/12500 : ℝ)
  have h10:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨8/23,80/229⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (913389/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (20/57 : ℝ)
  have h18:RatInterval.Contains ⟨20/57,20/57⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (20/57:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨20/13053,4/1311⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8120883325667/10000000000000,1016029489501/1250000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8120883325667,8128235916008)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8120883325667,8128235916008)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨2375580039/5000000000000,196475477/400000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (4751160078,4911886925)) (right:=powerIntervalFromScaled (873/12500:ℚ) (4751160078,4911886925)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨72727450362203/10000000000000,586882587651/80000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (72727450362203,73360323456375)) (right:=powerIntervalFromScaled (2:ℚ) (72727450362203,73360323456375)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨7707000001461/10000000000000,7715732488661/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7707000001461,7715732488661)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7707000001461,7715732488661)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28120883325667/10000000000000,3516029489501/1250000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨2375580039/2500000000000,196475477/200000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨72736952682359/10000000000000,2934805889209/400000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨17707000001461/10000000000000,17715732488661/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨885350000073/1000000000000,8857866244331/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨1432794763363/1000000000000,14351776927437/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28120883325667/10000000000000:ℚ) (14327947633630,14350466252517)) (right:=powerIntervalFromScaled (3516029489501/1250000000000:ℚ) (14329250561949,14351776927437)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨9970361602763/5000000000000,4012313400393/2000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (72736952682359/10000000000000:ℚ) (19940723205526,20000912845624)) (right:=powerIntervalFromScaled (2934805889209/400000000000:ℚ) (20000931515963,20061567001965)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9583516345531/10000000000000,1917386604419/2000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (885350000073/1000000000000:ℚ) (9583516345531,9585289064889)) (right:=powerIntervalFromScaled (8857866244331/10000000000000:ℚ) (9585167176844,9586933022095)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨868390866613/625000000000,7000851592617/5000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14653967331961/10000000000000,14678440418073/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14653967331961,14678440418073)) (right:=powerIntervalFromScaled (3:ℚ) (14653967331961,14678440418073)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨627096016417/400000000000,1962947837109/1250000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨653225017101/1250000000000,654315945703/1250000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨455152710639/1250000000000,3653368716493/10000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨2999148407383/5000000000000,381609133387/625000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨82613395581/2000000000000,416483654469/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-361993323109/5000000000000,-723986646217/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨11627, 6250, -1⟩ ⟨11627, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-11769468521/200000000000,-293970554163/5000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-845930549947/5000000000000,-1682981422583/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-37602417221/625000000000,-598324554589/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10339273861743/10000000000000,10341888157037/10000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28120883325667, 20000000000000, 1⟩ ⟨3516029489501, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10943526832573/10000000000000,-2734399604083/2500000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-6653870918627/2500000000000,-26615483674507/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3492, 3125, -4⟩ ⟨3492, 3125, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-13073224627/10000000000000,-12645442349/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-13073224627/5000000000000,-12645442349/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨50410827167871/10000000000000,12712375342189/2500000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨50384680718617/10000000000000,25412105242029/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨144226148557041/10000000000000,146119605141667/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨2457166742907/1250000000000,4017754380769/2000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨1984264452401/1000000000000,9964660232057/5000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨72736952682359, 40000000000000, 2⟩ ⟨2934805889209, 1600000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-135993260429/5000000000000,49225475967/2000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨10649013527/2500000000000,970489407/200000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨15510167591/10000000000000,17727778197/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨1860691777/2000000000000,270603283/250000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨6346631283507/10000000000000,794847289361/1250000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨2204542656143/2500000000000,8903372658577/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5332805947737/5000000000000,1398706776551/1250000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨376204742039/400000000000,9962566137369/10000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨470721100493/500000000000,9973390268689/10000000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3597956467803/10000000000000,3728013585521/10000000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨25253185896167/10000000000000,13859798413263/5000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-226483553051/2500000000000,-905934212203/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨913389, 500000, -1⟩ ⟨913389, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-69899460337/1000000000000,-698203497477/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-2009609484689/10000000000000,-1998607511527/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨149/80,15/8⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨8437806894391/10000000000000,8447367429059/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (8437806894391,8447367429059)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (8437806894391,8447367429059)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-2009609484689/10000000000000,-1998607511527/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨885350000073/500000000000,8857866244331/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-45396950009/400000000000,-564077018211/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-48708892739/400000000000,-606395937961/5000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨885350000073, 500000000000, -1⟩ ⟨8857866244331, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨77868125697/10000000000000,89568282053/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨415018967101/5000000000000,830333855977/10000000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨6463349819/10000000000000,3718578851/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨6463349819/10000000000000,3718578851/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨17062432823/10000000000000,4336465861/2500000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨17062432823/5000000000000,4336465861/1250000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨232885128487/1250000000000,2179395452909/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (913389/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7000851592617/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1917386604419/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (25253185896167/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2179395452909/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(913389/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7000851592617/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1917386604419/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (63/25 : ℝ)≤(25253185896167/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2179395452909/10000000000000 : ℝ)≤(25253185896167/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper3_3 (p : ℝ) (ha : (23/8 : ℝ)≤p) (hb : p≤(231/80 : ℝ)) :
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (11627/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (63/25 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) := by
  have hpI : (⟨(23/8:ℚ), (231/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (11627/12500 : ℝ)
  have h6:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v8:ℝ:= (873/12500 : ℝ)
  have h8:RatInterval.Contains ⟨873/12500,873/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v10:ℝ:= (13373/12500 : ℝ)
  have h10:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨80/231,8/23⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (913389/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (20/57 : ℝ)
  have h18:RatInterval.Contains ⟨20/57,20/57⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (20/57:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨4/1311,20/4389⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨8113537386291/10000000000000,812088332567/1000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8113537386291,8120883325670)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8113537386291,8120883325670)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨4595692541/10000000000000,4751160081/10000000000000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (4595692541,4751160081)) (right:=powerIntervalFromScaled (873/12500:ℚ) (4595692541,4751160081)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨18340080864093/2500000000000,73998703801951/10000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (73360323456372,73998703801951)) (right:=powerIntervalFromScaled (2:ℚ) (73360323456372,73998703801951)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨769827739749/1000000000000,963375000183/1250000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7698277397490,7707000001464)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7698277397490,7707000001464)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨28113537386291/10000000000000,2812088332567/1000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨4595692541/5000000000000,4751160081/5000000000000⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨36684757420727/5000000000000,74008206122113/10000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨1769827739749/1000000000000,2213375000183/1250000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨1769827739749/2000000000000,2213375000183/2500000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨1788045567587/1250000000000,7163973816817/5000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (28113537386291/10000000000000:ℚ) (14304364540696,14326645662018)) (right:=powerIntervalFromScaled (2812088332567/1000000000000:ℚ) (14305658859726,14327947633634)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19940942385957/10000000000000,5015315135367/2500000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (36684757420727/5000000000000:ℚ) (19940942385957,20000871553656)) (right:=powerIntervalFromScaled (74008206122113/10000000000000:ℚ) (20000889396308,20061260541468)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨479182322017/500000000000,1198380844961/1250000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1769827739749/2000000000000:ℚ) (9583646440340,9585410945553)) (right:=powerIntervalFromScaled (2213375000183/2500000000000:ℚ) (9585289064887,9587046759688)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨434922338841/312500000000,876535815537/625000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨7314873204683/5000000000000,3663491832991/2500000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14629746409366,14653967331964)) (right:=powerIntervalFromScaled (3:ℚ) (14629746409366,14653967331964)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨3912871974649/2500000000000,15677400410429/10000000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨1043432526573/2000000000000,522580013681/1000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1820624546609/5000000000000,730658131921/2000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨373464184463/625000000000,190077661159/312500000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨51619155039/1250000000000,20817677983/500000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-361993323109/5000000000000,-723986646217/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨11627, 6250, -1⟩ ⟨11627, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-73492638541/1250000000000,-4699274177/80000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-848839975149/5000000000000,-1688801657359/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-301932824563/5000000000000,-600550714499/10000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨1033666124857/1000000000000,2067854772349/2000000000000⟩ v72:= contains_log_of_witnesses h34 ⟨28113537386291, 20000000000000, 1⟩ ⟨2812088332567, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10943139510871/10000000000000,-10937211963069/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-6653870918627/2500000000000,-26615483674507/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3492, 3125, -4⟩ ⟨3492, 3125, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-6322721179/5000000000000,-12231657979/10000000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-6322721179/2500000000000,-12231657979/5000000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨25424750684373/5000000000000,51291992905417/10000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨5082421048403/1000000000000,51267529589459/10000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨73059802570793/5000000000000,148034991689563/10000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9871851568763/5000000000000,20176634942927/10000000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨9964617136089/5000000000000,500397721901/250000000000⟩ v92:= contains_log_of_witnesses h38 ⟨36684757420727, 20000000000000, 2⟩ ⟨74008206122113, 40000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-136102869257/5000000000000,247400670749/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨4298337581/1000000000000,48910923613/10000000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨15651317819/10000000000000,17868582039/10000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨1169041329/1250000000000,1358567313/1250000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1269341868079/2000000000000,3179375453391/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8833042144859/10000000000000,8917876658997/10000000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨2133001244911/2000000000000,559527009081/500000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨9420444945667/10000000000000,2494896427181/2500000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨9429797276299/10000000000000,2497613561807/2500000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨3570572725161/10000000000000,184983128431/500000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨25488263054801/10000000000000,27979976928709/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-226483553051/2500000000000,-905934212203/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨913389, 500000, -1⟩ ⟨913389, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-698203497479/10000000000000,-697413286941/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-2016062598971/10000000000000,-401012639991/2000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨15/8,151/80⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨4214128590059/5000000000000,4218903447197/5000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (8428257180118,8437806894394)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (8428257180118,8437806894394)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-2016062598971/10000000000000,-401012639991/2000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨1769827739749/1000000000000,2213375000183/1250000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-569564640019/5000000000000,-566178121587/5000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-1222649608861/10000000000000,-152215289809/1250000000000⟩ v136:= contains_log_of_witnesses h42 ⟨1769827739749, 1000000000000, -1⟩ ⟨2213375000183, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨39296519217/5000000000000,90293365687/10000000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨207512300461/2500000000000,103792963363/1250000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨3261804441/5000000000000,3748726399/5000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨3261804441/5000000000000,3748726399/5000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨4263259467/2500000000000,3467005733/2000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨4263259467/1250000000000,3467005733/1000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨376325243417/2000000000000,219827483409/1000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (913389/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(876535815537/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1198380844961/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (25488263054801/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(219827483409/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(913389/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (876535815537/625000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1198380844961/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (63/25 : ℝ)≤(25488263054801/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (219827483409/1000000000000 : ℝ)≤(25488263054801/10000000000000 : ℝ)).trans h116Lo))
private theorem rateCellPeakUpper3_4 (p : ℝ) (ha : (231/80 : ℝ)≤p) (hb : p≤(29/10 : ℝ)) :
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (11627/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (63/25 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (11627/12500 : ℝ) := by
  have hpI : (⟨(231/80:ℚ), (29/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0:ℝ:= (1 : ℝ)
  have h0:RatInterval.Contains ⟨1,1⟩ v0:= by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (1:ℚ)
  let v2:ℝ:= (2 : ℝ)
  have h2:RatInterval.Contains ⟨2,2⟩ v2:= by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (2:ℚ)
  let v4:ℝ:= (3 : ℝ)
  have h4:RatInterval.Contains ⟨3,3⟩ v4:= by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (3:ℚ)
  let v6:ℝ:= (11627/12500 : ℝ)
  have h6:RatInterval.Contains ⟨11627/12500,11627/12500⟩ v6:= by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (11627/12500:ℚ)
  let v8:ℝ:= (873/12500 : ℝ)
  have h8:RatInterval.Contains ⟨873/12500,873/12500⟩ v8:= by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (873/12500:ℚ)
  let v10:ℝ:= (13373/12500 : ℝ)
  have h10:RatInterval.Contains ⟨13373/12500,13373/12500⟩ v10:= by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (13373/12500:ℚ)
  let v12:ℝ:= 1/p
  have h12:RatInterval.Contains ⟨10/29,80/231⟩ v12:= contains_of_endpoints (contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14:ℝ:= (913389/1000000 : ℝ)
  have h14:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v14:= by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (913389/1000000:ℚ)
  let v16:ℝ:= (0 : ℝ)
  have h16:RatInterval.Contains ⟨0,0⟩ v16:= by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (0:ℚ)
  let v18:ℝ:= (20/57 : ℝ)
  have h18:RatInterval.Contains ⟨20/57,20/57⟩ v18:= by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using point_contains (20/57:ℚ)
  let v20:ℝ:= v18 - v12
  have h20:RatInterval.Contains ⟨20/4389,10/1653⟩ v20:= contains_of_endpoints (contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22:ℝ:= v16 * v20
  have h22:RatInterval.Contains ⟨0,0⟩ v22:= contains_of_endpoints (contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24:ℝ:= v14 - v22
  have h24:RatInterval.Contains ⟨913389/1000000,913389/1000000⟩ v24:= contains_of_endpoints (contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26:ℝ:= v6 ^ p
  have h26:RatInterval.Contains ⟨405309904593/500000000000,4056768693147/5000000000000⟩ v26:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (11627/12500:ℚ) (8106198091860,8113537386294)) (right:=powerIntervalFromScaled (11627/12500:ℚ) (8106198091860,8113537386294)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28:ℝ:= v8 ^ p
  have h28:RatInterval.Contains ⟨889062443/2000000000000,4487981/9765625000⟩ v28:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (873/12500:ℚ) (4445312215,4595692544)) (right:=powerIntervalFromScaled (873/12500:ℚ) (4445312215,4595692544)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30:ℝ:= v2 ^ p
  have h30:RatInterval.Contains ⟨18499675950487/2500000000000,37321319661473/5000000000000⟩ v30:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (73998703801948,74642639322946)) (right:=powerIntervalFromScaled (2:ℚ) (73998703801948,74642639322946)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32:ℝ:= v24 ^ p
  have h32:RatInterval.Contains ⟨7689564665561/10000000000000,7698277397493/10000000000000⟩ v32:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (7689564665561,7698277397493)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (7689564665561,7698277397493)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34:ℝ:= v26 + v2
  have h34:RatInterval.Contains ⟨1405309904593/500000000000,14056768693147/5000000000000⟩ v34:= contains_of_endpoints (contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36:ℝ:= v2 * v28
  have h36:RatInterval.Contains ⟨889062443/1000000000000,4487981/4882812500⟩ v36:= contains_of_endpoints (contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38:ℝ:= v36 + v30
  have h38:RatInterval.Contains ⟨37003797213189/5000000000000,37325915354017/5000000000000⟩ v38:= contains_of_endpoints (contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40:ℝ:= v0 + v32
  have h40:RatInterval.Contains ⟨17689564665561/10000000000000,17698277397493/10000000000000⟩ v40:= contains_of_endpoints (contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42:ℝ:= v40 / v2
  have h42:RatInterval.Contains ⟨442239116639/500000000000,8849138698747/10000000000000⟩ v42:= contains_of_endpoints (contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44:ℝ:= v34 ^ v12
  have h44:RatInterval.Contains ⟨1785127986827/1250000000000,14304364540699/10000000000000⟩ v44:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (1405309904593/500000000000:ℚ) (14281023894616,14303071171683)) (right:=powerIntervalFromScaled (14056768693147/5000000000000:ℚ) (14282309703463,14304364540699)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46:ℝ:= v38 ^ v12
  have h46:RatInterval.Contains ⟨19941161194071/10000000000000,10030479153767/5000000000000⟩ v46:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (37003797213189/5000000000000:ℚ) (19941161194071,20000832145181)) (right:=powerIntervalFromScaled (37325915354017/5000000000000:ℚ) (20000849197005,20060958307534)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48:ℝ:= v42 ^ v12
  have h48:RatInterval.Contains ⟨9583776456597/10000000000000,9587160560197/10000000000000⟩ v48:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (442239116639/500000000000:ℚ) (9583776456597,9585532818800)) (right:=powerIntervalFromScaled (8849138698747/10000000000000:ℚ) (9585410945551,9587160560197)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50:ℝ:= v46 / v44
  have h50:RatInterval.Contains ⟨69703065583/50000000000,14047282922829/10000000000000⟩ v50:= contains_of_endpoints (contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52:ℝ:= v4 ^ v12
  have h52:RatInterval.Contains ⟨14605773805563/10000000000000,14629746409369/10000000000000⟩ v52:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14605773805563,14629746409369)) (right:=powerIntervalFromScaled (3:ℚ) (14605773805563,14629746409369)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54:ℝ:= v52 * v10
  have h54:RatInterval.Contains ⟨15625841048143/10000000000000,78257439493/50000000000⟩ v54:= contains_of_endpoints (contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56:ℝ:= v54 / v4
  have h56:RatInterval.Contains ⟨2604306841357/5000000000000,5217162632867/10000000000000⟩ v56:= contains_of_endpoints (contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58:ℝ:= v56 / v44
  have h58:RatInterval.Contains ⟨1820637913657/5000000000000,730642658589/2000000000000⟩ v58:= contains_of_endpoints (contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60:ℝ:= v2 - v50
  have h60:RatInterval.Contains ⟨5952717077171/10000000000000,30296934417/50000000000⟩ v60:= contains_of_endpoints (contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62:ℝ:= v0 - v48
  have h62:RatInterval.Contains ⟨412839439803/10000000000000,416223543403/10000000000000⟩ v62:= contains_of_endpoints (contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64:ℝ:= Real.log v6
  have h64:RatInterval.Contains ⟨-361993323109/5000000000000,-723986646217/10000000000000⟩ v64:= contains_log_of_witnesses h6 ⟨11627, 6250, -1⟩ ⟨11627, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66:ℝ:= v26 * v64
  have h66:RatInterval.Contains ⟨-587409272127/10000000000000,-586877917009/10000000000000⟩ v66:= contains_of_endpoints (contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68:ℝ:= p * v66
  have h68:RatInterval.Contains ⟨-1703486889169/10000000000000,-1694609985363/10000000000000⟩ v68:= contains_of_endpoints (contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70:ℝ:= v68 / v34
  have h70:RatInterval.Contains ⟨-606089405477/10000000000000,-301386830493/5000000000000⟩ v70:= contains_of_endpoints (contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72:ℝ:= Real.log v34
  have h72:RatInterval.Contains ⟨10334050316871/10000000000000,2584165312143/2500000000000⟩ v72:= contains_log_of_witnesses h34 ⟨1405309904593, 1000000000000, 1⟩ ⟨14056768693147, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74:ℝ:= v70 - v72
  have h74:RatInterval.Contains ⟨-10942750654049/10000000000000,-10936823977857/10000000000000⟩ v74:= contains_of_endpoints (contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76:ℝ:= Real.log v8
  have h76:RatInterval.Contains ⟨-6653870918627/2500000000000,-26615483674507/10000000000000⟩ v76:= contains_log_of_witnesses h8 ⟨3492, 3125, -4⟩ ⟨3492, 3125, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78:ℝ:= v28 * v76
  have h78:RatInterval.Contains ⟨-3057914497/2500000000000,-2957853367/2500000000000⟩ v78:= contains_of_endpoints (contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80:ℝ:= v2 * v78
  have h80:RatInterval.Contains ⟨-3057914497/1250000000000,-2957853367/1250000000000⟩ v80:= contains_of_endpoints (contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82:ℝ:= Real.log v2
  have h82:RatInterval.Contains ⟨6931471805599/10000000000000,8664339757/12500000000⟩ v82:= contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84:ℝ:= v30 * v82
  have h84:RatInterval.Contains ⟨51291992905407/10000000000000,25869167498129/5000000000000⟩ v84:= contains_of_endpoints (contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86:ℝ:= v80 + v84
  have h86:RatInterval.Contains ⟨51267529589431/10000000000000,25857336084661/5000000000000⟩ v86:= contains_of_endpoints (contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88:ℝ:= p * v86
  have h88:RatInterval.Contains ⟨74017495844741/5000000000000,74986274645517/5000000000000⟩ v88:= contains_of_endpoints (contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90:ℝ:= v88 / v38
  have h90:RatInterval.Contains ⟨9915027554277/5000000000000,1013224051217/500000000000⟩ v90:= contains_of_endpoints (contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92:ℝ:= Real.log v38
  have h92:RatInterval.Contains ⟨20015826223277/10000000000000,20102499545757/10000000000000⟩ v92:= contains_log_of_witnesses h38 ⟨37003797213189, 20000000000000, 2⟩ ⟨37325915354017, 20000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94:ℝ:= v90 - v92
  have h94:RatInterval.Contains ⟨-272444437203/10000000000000,248654801063/10000000000000⟩ v94:= contains_of_endpoints (contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96:ℝ:= Real.log v4
  have h96:RatInterval.Contains ⟨10986122886681/10000000000000,5493061443341/5000000000000⟩ v96:= contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98:ℝ:= v96 + v74
  have h98:RatInterval.Contains ⟨5421529079/1250000000000,1971956353/400000000000⟩ v98:= contains_of_endpoints (contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100:ℝ:= v58 * v98
  have h100:RatInterval.Contains ⟨631721049/400000000000,3601988581/2000000000000⟩ v100:= contains_of_endpoints (contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102:ℝ:= v100 * v60
  have h102:RatInterval.Contains ⟨940114169/1000000000000,10912921181/10000000000000⟩ v102:= contains_of_endpoints (contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104:ℝ:= v0 - v58
  have h104:RatInterval.Contains ⟨1269357341411/2000000000000,3179362086343/5000000000000⟩ v104:= contains_of_endpoints (contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106:ℝ:= v104 * v50
  have h106:RatInterval.Contains ⟨8847809801663/10000000000000,2233069937049/2500000000000⟩ v106:= contains_of_endpoints (contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108:ℝ:= v94 - v74
  have h108:RatInterval.Contains ⟨5332189770327/5000000000000,1398925681889/1250000000000⟩ v108:= contains_of_endpoints (contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110:ℝ:= v106 * v108
  have h110:RatInterval.Contains ⟨1887128036569/2000000000000,1999295286011/2000000000000⟩ v110:= contains_of_endpoints (contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112:ℝ:= v102 + v110
  have h112:RatInterval.Contains ⟨1889008264907/2000000000000,2501847337809/2500000000000⟩ v112:= contains_of_endpoints (contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114:ℝ:= v60 * v60
  have h114:RatInterval.Contains ⟨885871015021/2500000000000,229476058767/625000000000⟩ v114:= contains_of_endpoints (contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116:ℝ:= v112 / v114
  have h116:RatInterval.Contains ⟨5144894730677/2000000000000,28241666059587/10000000000000⟩ v116:= contains_of_endpoints (contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118:ℝ:= Real.log v24
  have h118:RatInterval.Contains ⟨-226483553051/2500000000000,-905934212203/10000000000000⟩ v118:= contains_log_of_witnesses h24 ⟨913389, 500000, -1⟩ ⟨913389, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120:ℝ:= v32 * v118
  have h120:RatInterval.Contains ⟨-697413286943/10000000000000,-696623970747/10000000000000⟩ v120:= contains_of_endpoints (contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122:ℝ:= p * v120
  have h122:RatInterval.Contains ⟨-404499706427/2000000000000,-2011501715531/10000000000000⟩ v122:= contains_of_endpoints (contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124:ℝ:= p - v0
  have h124:RatInterval.Contains ⟨151/80,19/10⟩ v124:= contains_of_endpoints (contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126:ℝ:= v24 ^ v124
  have h126:RatInterval.Contains ⟨8418718273989/10000000000000,8428257180121/10000000000000⟩ v126:= contains_of_endpoints (contains_rpow_of_certificates (left:=powerIntervalFromScaled (913389/1000000:ℚ) (8418718273989,8428257180121)) (right:=powerIntervalFromScaled (913389/1000000:ℚ) (8418718273989,8428257180121)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128:ℝ:= v16 * v126
  have h128:RatInterval.Contains ⟨0,0⟩ v128:= contains_of_endpoints (contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130:ℝ:= v122 - v128
  have h130:RatInterval.Contains ⟨-404499706427/2000000000000,-2011501715531/10000000000000⟩ v130:= contains_of_endpoints (contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132:ℝ:= v2 * v42
  have h132:RatInterval.Contains ⟨442239116639/250000000000,8849138698747/5000000000000⟩ v132:= contains_of_endpoints (contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134:ℝ:= v130 / v132
  have h134:RatInterval.Contains ⟨-285832151663/2500000000000,-1136552258931/10000000000000⟩ v134:= contains_of_endpoints (contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136:ℝ:= Real.log v42
  have h136:RatInterval.Contains ⟨-1227573747547/10000000000000,-1222649608857/10000000000000⟩ v136:= contains_log_of_witnesses h42 ⟨442239116639, 250000000000, -1⟩ ⟨8849138698747, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138:ℝ:= v134 - v136
  have h138:RatInterval.Contains ⟨15864200441/2000000000000,11377686077/1250000000000⟩ v138:= contains_of_endpoints (contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140:ℝ:= v16 * v62
  have h140:RatInterval.Contains ⟨0,0⟩ v140:= contains_of_endpoints (contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142:ℝ:= v0 - v24
  have h142:RatInterval.Contains ⟨86611/1000000,86611/1000000⟩ v142:= contains_of_endpoints (contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144:ℝ:= v142 * v48
  have h144:RatInterval.Contains ⟨415030231341/5000000000000,10379419541/125000000000⟩ v144:= contains_of_endpoints (contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146:ℝ:= v144 * v138
  have h146:RatInterval.Contains ⟨6584122779/10000000000000,7558001741/10000000000000⟩ v146:= contains_of_endpoints (contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148:ℝ:= v140 + v146
  have h148:RatInterval.Contains ⟨6584122779/10000000000000,7558001741/10000000000000⟩ v148:= contains_of_endpoints (contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150:ℝ:= v62 * v62
  have h150:RatInterval.Contains ⟨3408728061/2000000000000,17324203809/10000000000000⟩ v150:= contains_of_endpoints (contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152:ℝ:= v2 * v150
  have h152:RatInterval.Contains ⟨3408728061/1000000000000,17324203809/5000000000000⟩ v152:= contains_of_endpoints (contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154:ℝ:= v148 / v152
  have h154:RatInterval.Contains ⟨950133531617/5000000000000,2217249837989/10000000000000⟩ v154:= contains_of_endpoints (contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (913389/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14047282922829/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9587160560197/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (5144894730677/2000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2217249837989/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(913389/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14047282922829/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9587160560197/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using ((by norm_num : (63/25 : ℝ)≤(5144894730677/2000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(11627/12500 : ℝ)|=(873/12500 : ℝ) by norm_num, show |(2:ℝ)-(11627/12500 : ℝ)|=(13373/12500 : ℝ) by norm_num, show (1:ℝ)/(57/20 : ℝ)=(20/57 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2217249837989/10000000000000 : ℝ)≤(5144894730677/2000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandPeakUpper3 (p : ℝ) (ha : (57/20 : ℝ)≤p) (hb : p≤(29/10 : ℝ)) :
    1<affineFrameK (57/20 : ℝ) (52181/50000 : ℝ) (63/25 : ℝ) p ∧ affineFrameK (57/20 : ℝ) (52181/50000 : ℝ) (63/25 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (5441/8000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (57/20 : ℝ) (29/10 : ℝ),
      0<affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (11627/12500 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (63/25 : ℝ)≤scaledCyclicExponentRate x (11627/12500 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (57/20 : ℝ) (913389/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (11627/12500 : ℝ) := by
    intro x hx
    by_cases cut0 : x≤(457/160 : ℝ)
    · exact rateCellPeakUpper3_0 x hx.1 cut0
    by_cases cut1 : x≤(229/80 : ℝ)
    · exact rateCellPeakUpper3_1 x (le_of_not_ge cut0) cut1
    by_cases cut2 : x≤(23/8 : ℝ)
    · exact rateCellPeakUpper3_2 x (le_of_not_ge cut1) cut2
    by_cases cut3 : x≤(231/80 : ℝ)
    · exact rateCellPeakUpper3_3 x (le_of_not_ge cut2) cut3
    exact rateCellPeakUpper3_4 x (le_of_not_ge cut3) hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFactsPeakUpper3_.1 anchorFactsPeakUpper3_.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(57/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(5441/8000 : ℝ))).trans anchorFactsPeakUpper3_.2.2


end HlawkaSchatten.MiddlePrimal
end
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators
namespace HlawkaSchatten.MiddlePrimal.BridgeCone.Peak
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
set_option Elab.async false
noncomputable section
/-- An interior anchor gives one affine budget on the full interval. -/
theorem shifted_lower {p : ℝ} (ha : 11/4≤p) (hb : p≤29/10) :
    10369/10000 + (63/25)*(100/283-1/p) ≤ cyclicConstant p := by
  have pos : 0 < p := by linarith only [ha]
  norm_num
  rcases le_total p (279/100) with h0 | h0
  · have base := (affine_scalar_bandPeakUpper0 p ha h0).2.1
    have inv := one_div_le_one_div_of_le pos h0
    norm_num [affineFrameK] at base inv
    linarith only [base,inv]
  rcases le_total p (141/50) with h1 | h1
  · have base := (affine_scalar_bandPeakUpper1 p h0 h1).2.1
    have inv := one_div_le_one_div_of_le pos h1
    norm_num [affineFrameK] at base inv
    linarith only [base,inv]
  rcases le_total p (57/20) with h2 | h2
  · have base := (affine_scalar_bandPeakUpper2 p h1 h2).2.1
    have inv := one_div_le_one_div_of_le pos h2
    norm_num [affineFrameK] at base inv
    linarith only [base,inv]
  have base := (affine_scalar_bandPeakUpper3 p h2 hb).2.1
  norm_num [affineFrameK] at base
  linarith only [base]


end
end HlawkaSchatten.MiddlePrimal.BridgeCone.Peak
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6


section
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 4096 in
theorem activation_lt_271 : Real.log 3 / Real.log (3 / 2) < (271/100 : ℝ) := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))).2
  have powers : (2 : ℝ)^271 < (3 : ℝ)^171 := by
    exact_mod_cast (by decide +kernel : (2 : ℕ)^271 < (3 : ℕ)^171)
  have bound : (3 : ℝ)^100 < (3/2 : ℝ)^271 := by
    have split : (3 : ℝ)^271 = (3 : ℝ)^100 * (3 : ℝ)^171 :=
      pow_add (3:ℝ) 100 171
    rw [div_pow, lt_div_iff₀ (by positivity), split]
    exact mul_lt_mul_of_pos_left powers (show (0 : ℝ) < (3 : ℝ)^100 by positivity)
  have h := Real.log_lt_log (show 0 < (3 : ℝ)^100 by positivity) bound
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h]

theorem sharp_deficit_of_affine_dual_budget {p q cap u : ℝ} {P : PairSignMatrix}
    (dual : p.HolderConjugate q) (mass : 0<endpointFourMass p P)
    (peak : endpointNormalizedFourWeights p P 0≤u) (half : u≤1/2) (capNonneg : 0≤cap)
    (budget : ScalarBudget q (endpointNormalizedFourWeights p P) cap)
    (capBound : cap≤1+q*((cyclicConstant p-1)/cyclicConstant p*(1-2*u))) :
    0≤tripleDeficit p (cyclicConstant p) (pairOrbitRow P) := by
  apply sharp_deficit_of_direct_dual_budget dual mass peak half capNonneg budget
  apply capBound.trans (one_add_mul_self_le_rpow_one_add _ dual.symm.lt.le)
  have kOne := one_le_cyclicConstant dual.lt
  have gain := mul_nonneg (div_nonneg (sub_nonneg.mpr kOne) (zero_le_one.trans kOne))
    (show 0≤1-2*u by linarith only [half])
  linarith only [gain]

theorem sharp_deficit_of_sorted_affine_dual_budget {p q slope : ℝ} {P : PairSignMatrix}
    (dual : p.HolderConjugate q) (mass : 0<endpointFourMass p P) (σ : Fin 4≃Fin 4)
    (order : Antitone (endpointNormalizedFourWeights p P ∘ σ))
    (half : (endpointNormalizedFourWeights p P ∘ σ) 0≤1/2)
    (slopeNonneg : 0≤slope) (slopeBound : slope≤q*((cyclicConstant p-1)/cyclicConstant p))
    (budget : ScalarBudget q (endpointNormalizedFourWeights p P ∘ σ)
      (1+slope*(1-2*(endpointNormalizedFourWeights p P ∘ σ) 0))) :
    0≤tripleDeficit p (cyclicConstant p) (pairOrbitRow P) := by
  have peak := order (Fin.zero_le (σ.symm 0))
  change endpointNormalizedFourWeights p P (σ (σ.symm 0))≤(endpointNormalizedFourWeights p P ∘ σ) 0 at peak
  rw [Equiv.apply_symm_apply] at peak
  have distance : 0≤1-2*(endpointNormalizedFourWeights p P ∘ σ) 0 := by linarith only [half]
  apply sharp_deficit_of_affine_dual_budget dual mass peak half
    (by linarith only [mul_nonneg slopeNonneg distance]) (scalarBudget_of_weight_permutation σ budget)
  have bound := mul_le_mul_of_nonneg_right slopeBound distance
  rw [mul_assoc] at bound
  exact add_le_add (le_refl 1) bound



end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.MiddlePrimal.BridgeCone.Peak

namespace HlawkaSchatten.MiddlePrimal.SlopeFrames
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

private theorem allowance {a q v g k s K : ℝ} (hv : q≤v) (hg : 0<g) (hk : 0<k)
    (ok : k≤K) (price : a*g≤v*(g-1)) (scaled : q*(k-g)=s*(v-q))
    (step : (13/10*g+(g-1))*k≤s) (cap : a+13/10*(v-q)≤q) :
    a+13/10*(v-q)≤q*((K-1)/K) := by
  have h : (a+13/10*(v-q))*k ≤ q*(k-1) := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [mul_le_mul_of_nonneg_right price hk.le,scaled,
       mul_le_mul_of_nonneg_right step (sub_nonneg.mpr hv)]
  rw [←mul_div_assoc,le_div_iff₀ (hk.trans_le ok)]
  linarith only [h,mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr ok)]

/-- One reciprocal-exponent chord controls all regular weight boxes. -/
theorem full {p : ℝ} (ha : 11/4≤p) (hb : p≤29/10) :
    19/1000+13/10*(11/7-p/(p-1)) ≤ p/(p-1)*((cyclicConstant p-1)/cyclicConstant p) := by
  let k := 4049/4000+(9/4)*(4/11-p⁻¹)
  have hp : 1<p := by linarith only [ha]
  have pos : 0<p := zero_lt_one.trans hp
  have lo := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11/4) ha
  have hi := one_div_le_one_div_of_le pos hb
  norm_num at lo hi
  have bound : k ≤ cyclicConstant p := by
    unfold k
    rcases le_total p (279/100) with h|h
    · have init := (affine_scalar_bandPeakUpper0 p ha h).2.1
      norm_num [affineFrameK] at init
      linarith only [init,lo]
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<279/100) h
    norm_num at e
    have lower := shifted_lower ha hb
    rw [one_div p] at lower
    linarith only [lower,e]
  obtain ⟨_,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<11/4) ha hb
  norm_num at qa qb
  apply allowance (g:=4049/4000) (k:=k) (s:=9/4*(7/11)) qb (by norm_num)
    (by unfold k;linarith only [lo]) bound (by norm_num)
  · unfold k
    field_simp [(sub_pos.mpr hp).ne']
    ring
  · unfold k
    linarith only [hi]
  linarith only [qa]

/-- A fresh tangent suffices for the two tight boxes above 57/20. -/
theorem upper {p : ℝ} (ha : 57/20≤p) (hb : p≤29/10) :
    8/125+13/10*(57/37-p/(p-1)) ≤ p/(p-1)*((cyclicConstant p-1)/cyclicConstant p) := by
  let k := 52181/50000+(63/25)*(20/57-p⁻¹)
  have hp : 1<p := by linarith only [ha]
  have pos : 0<p := zero_lt_one.trans hp
  have lo := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<57/20) ha
  have hi := one_div_le_one_div_of_le pos hb
  norm_num at lo hi
  have bound : k ≤ cyclicConstant p := by
    have init := (affine_scalar_bandPeakUpper3 p ha hb).2.1
    norm_num [affineFrameK] at init
    unfold k
    linarith only [init]
  obtain ⟨_,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<57/20) ha hb
  norm_num at qa qb
  apply allowance (g:=52181/50000) (k:=k) (s:=63/25*(37/57)) qb (by norm_num)
    (by unfold k;linarith only [lo]) bound (by norm_num)
  · unfold k
    field_simp [(sub_pos.mpr hp).ne']
    ring
  · unfold k
    linarith only [hi]
  linarith only [qa]

end HlawkaSchatten.MiddlePrimal.SlopeFrames
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem scalar285 (p : ℝ) (ha : (57/20:ℝ)≤p) (hb : p≤29/10) :
    (1:ℝ) < 52181/50000 ∧ (52181/50000:ℝ) < cyclicConstant p ∧
    0 < (913389/1000000:ℝ) ∧ (913389/1000000:ℝ) < 1 ∧
    scalarEnvelope p (913389/1000000) < cyclicConstant p ∧ (5441/8000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have e := affine_scalar_bandPeakUpper3 p ha hb
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<57/20) ha
  simp only [affineFrameK,affineScalarQ,zero_mul,add_zero,sub_zero] at e
  exact ⟨by norm_num,by linarith only [h,e.2.1],e.2.2⟩



private theorem anchor_power_bound_285 : (913389/1000000:ℝ)^(57/20:ℝ)≤24139/31250 := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num : 0≤(24139/31250:ℝ))
    (by norm_num : 0<(20:ℝ))).1
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤913389/1000000),
    show (57/20:ℝ)*20=57 by norm_num,
    ← show ((57:ℕ):ℝ)=(57:ℝ) by norm_num, Real.rpow_natCast,
    ← show ((20:ℕ):ℝ)=(20:ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem short_pair_mass_285_to_290_673 {p : ℝ} (ha : (57/20:ℝ)≤p) (hb : p≤29/10)
    (x y z : Fin 3→ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (mass : lpNorm p x+lpNorm p y+lpNorm p z=3)
    (cap : lpNorm p (x+y+z)≤3*(913389/1000000))
    (failure : hlawkaDeficit p (cyclicConstant p) x y z<0) :
    (673/1000:ℝ)<lpNorm p x+lpNorm p y := by
  by_contra! small
  have hp : 2<p := by linarith only [ha]
  have scalar := scalar285 p ha hb
  have strict := short_pair_quartic_of_total_power_cap_eighth hp (hb.trans (by norm_num))
    (by norm_num) ha hb (by norm_num) (by norm_num) anchor_power_bound_285
    (g:=21333/90625) (by norm_num) (by norm_num) (by norm_num) scalar.2.1.le
    (by norm_num : (673/1000:ℝ)<3/2) x y z hx hy mass small cap failure
  have power : p^2*(p-1)^3 ≤ (29/10:ℝ)^2*(19/10)^3 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith only [hp]) hb 2)
      (pow_le_pow_left₀ (by linarith only [hp]) (by linarith only [hb]) 3)
      (pow_nonneg (by linarith only [hp]) 3) (sq_nonneg _)
  have scale := mul_le_mul_of_nonneg_right power (by norm_num : 0≤(673/1000:ℝ)^4/256)
  norm_num at strict scale
  linarith only [strict,scale]

theorem row_cap_285_to_290_673_of_chart {p k A d : ℝ} (ha : (57/20:ℝ)≤p) (hb : p≤29/10)
    {X : Matrix3} {orders : Fin 3→Fin 3→Fin 3} {signs : Fin 3→Fin 3→Bool}
    (chart : OrderedChart p k A d X orders signs) (negative : tripleDeficit p (cyclicConstant p) X<0)
    (i : Fin 3) : lpNorm p (X i)≤(2327/3000:ℝ)*(∑ j, lpNorm p (X j)) := by
  have hp : 1<p := by linarith only [ha]
  have scalar := scalar285 p ha hb
  obtain ⟨_,_,hq₀,hq₁,env,_⟩ := scalar
  have hK := one_le_cyclicConstant hp
  have totalCap := total_cap_of_normalized_failure_stock hp hK hq₀ hq₁ env chart.raw.sum negative
  have cap : lpNorm p (X 0+X 1+X 2)≤3*(913389/1000000) := by simpa only [total_eq] using totalCap
  have bound := row_cap_from_pair_mass hp hK X chart.raw.sum cap negative
    (short_pair_mass_285_to_290_673 ha hb) i
  simpa only [show ((3-(673/1000:ℝ))/3)=(2327/3000:ℝ) by norm_num] using bound

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.Interval275

set_option autoImplicit false
set_option maxHeartbeats 1200000

private structure IntervalBounds (p : ℝ) (P : PairSignMatrix) : Prop where
  top : lpNorm p (pairOrbitTotal P) ≤ 972713/1000000 * (∑ i, lpNorm p (pairOrbitRow P i))
  cap : ∀ i, lpNorm p (pairOrbitRow P i) ≤ 1267/1500 * (∑ j, lpNorm p (pairOrbitRow P j))
  floor : ∀ i, 349/5000 * (∑ j, lpNorm p (pairOrbitRow P j)) -
      77/1250 * lpNorm p (pairOrbitTotal P) ≤ lpNorm p (pairOrbitRow P i)

private theorem ordered_bounds_0 {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : (11/4:ℝ) ≤ p) (hb : p ≤ 14/5)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) : IntervalBounds p P := by
  have scalar := affine_scalar_bandLower271Small11d4To14d5 p ha hb
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨k₀,kK,q₀,q₁,envelope,dom⟩ := scalar
  have fixed := orderedChart_for_certified_frame (by linarith only [ha]) (k₀.trans kK).le kK.le
    q₀ q₁ envelope (by norm_num : (0:ℝ)≤335329/500000) dom chart state.negative
  constructor
  · rw [←pairOrbit_total_eq,chart.raw.sum]
    linarith only [fixed.raw.total_cap]
  · intro j
    have cap := row_cap_271_to_285_of_chart 1 (p:=p)
      (by rw [show earlyPowerMassLower 1 = (11/4:ℚ) by decide +kernel]; norm_num; exact ha)
      (by rw [show earlyPowerMassUpper 1 = (14/5:ℚ) by decide +kernel]; norm_num; exact hb)
      chart state.negative j
    rw [show earlyPowerMassFloor 1 = (233/500:ℚ) by decide +kernel] at cap
    norm_num at cap
    refine cap.trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun j _ => lpNorm_nonneg _ _)
  · intro j
    have bound := stationaryLocalPairDeficitFloor_of_chart (a:=349/5000) (d:=77/1250)
      (c:=0) (q:=972713/1000000) (by linarith only [ha]) hb k₀ kK.le
      (by norm_num) q₁ le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by
        intro w hw σ hσ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hσ
        rcases hw with rfl|rfl <;> rcases hσ with rfl|rfl <;>
          norm_num [stationaryPairMargin,stationaryRowLoss])
      state fixed j
    simpa only [sub_zero,zero_mul,pairOrbit_total_eq] using bound

private theorem ordered_bounds_1 {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : (14/5:ℝ) ≤ p) (hb : p ≤ 57/20)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) : IntervalBounds p P := by
  have scalar := affine_scalar_bandLower271Small14d5To57d20 p ha hb
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨k₀,kK,q₀,q₁,envelope,dom⟩ := scalar
  have fixed := orderedChart_for_certified_frame (by linarith only [ha]) (k₀.trans kK).le kK.le
    q₀ q₁ envelope (by norm_num : (0:ℝ)≤675459/1000000) dom chart state.negative
  constructor
  · rw [←pairOrbit_total_eq,chart.raw.sum]
    linarith only [fixed.raw.total_cap]
  · intro j
    have cap := row_cap_271_to_285_of_chart 2 (p:=p)
      (by rw [show earlyPowerMassLower 2 = (14/5:ℚ) by decide +kernel]; norm_num; exact ha)
      (by rw [show earlyPowerMassUpper 2 = (57/20:ℚ) by decide +kernel]; norm_num; exact hb)
      chart state.negative j
    rw [show earlyPowerMassFloor 2 = (601/1000:ℚ) by decide +kernel] at cap
    norm_num at cap
    refine cap.trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun j _ => lpNorm_nonneg _ _)
  · intro j
    have bound := stationaryLocalPairDeficitFloor_of_chart (a:=349/5000) (d:=77/1250)
      (c:=0) (q:=235431/250000) (by linarith only [ha]) hb k₀ kK.le
      (by norm_num) q₁ le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by
        intro w hw σ hσ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hσ
        rcases hw with rfl|rfl <;> rcases hσ with rfl|rfl <;>
          norm_num [stationaryPairMargin,stationaryRowLoss])
      state fixed j
    simpa only [sub_zero,zero_mul,pairOrbit_total_eq] using bound

private theorem ordered_bounds_2 {p κ : ℝ} {P : PairSignMatrix}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : (57/20:ℝ) ≤ p) (hb : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) : IntervalBounds p P := by
  have scalar := scalar285 p ha hb
  obtain ⟨k₀,kK,q₀,q₁,envelope,dom⟩ := scalar
  have fixed := orderedChart_for_certified_frame (by linarith only [ha]) (k₀.trans kK).le kK.le
    q₀ q₁ envelope (by norm_num : (0:ℝ)≤5441/8000) dom chart state.negative
  constructor
  · rw [←pairOrbit_total_eq,chart.raw.sum]
    linarith only [fixed.raw.total_cap]
  · intro j
    have cap := row_cap_285_to_290_673_of_chart ha hb chart state.negative j
    refine cap.trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun j _ => lpNorm_nonneg _ _)
  · intro j
    have bound := stationaryLocalPairDeficitFloor_of_chart (a:=349/5000) (d:=77/1250)
      (c:=0) (q:=913389/1000000) (by linarith only [ha]) hb k₀ kK.le
      (by norm_num) q₁ le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by
        intro w hw σ hσ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hσ
        rcases hw with rfl|rfl <;> rcases hσ with rfl|rfl <;>
          norm_num [stationaryPairMargin,stationaryRowLoss])
      state fixed j
    simpa only [sub_zero,zero_mul,pairOrbit_total_eq] using bound
/-- The stationary row bound and the total/row caps give the same sorted
weight restrictions for every choice of signs and all order patterns. -/
theorem sorted_interval_bounds {p κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool}
    (ha : (11/4:ℝ) ≤ p) (hb : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    ∃ σ : Fin 4 ≃ Fin 4, let w := endpointNormalizedFourWeights p P ∘ σ
      let S := ∑ i, lpNorm p (pairOrbitRow P i)
      let T := lpNorm p (pairOrbitTotal P)
      0 < endpointFourMass p P ∧ Antitone w ∧ (∑ i,w i)=1 ∧
      w 0 = endpointNormalizedFourWeights p P 0 ∧ w 0=T/(T+S) ∧ 0 < T+S ∧
      w 0 ≤ 4931/10000 ∧ w 1 ≤ 229/500 ∧ 1/200 ≤ w 3 ∧
      349/5000 - 657/5000 * w 0 ≤ w 3 := by
  have bounds : IntervalBounds p P := by
    rcases le_total p (14/5) with first | later
    · exact ordered_bounds_0 ha first state chart
    rcases le_total p (57/20) with second | last
    · exact ordered_bounds_1 later second state chart
    exact ordered_bounds_2 last hb state chart
  let S := ∑ i, lpNorm p (pairOrbitRow P i)
  let T := lpNorm p (pairOrbitTotal P)
  let raw := endpointNormalizedFourWeights p P
  let σ : Equiv.Perm (Fin 4) := Fin.revPerm.trans (Tuple.sort raw)
  let w := raw ∘ σ
  have sm : S = 3 := chart.raw.sum
  have large : 1 ≤ T := by simpa only [T,pairOrbit_total_eq] using chart.raw.total_one
  have upper : T ≤ 972713/1000000 * S := bounds.top
  have pos : 0 < T+S := by linarith only [sm,large]
  have massEq : endpointFourMass p P = T+S := by
    unfold endpointFourMass endpointFourRows S
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    change lpNorm p (-pairOrbitTotal P)+lpNorm p (pairOrbitRow P 0)+
      lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)=_
    rw [lpNorm_neg]
    dsimp only [T]
    ring
  have mass : 0 < endpointFourMass p P := massEq.symm ▸ pos
  have head : raw 0 = T/(T+S) := by
    simp [raw,T,endpointNormalizedFourWeights,endpointFourRows,massEq]
  have reverse : Antitone (@Fin.rev 4) := fun _ _ h => Fin.rev_le_rev.mpr h
  have order : Antitone w := (Tuple.monotone_sort raw).comp_antitone reverse
  have rawSum : ∑ i,raw i=1 := by
    unfold raw endpointNormalizedFourWeights
    rw [←Finset.sum_div]
    exact div_self mass.ne'
  have sum : ∑ i,w i=1 := (Equiv.sum_comp σ raw).trans rawSum
  have hi : raw 0 ≤ 4931/10000 := by
    rw [head,div_le_iff₀ pos]
    linarith only [sm,upper]
  have row (i : Fin 3) :
      let v := lpNorm p (pairOrbitRow P i) / endpointFourMass p P
      v ≤ raw 0 ∧ v ≤ 229/500 ∧ 349/5000 - 657/5000 * raw 0 ≤ v := by
    have mx : lpNorm p (pairOrbitRow P i) ≤ T := by
      simpa only [T,pairOrbit_total_eq] using chart.raw.row_total i
    have cap : lpNorm p (pairOrbitRow P i) ≤ 1267/1500 * S := bounds.cap i
    have floor : 349/5000 * S - 77/1250 * T ≤ lpNorm p (pairOrbitRow P i) := bounds.floor i
    dsimp only
    rw [massEq,head]
    refine ⟨div_le_div_of_nonneg_right mx pos.le,?_,?_⟩
    · rw [div_le_iff₀ pos]
      linarith only [mx,cap,sm]
    · rw [le_div_iff₀ pos,sub_mul,mul_assoc,div_mul_cancel₀ _ pos.ne']
      linarith only [floor]
  have middle (i : Fin 4) (ne : i ≠ 0) :
      raw i ≤ raw 0 ∧ raw i ≤ 229/500 ∧ 349/5000 - 657/5000 * raw 0 ≤ raw i := by
    fin_cases i
    · exact (ne rfl).elim
    · exact row 0
    · exact row 1
    · exact row 2
  have top : w 0=raw 0 := by
    have first := order (Fin.zero_le (σ.symm 0))
    change raw (σ (σ.symm 0))≤w 0 at first
    rw [Equiv.apply_symm_apply] at first
    by_cases eq : σ 0=0
    · exact congrArg raw eq
    · exact le_antisymm (middle _ eq).1 first
  have second : w 1 ≤ 229/500 := by
    by_cases eq : σ 1=0
    · have ne : σ 0 ≠ 0 := fun e => (by decide : (0:Fin 4) ≠ 1) (σ.injective (e.trans eq.symm))
      exact (order (show (0:Fin 4) ≤ 1 by decide)).trans (middle _ ne).2.1
    · exact (middle _ eq).2.1
  have tail : 349/5000 - 657/5000 * raw 0 ≤ w 3 := by
    by_cases eq : σ 3=0
    · change _ ≤ raw (σ 3)
      rw [eq,head,le_div_iff₀ pos,sub_mul,mul_assoc,div_mul_cancel₀ _ pos.ne']
      linarith only [large,sm]
    · exact (middle _ eq).2.2
  exact ⟨σ,mass,order,sum,top,top.trans head,pos,top.trans_le hi,second,
    by linarith only [hi,tail],
    show 349/5000 - 657/5000 * w 0 ≤ w 3 from by rw [top]; exact tail⟩

end HlawkaSchatten.MiddlePrimal.Interval275
end


namespace HlawkaSchatten.MiddlePrimal.Interval275
private def Lap0Low : Fin 4 → ℚ := ![(43/100:ℚ), (0:ℚ), (0:ℚ), (1/200:ℚ)]
private def Lap0High : Fin 4 → ℚ := ![(4931/10000:ℚ), (229/500:ℚ), (1/2:ℚ), (3/100:ℚ)]
private def Cap1Low : Fin 4 → ℚ := ![(43/100:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
private def Cap1High : Fin 4 → ℚ := ![(4931/10000:ℚ), (18809/60000:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def Cap2Low : Fin 4 → ℚ := ![(43/100:ℚ), (18809/60000:ℚ), (0:ℚ), (3/100:ℚ)]
private def Cap2High : Fin 4 → ℚ := ![(4931/10000:ℚ), (229/500:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def HighLowL3Low : Fin 4 → ℚ := ![(8/25:ℚ), (0:ℚ), (0:ℚ), (1/50:ℚ)]
private def HighLowL3High : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
private def HighLowR6Low : Fin 4 → ℚ := ![(9/25:ℚ), (0:ℚ), (0:ℚ), (13/1000:ℚ)]
private def HighLowR6High : Fin 4 → ℚ := ![(43/100:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]
private def FrameRight7Low : Fin 4 → ℚ := ![(39/100:ℚ), (0:ℚ), (0:ℚ), (9/100:ℚ)]
private def FrameRight7High : Fin 4 → ℚ := ![(43/100:ℚ), (29/100:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def SecondL8Low : Fin 4 → ℚ := ![(8/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
private def SecondL8High : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def SecondR9Low : Fin 4 → ℚ := ![(9/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
private def SecondR9High : Fin 4 → ℚ := ![(43/100:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def CompactAll0Low : Fin 4 → ℚ := ![(8/25:ℚ), (0:ℚ), (0:ℚ), (9/100:ℚ)]
private def CompactAll0High : Fin 4 → ℚ := ![(39/100:ℚ), (29/100:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def Compacttop00Low : Fin 4 → ℚ := ![(8/25:ℚ), (0:ℚ), (0:ℚ), (9/100:ℚ)]
private def Compacttop00High : Fin 4 → ℚ := ![(17/50:ℚ), (29/100:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def Compacttop01Low : Fin 4 → ℚ := ![(17/50:ℚ), (0:ℚ), (0:ℚ), (9/100:ℚ)]
private def Compacttop01High : Fin 4 → ℚ := ![(39/100:ℚ), (29/100:ℚ), (1/2:ℚ), (1/4:ℚ)]
private def NarrowBaseLow : Fin 4 → ℚ := ![(29/100:ℚ), (0:ℚ), (0:ℚ), (1/50:ℚ)]
private def NarrowBaseHigh : Fin 4 → ℚ := ![(8/25:ℚ), (1/2:ℚ), (1/2:ℚ), (3/20:ℚ)]
private def NarrowCrownLow : Fin 4 → ℚ := ![(31/100:ℚ), (3/10:ℚ), (0:ℚ), (3/20:ℚ)]
private def NarrowCrownHigh : Fin 4 → ℚ := ![(8/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

/-- The thirteen sorted weight regions, including the two upper contact boxes. -/
structure Regions : Prop where
  Lap0 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (Lap0Low i:ℝ)) (fun i => (Lap0High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  Cap1 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (Cap1Low i:ℝ)) (fun i => (Cap1High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  Cap2 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (Cap2Low i:ℝ)) (fun i => (Cap2High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  HighLowL3 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (HighLowL3Low i:ℝ)) (fun i => (HighLowL3High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  HighLowR6 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (HighLowR6Low i:ℝ)) (fun i => (HighLowR6High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  FrameRight7 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (FrameRight7Low i:ℝ)) (fun i => (FrameRight7High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  SecondL8 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (SecondL8Low i:ℝ)) (fun i => (SecondL8High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  SecondR9 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (SecondR9Low i:ℝ)) (fun i => (SecondR9High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  CompactAll0 : ∀ {q : ℝ} (band : ((57/37:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (CompactAll0Low i:ℝ)) (fun i => (CompactAll0High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  Compacttop00 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((57/37:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (Compacttop00Low i:ℝ)) (fun i => (Compacttop00High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((8/125:ℝ)+13/10*(((57/37:ℚ):ℝ)-q))*(1-2*w 0))
  Compacttop01 : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((57/37:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (Compacttop01Low i:ℝ)) (fun i => (Compacttop01High i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((8/125:ℝ)+13/10*(((57/37:ℚ):ℝ)-q))*(1-2*w 0))
  NarrowBase : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (NarrowBaseLow i:ℝ)) (fun i => (NarrowBaseHigh i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))
  NarrowCrown : ∀ {q : ℝ} (band : ((29/19:ℚ):ℝ)≤q ∧ q≤((11/7:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (NarrowCrownLow i:ℝ)) (fun i => (NarrowCrownHigh i:ℝ)) ((1:ℚ):ℝ)),
    ScalarBudget q w (1+((19/1000:ℝ)+13/10*(((11/7:ℚ):ℝ)-q))*(1-2*w 0))

private theorem Lap_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (4931/10000:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (229/500:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/200:ℝ) ≤ w 3) (h3r : w 3 ≤ (3/100:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.Lap0 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((4931/10000:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((229/500:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/200:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((3/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem Cap1_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (4931/10000:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (18809/60000:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.Cap1 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((4931/10000:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((18809/60000:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem Cap2_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (4931/10000:ℝ))
    (h1l : (18809/60000:ℝ) ≤ w 1) (h1r : w 1 ≤ (229/500:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.Cap2 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((4931/10000:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((18809/60000:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((229/500:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem HighLowL_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.HighLowL3 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem HighLowR_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (13/1000:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.HighLowR6 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((13/1000:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem FrameRight_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (39/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.FrameRight7 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((39/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem SecondL_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.SecondL8 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem SecondR_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.SecondR9 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem CompactAll0_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (57/20:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (39/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((57/37:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.CompactAll0 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((39/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha (by linarith only [hb]))
  push_cast at result
  exact result

private theorem Compacttop00_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (57/20:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (17/50:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(57/20:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((57/37:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.Compacttop00 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((17/50:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=8/125+13/10*(57/37-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.upper ha hb)
  push_cast at result
  exact result

private theorem Compacttop01_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (57/20:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (17/50:ℝ) ≤ w 0) (h0r : w 0 ≤ (39/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(57/20:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((57/37:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.Compacttop01 band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((17/50:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((39/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=8/125+13/10*(57/37-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.upper ha hb)
  push_cast at result
  exact result

private theorem NarrowBase_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (29/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (8/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (3/20:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.NarrowBase band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((29/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((8/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((3/20:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem NarrowCrown_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (31/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (8/25:ℝ))
    (h1l : (3/10:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/20:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(11/4:ℝ)) ha hb
  have band : ((29/19:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((11/7:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have peak : w 0 ≤ 1/2 := by linarith only [h0r]
  have result := r.NarrowCrown band w (by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((31/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((8/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((3/10:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/20:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩)
  rw [same] at result order peak
  apply bad.not_ge
  apply sharp_deficit_of_sorted_affine_dual_budget dual mass σ order peak
    (slope:=19/1000+13/10*(11/7-p/(p-1))) (by norm_num at qb; linarith only [qb]) (SlopeFrames.full ha hb)
  push_cast at result
  exact result

private theorem Cap_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (4931/10000:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (229/500:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  rcases le_total (w 1) (18809/60000) with first | second
  · exact Cap1_exclude r ha hb bad σ mass w same order total h0l h0r h1l first h2l h2r h3l h3r
  · exact Cap2_exclude r ha hb bad σ mass w same order total h0l h0r second h1r h2l h2r h3l h3r

private theorem Compact_exclude (r : Regions) {p : ℝ} {P : PairSignMatrix} (ha : (11/4:ℝ) ≤ p) (hb : p ≤ (29/10:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (39/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  rcases le_total p (57/20) with early | late
  · exact CompactAll0_exclude r ha early bad σ mass w same order total h0l h0r h1l h1r h2l h2r h3l h3r
  rcases le_total (w 0) (17/50) with left | right
  · exact Compacttop00_exclude r late hb bad σ mass w same order total h0l left h1l h1r h2l h2r h3l h3r
  · exact Compacttop01_exclude r late hb bad σ mass w same order total right h0r h1l h1r h2l h2r h3l h3r

end HlawkaSchatten.MiddlePrimal.Interval275

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.Interval275

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All ordered failures have total at most 43/57 of the row sum.
The scalar budget uses the same two boxes regardless of sign pattern. -/
theorem high_peak_cap (r : Regions) {p κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool}
    (ha : (11/4:ℝ) ≤ p) (hb : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    lpNorm p (pairOrbitTotal P) ≤ 43/57 * (∑ i,lpNorm p (pairOrbitRow P i)) := by
  obtain ⟨σ,mass,order,total,_,head,pos,cap,second,tail,_⟩ := sorted_interval_bounds ha hb state chart
  let w := endpointNormalizedFourWeights p P ∘ σ
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have small : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have nonneg : 0 ≤ w 2 := by linarith only [tail,h32]
  have upper : w 2 ≤ 1/2 := by linarith only [h21,second]
  by_contra! large
  have low : 43/100 ≤ w 0 := by
    unfold w
    rw [head,le_div_iff₀ pos]
    linarith only [large]
  rcases le_total (w 3) (3/100) with h | h
  · exact Lap_exclude r ha hb state.negative σ mass w rfl order total
      low cap (nonneg.trans h21) second nonneg upper tail h
  · exact Cap_exclude r ha hb state.negative σ mass w rfl order total
      low cap (nonneg.trans h21) second nonneg upper h small


end HlawkaSchatten.MiddlePrimal.Interval275
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.Interval275

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A uniform estimate for every signed and unsigned chart.
The lower row bound improves with the total and controls the thin strip. -/
theorem medium_peak_cap (r : Regions) {p κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool}
    (ha : (11/4:ℝ) ≤ p) (hb : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) :
    lpNorm p (pairOrbitTotal P) ≤ 8/17 * (∑ i,lpNorm p (pairOrbitRow P i)) := by
  obtain ⟨σ,mass,order,total,_,head,pos,_,second,tail,floor⟩ := sorted_interval_bounds ha hb state chart
  let w := endpointNormalizedFourWeights p P ∘ σ
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have small : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have nonneg : 0 ≤ w 2 := by linarith only [tail,h32]
  have half : w 1 ≤ 1/2 := by linarith only [second]
  have upper : w 2 ≤ 1/2 := h21.trans half
  have cap : w 0 ≤ 43/100 := by
    unfold w
    rw [head,div_le_iff₀ pos]
    linarith only [high_peak_cap r ha hb state chart]
  by_contra! large
  have low : 8/25 ≤ w 0 := by
    unfold w
    rw [head,le_div_iff₀ pos]
    linarith only [large]
  rcases le_total (w 3) (9/100) with thin | thick
  · rcases le_total (w 0) (9/25) with left | right
    · have above : 1/50 ≤ w 3 := by linarith only [floor,left]
      exact HighLowL_exclude r ha hb state.negative σ mass w rfl order total
        low left (nonneg.trans h21) half nonneg upper above thin
    · have above : 13/1000 ≤ w 3 := by linarith only [floor,cap]
      exact HighLowR_exclude r ha hb state.negative σ mass w rfl order total
        right cap (nonneg.trans h21) half nonneg upper above thin
  rcases le_total (w 1) (29/100) with short | tall
  · rcases le_total (w 0) (39/100) with left | right
    · exact Compact_exclude r ha hb state.negative σ mass w rfl order total
        low left (nonneg.trans h21) short nonneg upper thick small
    · exact FrameRight_exclude r ha hb state.negative σ mass w rfl order total
        right cap (nonneg.trans h21) short nonneg upper thick small
  · rcases le_total (w 0) (9/25) with left | right
    · exact SecondL_exclude r ha hb state.negative σ mass w rfl order total
        low left tall half nonneg upper thick small
    · exact SecondR_exclude r ha hb state.negative σ mass w rfl order total
        right cap tall half nonneg upper thick small

end HlawkaSchatten.MiddlePrimal.Interval275
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.Interval275

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The remaining central region satisfies three cumulative bounds. -/
theorem shared_top_exclude (r : Regions) {p κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool}
    (ha : (11/4:ℝ) ≤ p) (hb : p ≤ 29/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s)
    {i k : Fin 3} (ne : i ≠ k) (eq : o i 0=o k 0) : False := by
  obtain ⟨σ,mass,order,total,top,head,pos,_,_,tail,floor⟩ := sorted_interval_bounds ha hb state chart
  let w := endpointNormalizedFourWeights p P ∘ σ
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have small : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have cap : w 0 ≤ 8/25 := by
    unfold w
    rw [head,div_le_iff₀ pos]
    linarith only [medium_peak_cap r ha hb state chart]
  have lo : (677/250:ℝ) ≤ p := by linarith only [ha]
  rcases le_total (w 0) (29/100) with tiny | away
  · have pair : w 0+w 1 ≤ 29/100 + 29/100 := by linarith only [tiny,h10]
    have min : 13/100 ≤ w 3 := by linarith only [tiny,h10,h21,sum]
    exact ordered_collision_271_excluded_of_majorant lo hb
      state chart ne eq σ order total top dominant271CoverPeak290 tiny pair min
  have nonneg : 0 ≤ w 2 := by linarith only [tail,h32]
  have half : w 1 ≤ 1/2 := by linarith only [cap,h10]
  have upper : w 2 ≤ 1/2 := h21.trans half
  rcases le_total (w 3) (3/20) with thin | thick
  · have min : 1/50 ≤ w 3 := by linarith only [cap,floor]
    exact NarrowBase_exclude r ha hb state.negative σ mass w rfl order total
      away cap (nonneg.trans h21) half nonneg upper min thin
  rcases le_total (w 0+w 1) (8/25+3/10) with short | tall
  · exact ordered_collision_271_excluded_of_majorant lo hb
      state chart ne eq σ order total top dominant271CoverCumulative62 cap short thick
  · have big : 31/100 ≤ w 0 := by linarith only [h10,tall]
    have second : 3/10 ≤ w 1 := by linarith only [cap,tall]
    exact NarrowCrown_exclude r ha hb state.negative σ mass w rfl order total
      big cap second half nonneg upper thick small

end HlawkaSchatten.MiddlePrimal.Interval275
end

namespace HlawkaSchatten.MiddlePrimal

/-- Every ordered failure has a bounded peak. A shared leading coordinate is
ruled out by sorted weights, while distinct leaders reduce to one half-square. -/
theorem sharp_275_to_290_of_regions (r : Interval275.Regions) :
    ∀ p ∈ Set.Icc (11/4:ℝ) (29/10),
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp
  obtain ⟨ha,hb⟩ := hp
  have above : Real.log 3 / Real.log (3/2) < p := activation_lt_271.trans_le (by linarith only [ha])
  by_contra fail
  obtain ⟨κ,P,o,s,state,chart,shared|large⟩ :=
    HlawkaSchatten.DiagonalCutoff4.failure_has_collision_or_large_total above hb fail
  · obtain ⟨i,k,ne,eq⟩ := shared
    exact Interval275.shared_top_exclude r ha hb state chart ne eq
  · exact (not_lt_of_ge (Interval275.medium_peak_cap r ha hb state chart)) large

end HlawkaSchatten.MiddlePrimal

end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

theorem real_three_275_to_290 :
    ∀ p : ℝ, 11/4 ≤ p → p ≤ 29/10 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p ha hb
  refine sharp_275_to_290_of_regions ?_ p ⟨ha,hb⟩
  exact ⟨@HlawkaPeakSlopeLap0.budget,
    @HlawkaPeakSlopeCap1.budget,
    @HlawkaPeakSlopeCap2.budget,
    @HlawkaPeakSlopeHighLowL3.budget,
    @HlawkaPeakSlopeHighLowR6.budget,
    @HlawkaPeakSlopeFrameRight7.budget,
    @HlawkaPeakSlopeSecondL8.budget,
    @HlawkaPeakSlopeSecondR9.budget,
    @HlawkaPeakSlopeCompactAll0.budget,
    @HlawkaPeakSlopeCompacttop00.budget,
    @HlawkaPeakSlopeCompacttop01.budget,
    @HlawkaPeakSlopeNarrowBase.budget,
    @HlawkaPeakSlopeNarrowCrown.budget⟩
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (11/4:ℝ) ≤ p →
    IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  rcases le_total p (29/10) with lo | hi
  · exact HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p
      ((by norm_num : (1:ℝ) < 11/4).trans_le hp) (_root_.real_three_275_to_290 p hp lo)
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_290 p hi

#print axioms solution
