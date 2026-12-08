-- Prove2me | solution 1 for MetricMinTest.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T11:56:38.259666+00:00
-- url     : https://prove2.me/submissions/5bf80faf-03d2-4ed4-a964-46699e2dc868

import Definitions.hex_78.hex_5a.Def_MetricMinTest_geomMetric
import Definitions.hex_82.hex_83.Def_MetricMinTest_corrPsi
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
set_option autoImplicit false

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem geom_profile_sqrt_form {b : ℕ} (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) :
    geomProfile b (1/2) γ t = γ/(Real.sqrt (b:ℝ))^t := by
  unfold geomProfile
  have B : (0:ℝ) ≤ (b:ℝ) := by positivity
  rw [Real.rpow_neg B,Real.rpow_mul B,←Real.sqrt_eq_rpow,Real.rpow_natCast,div_eq_mul_inv]

theorem critical_corrK_bound {b m s : ℕ} (hb : 2 ≤ b) (hs : s ≤ m) {γ : ℝ} (hγ : 0 < γ) :
    corrK b m (geomProfile b (1/2) γ) s ≤
      γ^2*(3+(1-1/(b:ℝ))*((m:ℝ)-s)) := by
  let r := Real.sqrt (b:ℝ)
  let g := geomProfile b (1/2) γ
  have hB : (2:ℝ) ≤ b := by exact_mod_cast hb
  have rp : 0 < r := Real.sqrt_pos.2 (by linarith)
  have R : r^2=(b:ℝ) := Real.sq_sqrt (by positivity)
  have r1 : 1 ≤ r := by
    by_contra hn
    have H := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (show 0≤1+r by positivity)
    nlinarith
  have G (t : ℕ) : g t = γ/r^t := geom_profile_sqrt_form hb γ t
  have RP (t : ℕ) : (b:ℝ)^t = (r^t)^2 := by rw [←R,←pow_mul,←pow_mul,mul_comm 2 t]
  have sq (t : ℕ) : (b:ℝ)^t*(g t)^2=γ^2 := by
    rw [RP,G]
    field_simp [show r^t ≠ 0 by positivity] <;> ring
  have next (t : ℕ) : (b:ℝ)^t*(g (t+1))^2 = γ^2/(b:ℝ) := by
    have H := sq (t+1)
    rw [pow_succ] at H
    symm
    apply (div_eq_iff (show (b:ℝ) ≠ 0 by positivity)).2
    simpa only [mul_assoc,mul_left_comm,mul_comm] using H.symm
  have outer : (∑ t ∈ Finset.Ico s m, (b:ℝ)^t*(g t^2-g (t+1)^2)) =
      ((m:ℝ)-s)*(γ^2*(1-1/(b:ℝ))) := by
    calc
      _ = ∑ _t ∈ Finset.Ico s m, γ^2*(1-1/(b:ℝ)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_sub,sq,next]
        ring
      _ = _ := by simp [Nat.card_Ico,Nat.cast_sub hs,nsmul_eq_mul]
  have step (t : ℕ) : (b:ℝ)^t*(g t-g (t+1)) = γ*(r^t*(1-1/r)) := by
    rw [RP,G,G,pow_succ]
    field_simp [rp.ne',show r^t ≠ 0 by positivity] <;> ring
  have telescope (k : ℕ) : (∑ t ∈ Finset.range k, r^t*(1-1/r)) = (r^k-1)/r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      field_simp [rp.ne'] <;> ring
  have inn : (∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) = γ*((r^s-1)/r) := by
    simp_rw [step]
    rw [←Finset.mul_sum,telescope]
  have inner : 2*g s*(∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) ≤ 2*γ^2 := by
    rw [inn,G]
    have H : (r^s-1)/r ≤ r^s := by
      apply (div_le_iff₀ rp).2
      have hk := mul_le_mul_of_nonneg_left r1 (show 0 ≤ r^s by positivity)
      linarith
    calc
      _ ≤ (2*(γ/r^s))*(γ*r^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hγ.le) (by positivity)
      _ = _ := by field_simp [show r^s ≠ 0 by positivity] <;> ring
  change (b:ℝ)^m*g m^2+_+_ ≤ _
  rw [sq,outer]
  linarith [inner]

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem cert_workload_diagonal_bounds {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (diag : ∀ i, d i i = 0) :
    0 ≤ certWorkload d γ ∧ certWorkload d γ ≤ (Fintype.card ι:ℝ)/γ^2 := by
  classical
  unfold certWorkload
  let S : Set ℝ := {C | ∃ y : ι×ι → ℝ, (∀ p, 0≤y p) ∧
    (∑ p ∈ Finset.univ.filter (fun p : ι×ι => d p.1 p.2 < γ), y p*((γ-d p.1 p.2)^2)⁻¹)=C ∧
    ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι×ι => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p}
  let N := (Fintype.card ι:ℝ)/γ^2
  have Hnon : ∀ a ∈ S, 0 ≤ a := by
    rintro a ⟨y,hy,hy',_⟩
    rw [←hy']
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hy p) (by positivity)
  have HB : BddBelow S := ⟨0,Hnon⟩
  have Hup : N ∈ S := by
    let y (p : ι×ι) : ℝ := if p.1=p.2 then 1 else 0
    have H (p : ι×ι) : 0 ≤ y p := by unfold y; split <;> norm_num
    refine ⟨y,H,?_,?_⟩
    · rw [Finset.sum_filter,Fintype.sum_prod_type]
      calc
        _ = ∑ _i : ι, (γ^2)⁻¹ := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = (if d i i < γ then y (i,i)*((γ-d i i)^2)⁻¹ else 0) := by
              apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
              intro j _ hj
              simp [y,Ne.symm hj]
            _ = _ := by simp [y,diag,hγ]
        _ = N := by simp [N,nsmul_eq_mul,div_eq_mul_inv]
    · intro i
      have E : (i,i) ∈ Finset.univ.filter (fun p : ι×ι => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) := by simp [diag,hγ]
      have T := Finset.single_le_sum (f := y) (fun p _ => H p) E
      simpa [y] using T
  exact ⟨le_csInf ⟨N,Hup⟩ Hnon,csInf_le HB Hup⟩

theorem geom_cert_bounds {b m : ℕ} (γ : ℝ) (hγ : 0 < γ) :
    0 ≤ certWorkload (geomMetric b m (1/2) γ) γ ∧
      certWorkload (geomMetric b m (1/2) γ) γ ≤ (b:ℝ)^m/γ^2 := by
  have H := cert_workload_diagonal_bounds (geomMetric b m (1/2) γ) γ hγ (by
    intro x; simp [geomMetric,gapMetric,lev])
  simpa [Fintype.card_pi] using H

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem levCount_succ_exact (b t : ℕ) : levCount b (t+1) = (b:ℝ)^(t+1)-(b:ℝ)^t := by
  simp [levCount]

theorem levCount_nonneg {b : ℕ} (hb : 1 ≤ b) (t : ℕ) : 0 ≤ levCount b t := by
  cases t with
  | zero => simp [levCount]
  | succ k =>
    rw [levCount_succ_exact,pow_succ]
    have B : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact sub_nonneg.mpr (le_mul_of_one_le_right (by positivity) B)

theorem sum_levCount (b n : ℕ) :
    (∑ s ∈ Finset.range (n+1), levCount b s) = (b:ℝ)^n := by
  induction n with
  | zero => simp [levCount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,levCount_succ_exact]
    ring

noncomputable def normalizedLevels (b n : ℕ) (z : ℝ) : ℝ :=
  (∑ s ∈ Finset.range (n+1), levCount b s*z^(n-s))/(b:ℝ)^n

theorem normalizedLevels_step {b : ℕ} (hb : 0 < b) (n : ℕ) (z : ℝ) :
    normalizedLevels b (n+1) z = z/(b:ℝ)*normalizedLevels b n z + (1-1/(b:ℝ)) := by
  unfold normalizedLevels
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,levCount_succ_exact]
  have E : ∑ s ∈ Finset.range (n+1), levCount b s*z^(n+1-s) =
      z*(∑ s ∈ Finset.range (n+1), levCount b s*z^(n-s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have H := Finset.mem_range.mp hs
    rw [show n+1-s=(n-s)+1 by omega,pow_succ]
    ring
  rw [E,pow_succ]
  have H : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [H,pow_ne_zero n H] <;> ring

theorem normalizedLevels_cap {b : ℕ} (hb : 2 ≤ b) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 120/119) (n : ℕ) :
    normalizedLevels b n z ≤ 119/118 := by
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have Bp : (0:ℝ) < b := by linarith
  induction n with
  | zero => simp [normalizedLevels,levCount]; norm_num
  | succ n ih =>
    rw [normalizedLevels_step (by omega : 0<b)]
    calc
      _ ≤ z/(b:ℝ)*(119/118) + (1-1/(b:ℝ)) := by gcongr
      _ ≤ _ := by
        have G : z*(119/118) - 1 ≤ 2/118 := by linarith
        have D : (z*(119/118)-1)/(b:ℝ) ≤ 1/118 := by
          apply (div_le_iff₀ Bp).2
          linarith
        have E : z/(b:ℝ)*(119/118) + (1-1/(b:ℝ)) =
            1+(z*(119/118)-1)/(b:ℝ) := by ring
        rw [E]
        linarith

theorem exp_le_inverse_one_sub {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Real.exp x ≤ 1/(1-x) := by
  refine (Real.exp_le_two_add_div_two_sub hx (by linarith)).trans ?_
  apply (div_le_div_iff₀ (by linarith : 0<2-x) (by linarith : 0<1-x)).2
  nlinarith [sq_nonneg x]

/-- A direct numerical margin for the exact correlation-profile condition. -/
theorem critical_corrPsi_le {b m : ℕ} (hb : 2 ≤ b) {γ u : ℝ} (hγ : 0 < γ)
    (hu : 0 ≤ u) (hv : u*γ^2 ≤ 1/120) :
    corrPsi b m (geomProfile b (1/2) γ) u ≤ 2/9 := by
  let v := u*γ^2
  let A := 1-1/(b:ℝ)
  let z := Real.exp (v*A)
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have Bp : (0:ℝ) < b := by linarith
  have A0 : 0 ≤ A := by dsimp [A]; exact sub_nonneg.mpr ((div_le_iff₀ Bp).2 (by linarith))
  have A1 : A ≤ 1 := by dsimp [A]; exact sub_le_self _ (by positivity)
  have v0 : 0 ≤ v := by dsimp [v]; positivity
  have VA : v*A ≤ 1/120 := (mul_le_of_le_one_right v0 A1).trans hv
  have zbd : z ≤ 120/119 := by
    refine (exp_le_inverse_one_sub (mul_nonneg v0 A0) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-v*A)).2
    linarith
  have Ebd : Real.exp (6*v) ≤ 20/19 := by
    have G : 6*v ≤ 1/20 := by change v ≤ 1/120 at hv; linarith
    refine (exp_le_inverse_one_sub (by positivity) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-6*v)).2
    linarith
  let K := corrK b m (geomProfile b (1/2) γ)
  have term (s : ℕ) (hs : s ≤ m) : Real.exp (u*K s) ≤ Real.exp (6*v)*z^(m-s) := by
    dsimp [z]
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,Nat.cast_sub hs]
    have H := mul_le_mul_of_nonneg_left (critical_corrK_bound hb hs hγ) hu
    dsimp [K,v,A]
    linarith
  have H : (∑ s ∈ Finset.range (m+1), levCount b s * Real.exp (u*K s)) ≤
      Real.exp (6*v)*(∑ s ∈ Finset.range (m+1), levCount b s*z^(m-s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have G := mul_le_mul_of_nonneg_left (term s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)))
      (levCount_nonneg (b := b) (by omega) s)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using G
  have W : 0 < (b:ℝ)^m := by positivity
  have HM : normalizedLevels b m z ≤ 119/118 := normalizedLevels_cap hb (Real.exp_nonneg _) zbd m
  have O : corrPsi b m (geomProfile b (1/2) γ) u + 1 =
      (∑ s ∈ Finset.range (m+1), levCount b s * Real.exp (u*K s))/(b:ℝ)^m := by
    unfold corrPsi
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,sum_levCount]
    field_simp [W.ne'] <;> ring
  have X : corrPsi b m (geomProfile b (1/2) γ) u + 1 ≤ (20/19)*(119/118) := by
    rw [O]
    calc
      _ ≤ (Real.exp (6*v)*(∑ s ∈ Finset.range (m+1), levCount b s*z^(m-s)))/(b:ℝ)^m :=
        div_le_div_of_nonneg_right H W.le
      _ = Real.exp (6*v)*normalizedLevels b m z := by rw [normalizedLevels,←mul_div_assoc]
      _ ≤ (20/19)*(119/118) := by
        calc
          _ ≤ Real.exp (6*v)*(119/118) := mul_le_mul_of_nonneg_left HM (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right Ebd (by positivity)
  linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
open MetricMinTest

theorem solution (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    (∀ s : ℕ, s ≤ m →
      corrK b m (geomProfile b (1 / 2) γ) s ≤ γ ^ 2 * (6 + (1 - 1 / (b : ℝ)) * ((m : ℝ) - s))) ∧
    corrPsi b m (geomProfile b (1 / 2) γ)
      (2 * (1 - γ ^ 2)⁻¹ * (certWorkload (geomMetric b m (1 / 2) γ) γ / 256) / (b : ℝ) ^ m)
        ≤ 2 / 9 := by
  constructor
  · intro s hs
    apply (critical_corrK_bound hb hs hγ.1).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith
  · let F := certWorkload (geomMetric b m (1/2) γ) γ
    let D := 1-γ^2
    let B := (b:ℝ)^m
    let u := 2*D⁻¹*(F/256)/B
    have Hpos : 0 < γ := hγ.1
    have hhi : γ ≤ 1/4 := hγ.2
    have Bp : 0 < B := by
      have HB : (2:ℝ) ≤ b := by exact_mod_cast hb
      dsimp [B]
      positivity
    have H := geom_cert_bounds (b := b) (m := m) γ Hpos
    have F0 : 0 ≤ F := H.1
    have FU : F ≤ B/γ^2 := H.2
    have Dlo : 15/16 ≤ D := by
      dsimp [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0≤γ+1/4 by positivity)]
    have Dp : 0 < D := by linarith
    have DI : D⁻¹ ≤ 16/15 := by
      rw [←one_div]
      apply (div_le_iff₀ Dp).2
      linarith
    have Q : F*γ^2/(256*B) ≤ 1/256 := by
      apply (div_le_iff₀ (by positivity : 0<256*B)).2
      have X := (le_div_iff₀ (sq_pos_of_pos Hpos)).1 FU
      linarith
    have hu : 0 ≤ u := by unfold u; positivity
    have hU : u*γ^2 ≤ 1/120 := by
      calc
        _ = (2*D⁻¹)*(F*γ^2/(256*B)) := by unfold u; ring
        _ ≤ (2*D⁻¹)*(1/256) := mul_le_mul_of_nonneg_left Q (by positivity)
        _ ≤ (2*(16/15))*(1/256) := by gcongr
        _ = _ := by norm_num
    exact critical_corrPsi_le hb Hpos hu hU

end
