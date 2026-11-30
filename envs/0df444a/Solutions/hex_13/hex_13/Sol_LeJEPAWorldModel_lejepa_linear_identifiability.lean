-- Prove2me | solution 1 for LeJEPAWorldModel.lejepa_linear_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:57:05.895406+00:00
-- url     : https://prove2.me/submissions/658d23fc-6dfb-4a0b-9fda-aee7bf8f913a

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (N : ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : (Fin N → ℝ) → Fin N → ℝ) (hmeas : Measurable h)
    (hlaw : (stdGaussian N).map h = stdGaussian N) :
    2 * (1 - ρ) * N ≤ alignLoss N ρ h ∧
    (alignLoss N ρ h = 2 * (1 - ρ) * N ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ᵐ z ∂stdGaussian N, h z = Q.mulVec z) ∧
    (alignLoss N ρ h = 2 * (1 - ρ) * N →
      (ouPairLaw N ρ).map (fun p => (h p.1, h p.2)) = ouPairLaw N ρ) := by
  have hp : MeasurePreserving h (stdGaussian N) (stdGaussian N) := ⟨hmeas, hlaw⟩
  have centered (i : Fin N) : ∫ z, h z i ∂stdGaussian N = 0 := by
    calc
      _ = ∫ z, z i ∂(stdGaussian N).map h := (integral_map hmeas.aemeasurable
        (Measurable.aestronglyMeasurable (measurable_pi_apply i))).symm
      _ = 0 := by rw [hlaw]; simp [stdGaussian, integral_eval]
  have varianceOne (i : Fin N) : ∫ z, h z i ^ 2 ∂stdGaussian N = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
    calc
      _ = ∫ z, z i ^ 2 ∂(stdGaussian N).map h :=
        (integral_map hmeas.aemeasurable (((measurable_pi_apply i).pow_const 2).aestronglyMeasurable)).symm
      _ = _ := by rw [hlaw]; exact (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1) (f := fun x : ℝ => x^2)
                    (by fun_prop)).trans hv
  let μ := gaussianReal 0 1
  let γ := stdGaussian N
  let s := Real.sqrt (1 - ρ^2)
  let T (p : (Fin N → ℝ) × (Fin N → ℝ)) := (p.1, ρ • p.1 + s • p.2)
  have mT : Measurable T := by dsimp [T]; fun_prop
  have hT : MeasurePreserving T (γ.prod γ) (ouPairLaw N ρ) := ⟨mT, rfl⟩
  letI : IsProbabilityMeasure γ := by dsimp [γ, stdGaussian]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have fstLaw : MeasurePreserving Prod.fst (ouPairLaw N ρ) γ := by
    refine ⟨measurable_fst, ?_⟩
    rw [← hT.map_eq, Measure.map_map measurable_fst mT]
    change (γ.prod γ).map Prod.fst = γ
    simp
  let g (p : ℝ × ℝ) := ρ*p.1+s*p.2
  have scalarLaw : (μ.prod μ).map g = μ := by
    have ind := indepFun_prod (μ := μ) (ν := μ)
      (X := fun x : ℝ => ρ*x) (Y := fun y : ℝ => s*y) (by fun_prop) (by fun_prop)
    have cL (c : ℝ) : (μ.prod μ).map (fun p => c*p.1) =
        gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
      rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_fst]
      simp [μ, gaussianReal_map_const_mul]
    have cR (c : ℝ) : (μ.prod μ).map (fun p => c*p.2) =
        gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
      rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_snd]
      simp [μ, gaussianReal_map_const_mul]
    have eq := gaussianReal_add_gaussianReal_of_indepFun ind (cL ρ) (cR s)
    have vs : NNReal.mk (ρ^2) (sq_nonneg ρ) + NNReal.mk (s^2) (sq_nonneg s) = 1 := by
      ext
      change ρ^2+s^2=1
      rw [show s^2 = 1-ρ^2 by exact Real.sq_sqrt (by nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)])]
      ring
    simpa only [μ, g, Pi.add_def, vs, zero_add] using eq
  have sndLaw : MeasurePreserving Prod.snd (ouPairLaw N ρ) γ := by
    refine ⟨measurable_snd, ?_⟩
    rw [← hT.map_eq, Measure.map_map measurable_snd mT]
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
    change (Measure.map (Prod.snd ∘ T) ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ)))) = γ
    rw [← mp.map_eq, Measure.map_map (measurable_snd.comp mT) mp.measurable]
    change (Measure.pi (fun _ : Fin N => μ.prod μ)).map (fun x i => g (x i)) = γ
    rw [Measure.pi_map_pi (f := fun _ => g) (by intro i; dsimp [g]; fun_prop)]
    simp only [scalarLaw]
    rfl
  have coord (i : Fin N) : MemLp (fun z => h z i) 2 γ := by
    have eval : MemLp (fun z : Fin N → ℝ => z i) 2 γ :=
      (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
    exact eval.comp_measurePreserving hp
  let ν := ouPairLaw N ρ
  let corr (i : Fin N) := ∫ p, h p.2 i * h p.1 i ∂ν
  have loss : alignLoss N ρ h = 2*(N : ℝ) - 2*∑ i, corr i := by
    have pull (i : Fin N) (u : ((Fin N → ℝ) × (Fin N → ℝ)) → Fin N → ℝ)
        (hu : MeasurePreserving u ν γ) :
        ∫ p, (h (u p) i)^2 ∂ν = 1 := by
      calc
        _ = ∫ z, (h z i)^2 ∂ν.map u :=
          (integral_map hu.measurable.aemeasurable
            ((((measurable_pi_apply i).comp hmeas).pow_const 2).aestronglyMeasurable)).symm
        _ = 1 := by rw [hu.map_eq]; exact varianceOne i
    have row (i : Fin N) : ∫ p, (h p.2 i - h p.1 i)^2 ∂ν = 2-2*corr i := by
      have l := (coord i).comp_measurePreserving fstLaw
      have r := (coord i).comp_measurePreserving sndLaw
      have expand (p : (Fin N → ℝ) × (Fin N → ℝ)) :
          (h p.2 i-h p.1 i)^2 = (h p.2 i)^2+(h p.1 i)^2-2*(h p.2 i*h p.1 i) := by ring
      simp_rw [expand]
      rw [integral_sub (μ := ν) (f := fun p => (h p.2 i)^2 + (h p.1 i)^2) (g := fun p => 2*(h p.2 i*h p.1 i))
        (r.integrable_sq.add l.integrable_sq) ((r.integrable_mul l).const_mul _),
        integral_add (μ := ν) (f := fun p => (h p.2 i)^2) (g := fun p => (h p.1 i)^2)
          r.integrable_sq l.integrable_sq, integral_const_mul, pull i _ sndLaw, pull i _ fstLaw]
      dsimp only [corr]
      ring
    change (∫ p, ∑ i, (h p.2 i-h p.1 i)^2 ∂ν) = _
    rw [integral_finsetSum (μ := ν) (f := fun i p => (h p.2 i-h p.1 i)^2) Finset.univ
      (fun i _ => (((coord i).comp_measurePreserving sndLaw).sub
        ((coord i).comp_measurePreserving fstLaw)).integrable_sq)]
    simp_rw [row, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring
  have scalarRigidity (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) (hmean : ∫ z, f z ∂stdGaussian N = 0)
    (hvar : ∫ z, f z ^ 2 ∂stdGaussian N = 1) :
    ∫ p, f p.2 * f p.1 ∂ouPairLaw N ρ ≤ ρ ∧
    (∫ p, f p.2 * f p.1 ∂ouPairLaw N ρ = ρ ↔
      ∃ q : Fin N → ℝ, ∀ᵐ z ∂stdGaussian N, f z = ∑ j, q j * z j) := by
    have hf2 : MemLp f 2 (stdGaussian N) := by
      apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      by_contra hn
      rw [integral_undef hn] at hvar
      norm_num at hvar
    have gap (d : ℕ) (hd : 2 ≤ d) : ρ^d < ρ := by
      calc
        ρ^d ≤ ρ^2 := pow_le_pow_of_le_one hρ0.le hρ1.le hd
        _ < ρ := by nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)]
    let μ := gaussianReal 0 1
    let γ := stdGaussian N
    let s := Real.sqrt (1 - ρ^2)
    let T (p : (Fin N → ℝ) × (Fin N → ℝ)) := (p.1, ρ • p.1 + s • p.2)
    have mT : Measurable T := by dsimp [T]; fun_prop
    have hT : MeasurePreserving T (γ.prod γ) (ouPairLaw N ρ) := ⟨mT, rfl⟩
    letI : IsProbabilityMeasure γ := by dsimp [γ, stdGaussian]; infer_instance
    letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    have fstLaw : MeasurePreserving Prod.fst (ouPairLaw N ρ) γ := by
      refine ⟨measurable_fst, ?_⟩
      rw [← hT.map_eq, Measure.map_map measurable_fst mT]
      change (γ.prod γ).map Prod.fst = γ
      simp
    let g (p : ℝ × ℝ) := ρ*p.1+s*p.2
    have scalarLaw : (μ.prod μ).map g = μ := by
      have ind := indepFun_prod (μ := μ) (ν := μ)
        (X := fun x : ℝ => ρ*x) (Y := fun y : ℝ => s*y) (by fun_prop) (by fun_prop)
      have cL (c : ℝ) : (μ.prod μ).map (fun p => c*p.1) =
          gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
        rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_fst]
        simp [μ, gaussianReal_map_const_mul]
      have cR (c : ℝ) : (μ.prod μ).map (fun p => c*p.2) =
          gaussianReal 0 (NNReal.mk (c^2) (sq_nonneg c)) := by
        rw [← Function.comp_def, ← Measure.map_map (by fun_prop) measurable_snd]
        simp [μ, gaussianReal_map_const_mul]
      have eq := gaussianReal_add_gaussianReal_of_indepFun ind (cL ρ) (cR s)
      have vs : NNReal.mk (ρ^2) (sq_nonneg ρ) + NNReal.mk (s^2) (sq_nonneg s) = 1 := by
        ext
        change ρ^2+s^2=1
        rw [show s^2 = 1-ρ^2 by exact Real.sq_sqrt (by nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)])]
        ring
      simpa only [μ, g, Pi.add_def, vs, zero_add] using eq
    have sndLaw : MeasurePreserving Prod.snd (ouPairLaw N ρ) γ := by
      refine ⟨measurable_snd, ?_⟩
      rw [← hT.map_eq, Measure.map_map measurable_snd mT]
      have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
      change (Measure.map (Prod.snd ∘ T) ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ)))) = γ
      rw [← mp.map_eq, Measure.map_map (measurable_snd.comp mT) mp.measurable]
      change (Measure.pi (fun _ : Fin N => μ.prod μ)).map (fun x i => g (x i)) = γ
      rw [Measure.pi_map_pi (f := fun _ => g) (by intro i; dsimp [g]; fun_prop)]
      simp only [scalarLaw]
      rfl
    have linearEquality (q : Fin N → ℝ) (hq : ∀ᵐ z ∂γ, f z = ∑ i, q i*z i) :
        ∫ p, f p.2*f p.1 ∂ouPairLaw N ρ = ρ := by
      let l (z : Fin N → ℝ) := ∑ i, q i*z i
      have e : f =ᵐ[γ] l := hq
      have l2 : MemLp l 2 γ := hf2.ae_eq e
      have mean : ∫ z, l z ∂γ = 0 := (integral_congr_ae e.symm).trans hmean
      have var : ∫ z, l z ^ 2 ∂γ = 1 := (integral_congr_ae (e.symm.pow_const 2)).trans hvar
      have eqPair : ∫ p, f p.2*f p.1 ∂ouPairLaw N ρ = ∫ p, l p.2*l p.1 ∂ouPairLaw N ρ :=
        integral_congr_ae ((sndLaw.quasiMeasurePreserving.ae_eq_comp e).mul
          (fstLaw.quasiMeasurePreserving.ae_eq_comp e))
      rw [eqPair, ← hT.map_eq, integral_map mT.aemeasurable (by dsimp [l]; fun_prop)]
      have expand (p : (Fin N → ℝ) × (Fin N → ℝ)) :
          l (T p).2*l (T p).1 = ρ*(l p.1)^2 + s*(l p.1*l p.2) := by
        have split : l (T p).2 = ρ*l p.1+s*l p.2 := by
          dsimp [l, T]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [split]
        change (ρ*l p.1+s*l p.2)*l p.1 = _
        ring
      simp_rw [expand]
      have fst2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => (l p.1)^2) (γ.prod γ) :=
        (l2.comp_fst γ).integrable_sq
      have mix : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => l p.1 * l p.2) (γ.prod γ) :=
        (l2.comp_fst γ).integrable_mul (l2.comp_snd γ)
      rw [integral_add (fst2.const_mul ρ) (mix.const_mul s), integral_const_mul,
        integral_const_mul, integral_prod_mul, mean, mul_zero, mul_zero, add_zero]
      have pull : ∫ p : (Fin N → ℝ) × (Fin N → ℝ), (l p.1)^2 ∂γ.prod γ = ∫ z, (l z)^2 ∂γ := by
        rw [← integral_map measurable_fst.aemeasurable (f := fun z => (l z)^2) (by apply Continuous.aestronglyMeasurable; dsimp [l]; fun_prop)]
        simp
      rw [pull, var, mul_one]
    have projExp (L : StrongDual ℝ (Fin N → ℝ)) (t : ℝ) :
        Integrable (fun z => Real.exp (t * L z)) γ := by
      let b := Pi.basisFun ℝ (Fin N)
      have decomp (z : Fin N → ℝ) : t * L z = ∑ i, (t * L (b i)) * z i := by
        have eq := congrArg L (b.sum_repr z)
        simp only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] at eq
        rw [← eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      have h := Integrable.fintype_prod (μ := fun _ : Fin N => μ)
        (fun i => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * L (b i)))
      apply h.congr
      filter_upwards with z
      rw [decomp z, Real.exp_sum]
    have tiltExp (g : (Fin N → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
        (hg2 : MemLp g 2 γ) (L : StrongDual ℝ (Fin N → ℝ)) :
        integrableExpSet L (γ.withDensity (fun x => ENNReal.ofReal (g x))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      change Integrable (fun x => Real.exp (t * L x)) _
      rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)]
      refine hg2.integrable_mul (show MemLp (fun x => Real.exp (t * L x)) 2 γ from ?_)
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      convert projExp L (2*t) using 1
      congr 1
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    have momentDetermines (ν κ : Measure (Fin N → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure κ]
        (hn : ν = 0 ↔ κ = 0)
        (hν : ∀ L : StrongDual ℝ (Fin N → ℝ), integrableExpSet L ν = Set.univ)
        (hκ : ∀ L : StrongDual ℝ (Fin N → ℝ), integrableExpSet L κ = Set.univ)
        (hm : ∀ (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ),
          ∫ x, (L x)^n ∂ν = ∫ x, (L x)^n ∂κ) : ν = κ := by
      apply Measure.ext_of_charFunDual
      funext L
      have h1 (t : ℝ) : t ∈ interior (integrableExpSet L ν) := by simp [hν]
      have h2 (t : ℝ) : t ∈ interior (integrableExpSet L κ) := by simp [hκ]
      have a := (hasFPowerSeriesAt_mgf (h1 0)).eventually_hasSum_sub
      have b := (hasFPowerSeriesAt_mgf (h2 0)).eventually_hasSum_sub
      simp only [zero_mul, Real.exp_zero, mul_one, hm] at a
      simp only [zero_mul, Real.exp_zero, mul_one] at b
      have near : mgf L ν =ᶠ[𝓝 0] mgf L κ := by
        filter_upwards [a,b] with t ht ht' using ht.unique ht'
      have same := AnalyticOnNhd.eq_of_eventuallyEq
        (𝕜 := ℝ) (fun t _ => analyticAt_mgf (h1 t))
        (fun t _ => analyticAt_mgf (h2 t)) near
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
        ← complexMGF_mul_I L.continuous.measurable.aemeasurable,
        ← complexMGF_mul_I L.continuous.measurable.aemeasurable]
      exact eqOn_complexMGF_of_mgf' same hn (h1 _)
    have projPower (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
        MemLp (fun x => L x ^ n) 2 γ := by
      have ex : integrableExpSet L γ = Set.univ := Set.eq_univ_of_forall (projExp L)
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      simp_rw [← pow_mul]
      exact integrable_pow_of_mem_interior_integrableExpSet (by simp [ex]) _
    have annihilator (u : (Fin N → ℝ) → ℝ) (mu : Measurable u) (u2 : MemLp u 2 γ)
        (orth : ∀ (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ), ∫ z, u z * L z ^ n ∂γ = 0) :
        ∀ᵐ z ∂γ, u z = 0 := by
      let a := fun x => max (u x) 0
      let b := fun x => max (-u x) 0
      let ν := γ.withDensity (fun x => ENNReal.ofReal (a x))
      let κ := γ.withDensity (fun x => ENNReal.ofReal (b x))
      have a0 (x) : 0 ≤ a x := le_max_right _ _
      have b0 (x) : 0 ≤ b x := le_max_right _ _
      have ma : Measurable a := mu.max measurable_const
      have mb : Measurable b := mu.neg.max measurable_const
      letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
        (u2.pos_part.integrable (by norm_num)).2
      letI : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal
        (u2.neg_part.integrable (by norm_num)).2
      have hm (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
          ∫ x, L x ^ n ∂ν = ∫ x, L x ^ n ∂κ := by
        have power := projPower L n
        have split (x) : u x * L x ^ n = a x * L x ^ n - b x * L x ^ n := by
          dsimp [a,b]
          rcases le_total 0 (u x) with h|h <;> simp [max_eq_left, max_eq_right, h, neg_nonpos, neg_nonneg] <;> ring
        have e := orth L n
        simp_rw [split] at e
        rw [integral_sub (f := fun x => a x * L x ^ n) (g := fun x => b x * L x ^ n) (u2.pos_part.integrable_mul power) (u2.neg_part.integrable_mul power)] at e
        dsimp only [ν,κ]
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simpa only [smul_eq_mul, ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] using sub_eq_zero.mp e
      have mass := hm 0 0
      simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at mass
      have nz : ν = 0 ↔ κ = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero]
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp mass ▸ Iff.rfl
      have eq := momentDetermines ν κ nz (tiltExp a ma a0 u2.pos_part)
        (tiltExp b mb b0 u2.neg_part) hm
      have ae := (withDensity_eq_iff_of_sigmaFinite (μ := γ)
        (ma.ennreal_ofReal.aemeasurable) (mb.ennreal_ofReal.aemeasurable)).mp eq
      filter_upwards [ae] with x hx
      have h := congrArg ENNReal.toReal hx
      simp only [ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] at h
      change max (u x) 0 = max (-u x) 0 at h
      grind
    let P (i : StrongDual ℝ (Fin N → ℝ) × ℕ) : Lp ℝ 2 γ :=
      (projPower i.1 i.2).toLp _
    have denseP : (Submodule.span ℝ (Set.range P)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro u hu
      refine Lp.ext (Filter.EventuallyEq.trans (g := (0 : (Fin N → ℝ) → ℝ))
        (annihilator u (Lp.stronglyMeasurable u).measurable (Lp.memLp u) ?_) (Lp.coeFn_zero ℝ 2 γ).symm)
      intro L n
      have e := (Submodule.mem_orthogonal' _ _).mp hu (P (L,n))
        (Submodule.subset_span (Set.mem_range_self _))
      rw [MeasureTheory.L2.inner_def] at e
      refine Eq.trans (integral_congr_ae ?_) e
      filter_upwards [(projPower L n).coeFn_toLp] with x hx
      change u x * L x ^ n = inner ℝ (u x) (((projPower L n).toLp _) x)
      rw [hx, Real.inner_apply, mul_comm]
    classical
    have powerExpansion (n : ℕ) : ∃ (s : Finset ℕ) (c : ℕ → ℝ),
        ∀ x : ℝ, x^n = ∑ k ∈ s, c k * hermiteNormalized k x := by
      let seq : Polynomial.Sequence ℤ := ⟨Polynomial.hermite, Polynomial.degree_hermite⟩
      have units (i : ℕ) : IsUnit (seq i).leadingCoeff := by
        change IsUnit (Polynomial.hermite i).leadingCoeff
        rw [(Polynomial.hermite_monic i).leadingCoeff]
        exact isUnit_one
      let B := seq.basis units
      let d := B.repr (Polynomial.X ^ n)
      refine ⟨d.support, fun k => (d k : ℝ) * Real.sqrt (k.factorial : ℝ), fun x => ?_⟩
      have e := B.linearCombination_repr (Polynomial.X ^ n)
      change ∑ k ∈ d.support, d k • B k = Polynomial.X ^ n at e
      have val := congrArg (Polynomial.aeval x : Polynomial ℤ → ℝ) e
      simp only [map_sum, map_zsmul, map_pow, Polynomial.aeval_X, zsmul_eq_mul] at val
      rw [← val]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, map_intCast]
      change (d k : ℝ) * Polynomial.aeval x (seq.basis units k) = _
      rw [Polynomial.Sequence.basis_eq_self]
      change (d k : ℝ) * hermiteHe k x = _
      unfold hermiteNormalized
      have hk : 0 < Real.sqrt (k.factorial : ℝ) := by positivity
      field_simp
    let S := Submodule.span ℝ (Set.range (multiHermite (N := N)))
    have monomialSpan (k : Fin N → ℕ) :
        (fun z : Fin N → ℝ => ∏ i, z i ^ k i) ∈ S := by
      choose s c hc using powerExpansion
      have expand : (fun z : Fin N → ℝ => ∏ i, z i ^ k i) =
          ∑ α ∈ Fintype.piFinset (fun i => s (k i)),
            (∏ i, c (k i) (α i)) • multiHermite α := by
        funext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiHermite,
          ← Finset.prod_mul_distrib]
        rw [← Finset.prod_univ_sum (fun i => s (k i)) (fun i j => c (k i) j * hermiteNormalized j (z i))]
        simp_rw [← hc]
      rw [expand]
      exact S.sum_mem fun α _ => S.smul_mem _ (Submodule.subset_span ⟨α,rfl⟩)
    have projectionSpan (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
        (fun z => L z ^ n) ∈ S := by
      let b := Pi.basisFun ℝ (Fin N)
      let c := fun i => L (b i)
      have coord (z : Fin N → ℝ) : L z = ∑ i, c i * z i := by
        have e := congrArg L (b.sum_repr z)
        simpa only [map_sum, map_smul, Pi.basisFun_repr, b, c, smul_eq_mul, mul_comm] using e.symm
      let t := Finset.piAntidiag (Finset.univ : Finset (Fin N)) n
      have expand : (fun z => L z ^ n) =
          ∑ k ∈ t, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, c i ^ k i) •
            (fun z : Fin N → ℝ => ∏ i, z i ^ k i) := by
        funext z
        rw [coord, Finset.sum_pow_eq_sum_piAntidiag]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          mul_assoc, t]
      rw [expand]
      exact S.sum_mem fun k _ => S.smul_mem _ (monomialSpan k)
    have pairHerm (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (α β : Fin N → ℕ) :
        ∫ p, multiHermite α p.2 * multiHermite β p.1 ∂ouPairLaw N ρ =
          if α = β then ρ ^ (∑ j, α j) else 0 := by
      classical
      have factors :
          (∏ j, if α j = β j then ρ ^ α j else (0:ℝ)) =
          (if α = β then ρ ^ (∑ j, α j) else 0) := by
        split_ifs with he
        · subst β
          simp [Finset.prod_pow_eq_pow_sum]
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      let μ := gaussianReal 0 1
      let s := Real.sqrt (1-ρ^2)
      let F (a b : ℕ) (p : ℝ × ℝ) :=
        hermiteNormalized a (ρ*p.1+s*p.2) * hermiteNormalized b p.1
      suffices scalar : ∀ a b, ∫ p, F a b p ∂μ.prod μ = if a=b then ρ^a else 0 by
        have cont (n : ℕ) : Continuous (hermiteNormalized n) := by
          unfold hermiteNormalized hermiteHe
          fun_prop
        have c (α : Fin N → ℕ) : Continuous (multiHermite α) := by
          unfold multiHermite
          fun_prop
        unfold ouPairLaw
        rw [integral_map (by fun_prop) (by exact ((c α).comp continuous_snd |>.mul
          ((c β).comp continuous_fst)).aestronglyMeasurable)]
        have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
        unfold stdGaussian
        dsimp only [μ] at mp
        rw [← mp.integral_comp']
        change (∫ p, (∏ j, hermiteNormalized (α j) (ρ * (p j).1 + s * (p j).2)) *
          ∏ j, hermiteNormalized (β j) (p j).1 ∂Measure.pi (fun _ => μ.prod μ)) = _
        simp_rw [← Finset.prod_mul_distrib]
        change (∫ p, ∏ j, F (α j) (β j) (p j) ∂Measure.pi (fun _ => μ.prod μ)) = _
        rw [integral_fintype_prod_eq_prod]
        simp_rw [scalar]
        exact factors
      have polyInt (P : Polynomial ℝ) : Integrable (fun x => P.eval x) μ := by
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [Polynomial.eval_add, Pi.add_def] using hP.add hQ
        | monomial n a =>
          have hp := integrable_pow_of_mem_interior_integrableExpSet
            (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) n
          simpa [Polynomial.eval_monomial] using hp.const_mul a
      have weighted (f : ℝ → ℝ) (hf : Integrable f μ) :
          Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
        rw [show μ = volume.withDensity (gaussianPDF 0 1) from
          gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
        simpa [Pi.smul_apply, smul_eq_mul] using
          (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
      have pdfD (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
        have dq : HasDerivAt (fun t : ℝ => -t^2/2) (-x) x := by
          exact (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv (by simp [id]; ring)
        have de := dq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        exact de.congr_deriv (by ring)
      have stein (f f' : ℝ → ℝ) (d : ∀ x, HasDerivAt f (f' x) x)
          (hf : Integrable f μ) (hf' : Integrable f' μ)
          (hxf : Integrable (fun x => x * f x) μ) :
          ∫ x, x * f x ∂μ = ∫ x, f' x ∂μ := by
        have w := (weighted _ hxf).neg
        have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := gaussianPDFReal 0 1) (v := f) (u' := fun x => -x * gaussianPDFReal 0 1 x)
          (v' := f') (fun x _ => pdfD x) (fun x _ => d x)
          (weighted _ hf') (by convert w using 1; ext x; simp; ring) (weighted _ hf)
        dsimp only [μ]
        rw [integral_gaussianReal_eq_integral_smul (f := fun x => x * f x) one_ne_zero,
          integral_gaussianReal_eq_integral_smul (f := f') one_ne_zero]
        simp only [smul_eq_mul]
        rw [ibp]
        simp only [neg_mul, ← integral_neg, neg_neg]
        apply integral_congr_ae
        filter_upwards with x
        ring
      have hd (n : ℕ) : (Polynomial.hermite (n+1)).derivative =
          Polynomial.C (n+1 : ℤ) * Polynomial.hermite n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Polynomial.hermite_succ (n+1), Polynomial.derivative_sub,
            Polynomial.derivative_mul, Polynomial.derivative_X, ih,
            Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.hermite_succ n]
          push_cast
          simp only [map_add, map_one]
          ring
      have contract (k : ℕ) (z : ℝ) : (∫ x, hermiteHe k (ρ*z+s*x) ∂μ) = ρ^k * hermiteHe k z := by
        let y := fun x : ℝ => ρ * z + s*x
        have hs : s^2 = 1-ρ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)])
        have hInt (n : ℕ) : Integrable (fun x => hermiteHe n (y x)) μ := by
          convert polyInt (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
              (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X)) using 1
          congr 1
          funext x
          rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
          rfl
        have hxInt (n : ℕ) : Integrable (fun x => x * hermiteHe n (y x)) μ := by
          convert polyInt (Polynomial.X * (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
              (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X))) using 1
          congr 1
          funext x
          rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
          rfl
        have recH (n : ℕ) (x : ℝ) : hermiteHe (n+2) x =
            x * hermiteHe (n+1) x - (n+1 : ℝ) * hermiteHe n x := by
          unfold hermiteHe
          rw [Polynomial.hermite_succ (n+1), hd]
          simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_natCast, map_one]
        change (∫ x, hermiteHe k (y x) ∂μ) = _
        induction k using Nat.twoStepInduction with
        | zero => simp [μ, hermiteHe]
        | one =>
          have hi : Integrable (fun x : ℝ => x) μ :=
            (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
          simp only [hermiteHe, Polynomial.hermite_one, Polynomial.aeval_X, pow_one, y]
          rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
          simp [μ]
          rw [integral_const_mul s (fun a : ℝ => a), integral_id_gaussianReal, mul_zero]
        | more n ih0 ih1 =>
          have d (x : ℝ) : HasDerivAt (fun t => hermiteHe (n+1) (y t))
              ((s*(n+1)) * hermiteHe n (y x)) x := by
            have dy : HasDerivAt y s x := by
              simpa [y] using ((hasDerivAt_id x).const_mul s).const_add (ρ*z)
            convert ((Polynomial.hermite (n+1)).hasDerivAt_aeval (y x)).comp x dy using 1
            all_goals try rfl
            all_goals simp only [hd, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one] <;> ring
          have st := stein _ _ d (hInt _) ((hInt n).const_mul _) (hxInt _)
          rw [integral_const_mul] at st
          have eqn (x : ℝ) : hermiteHe (n+2) (y x) =
              (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)) -
              (n+1 : ℝ)*hermiteHe n (y x) := by rw [recH]; dsimp [y]; ring
          simp_rw [eqn]
          rw [integral_sub (f := fun x => (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)))
            (g := fun x => (n+1 : ℝ)*hermiteHe n (y x)) (by exact ((hInt (n+1)).const_mul (ρ*z)).add ((hxInt (n+1)).const_mul s))
            ((hInt n).const_mul _), integral_add ((hInt (n+1)).const_mul (ρ*z)) ((hxInt (n+1)).const_mul s)]
          simp only [integral_const_mul, st, ih0, ih1, recH n z, pow_succ]
          linear_combination (ρ^n * (n+1) * hermiteHe n z) * hs
      let H := hermiteHe
      have ip (P : Polynomial ℤ) : Integrable (fun x : ℝ => Polynomial.aeval x P) μ := by
        simpa only [Polynomial.eval_map_algebraMap] using polyInt (P.map (algebraMap ℤ ℝ))
      have adj (n : ℕ) (P : Polynomial ℤ) :
          ∫ x, H (n+1) x * Polynomial.aeval x P ∂μ =
          ∫ x, H n x * Polynomial.aeval x P.derivative ∂μ := by
        let A := Polynomial.hermite n
        let U := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P
        let V := fun x : ℝ => Polynomial.aeval x A.derivative * Polynomial.aeval x P
        let W := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P.derivative
        have iU : Integrable U μ := by simpa only [U, map_mul] using ip (A*P)
        have iV : Integrable V μ := by simpa only [V, map_mul] using ip (A.derivative*P)
        have iW : Integrable W μ := by simpa only [W, map_mul] using ip (A*P.derivative)
        have ixU : Integrable (fun x => x*U x) μ := by
          convert ip (Polynomial.X*(A*P)) using 1
          funext x
          rw [map_mul, map_mul, Polynomial.aeval_X]
        have st := stein U (fun x => V x + W x)
          (fun x => (A.hasDerivAt_aeval x).mul (P.hasDerivAt_aeval x)) iU (iV.add iW) ixU
        have he (x : ℝ) : H (n+1) x * Polynomial.aeval x P = x * U x - V x := by
          simp only [H, hermiteHe, Polynomial.hermite_succ n, map_mul, map_sub, Polynomial.aeval_X, U, V, A]
          ring
        simp_rw [he]
        rw [integral_sub ixU iV, st, integral_add iV iW, add_sub_cancel_left]
        rfl
      have zeroH (n : ℕ) : ∫ x, H (n+1) x ∂μ = 0 := by
        simpa [H, hermiteHe] using adj n 1
      have orth (a b : ℕ) : ∫ x, H a x * H b x ∂μ = if a=b then (a.factorial : ℝ) else 0 := by
        induction a generalizing b with
        | zero =>
          cases b with
          | zero => simp [H, hermiteHe, μ]
          | succ b => simpa only [H, hermiteHe, Polynomial.hermite_zero, map_one, one_mul,
              Nat.zero_ne_add_one, if_false] using zeroH b
        | succ a ih =>
          cases b with
          | zero => simpa [H, hermiteHe] using zeroH a
          | succ b =>
            have eq := adj a (Polynomial.hermite (b+1))
            rw [hd] at eq
            change (∫ x, H (a+1) x * H (b+1) x ∂μ) = _ at eq
            rw [eq]
            have fac (x : ℝ) : H a x * Polynomial.aeval x (Polynomial.C (b+1 : ℤ)*Polynomial.hermite b) =
                (b+1 : ℝ)*(H a x * H b x) := by
              simp only [H, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one]
              ring
            simp_rw [fac]
            rw [integral_const_mul, ih]
            by_cases hab : a=b
            · subst b; simp [Nat.factorial_succ]
            · simp [hab]
      intro a b
      let Y (p : ℝ × ℝ) := ρ*p.1+s*p.2
      have mom (n : ℕ) : MemLp Y n (μ.prod μ) := by
        have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ℝ≥0∞) (by simp)
        exact ((h.comp_fst μ).const_mul ρ).add ((h.comp_snd μ).const_mul s)
      have polyL2 (P : Polynomial ℤ) : MemLp (fun p => Polynomial.aeval (Y p) P) 2 (μ.prod μ) := by
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
        | monomial n c =>
          have hn : MemLp (fun p => Y p ^ n) 2 (μ.prod μ) := by
            apply (memLp_two_iff_integrable_sq (by dsimp [Y]; fun_prop)).mpr
            simpa only [← pow_mul, Real.norm_eq_abs, ← abs_pow, Nat.mul_two,
              pow_add, abs_mul_abs_self] using (mom (n*2)).integrable_norm_pow'
          simpa only [Polynomial.aeval_monomial] using hn.const_mul ((algebraMap ℤ ℝ) c)
      have hB : MemLp (fun x : ℝ => H b x) 2 μ := by
        apply (memLp_two_iff_integrable_sq ((Polynomial.hermite b).continuous_aeval.aestronglyMeasurable)).mpr
        convert ip ((Polynomial.hermite b)^2) using 1
        funext x
        rw [map_pow]
      let G (p : ℝ × ℝ) := H a (Y p) * H b p.1
      have iG : Integrable G (μ.prod μ) :=
        ((hB.comp_fst μ).mul' (polyL2 (Polynomial.hermite a)) : MemLp G 1 _).integrable le_rfl
      have raw : ∫ p, G p ∂μ.prod μ = ρ^a*(if a=b then (a.factorial : ℝ) else 0) := by
        rw [integral_prod G iG]
        change (∫ x, ∫ t, H a (ρ*x+s*t) * H b x ∂μ ∂μ) = _
        simp_rw [integral_mul_const, show ∀ x, (∫ t, H a (ρ*x+s*t) ∂μ) = ρ^a*H a x from contract a]
        simp_rw [mul_assoc, integral_const_mul, orth]
      have ef (p : ℝ × ℝ) : F a b p = G p * ((Real.sqrt a.factorial * Real.sqrt b.factorial)⁻¹) := by
        dsimp [F, G, H, hermiteNormalized, Y]
        ring_nf
      simp_rw [ef]
      rw [integral_mul_const, raw]
      split_ifs with eq
      · subst b
        rw [← sq, Real.sq_sqrt (by positivity)]
        have ha : (a.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · ring
    have hmCont (α : Fin N → ℕ) : Continuous (multiHermite α) := by
      unfold multiHermite hermiteNormalized hermiteHe
      fun_prop
    have stdOrth (α β : Fin N → ℕ) :
        ∫ z, multiHermite α z * multiHermite β z ∂γ = if α = β then 1 else 0 := by
      have e := pairHerm 1 (by norm_num) (by norm_num) α β
      unfold ouPairLaw at e
      rw [integral_map (by fun_prop) (by exact ((hmCont α).comp continuous_snd |>.mul
        ((hmCont β).comp continuous_fst)).aestronglyMeasurable)] at e
      simp only [one_pow, sub_self, Real.sqrt_zero, one_smul, zero_smul, add_zero] at e
      have me : AEStronglyMeasurable (fun z => multiHermite α z * multiHermite β z) γ :=
        ((hmCont α).mul (hmCont β)).aestronglyMeasurable
      have mp : MeasurePreserving Prod.fst (γ.prod γ) γ := ⟨measurable_fst, by simp⟩
      have pull : ∫ p : (Fin N → ℝ) × (Fin N → ℝ), multiHermite α p.1 * multiHermite β p.1 ∂γ.prod γ =
          ∫ z, multiHermite α z * multiHermite β z ∂γ := by
        rw [← integral_map measurable_fst.aemeasurable (f := fun z => multiHermite α z * multiHermite β z)
          ((hmCont α).mul (hmCont β)).aestronglyMeasurable, mp.map_eq]
      exact pull.symm.trans e
    have hMem (α : Fin N → ℕ) : MemLp (multiHermite α) 2 γ := by
      apply (memLp_two_iff_integrable_sq (hmCont α).aestronglyMeasurable).mpr
      have e := stdOrth α α
      simp only [if_pos rfl, ← sq] at e
      by_contra h
      rw [integral_undef h] at e
      norm_num at e
    let V (α : Fin N → ℕ) := (hMem α).toLp _
    have hOrth : Orthonormal ℝ V := by
      rw [orthonormal_iff_ite]
      intro α β
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (stdOrth α β)
      filter_upwards [(hMem α).coeFn_toLp, (hMem β).coeFn_toLp] with z h1 h2
      change inner ℝ (((hMem α).toLp _) z) (((hMem β).toLp _) z) = _
      rw [h1,h2,Real.inner_apply,mul_comm]
    let K := Submodule.span ℝ (Set.range V)
    have liftSpan (g) (hg : g ∈ S) : ∃ h : MemLp g 2 γ, h.toLp g ∈ K := by
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨α,rfl⟩ := hx
        exact ⟨hMem α, Submodule.subset_span ⟨α,rfl⟩⟩
      | zero => exact ⟨MemLp.zero, K.zero_mem⟩
      | add x y hx hy ih jh =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := jh
        exact ⟨a.add b, K.add_mem ha hb⟩
      | smul c x hx ih =>
        obtain ⟨a,ha⟩ := ih
        exact ⟨a.const_smul c, K.smul_mem c ha⟩
    have full : ⊤ ≤ K.topologicalClosure := by
      rw [← denseP]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨L,n⟩,rfl⟩
      exact (liftSpan _ (projectionSpan L n)).choose_spec
    let B := HilbertBasis.mk hOrth full
    let X := hf2.toLp f
    let A := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) Prod.fst fstLaw).toContinuousLinearMap
    let D := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) Prod.snd sndLaw).toContinuousLinearMap
    let d (α : Fin N → ℕ) := ∑ i, α i
    let c (α : Fin N → ℕ) := B.repr X α
    have Bcoe (α) : ⇑(B α) =ᵐ[γ] multiHermite α := by
      simpa only [B, HilbertBasis.coe_mk, V] using (hMem α).coeFn_toLp
    have cross (α β : Fin N → ℕ) :
        inner ℝ (A (B α)) (D (B β)) = if β = α then ρ ^ d β else 0 := by
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (pairHerm ρ hρ0 hρ1.le β α)
      filter_upwards [Lp.coeFn_compMeasurePreserving (B α) fstLaw,
        Lp.coeFn_compMeasurePreserving (B β) sndLaw,
        fstLaw.quasiMeasurePreserving.ae_eq_comp (Bcoe α),
        sndLaw.quasiMeasurePreserving.ae_eq_comp (Bcoe β)] with p h1 h2 h3 h4
      change inner ℝ ((Lp.compMeasurePreserving _ fstLaw (B α)) p)
        ((Lp.compMeasurePreserving _ sndLaw (B β)) p) = _
      rw [Real.inner_apply,h1,h2,h3,h4]
      exact mul_comm _ _
    have evalD (α) : inner ℝ (A (B α)) (D X) = c α * ρ ^ d α := by
      have h := (B.hasSum_repr X).mapL ((innerSL ℝ (A (B α))).comp D)
      have term (β) : ((innerSL ℝ (A (B α))).comp D) (B.repr X β • B β) =
          if β = α then c α * ρ ^ d α else 0 := by
        simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
          inner_smul_right, cross]
        split_ifs with hβ
        · subst β; rfl
        · ring
      simp_rw [term] at h
      exact h.unique (hasSum_ite_eq α _)
    have variance : inner ℝ X X = 1 := by
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) hvar
      filter_upwards [hf2.coeFn_toLp] with z hz
      change inner ℝ ((hf2.toLp f) z) ((hf2.toLp f) z) = _
      rw [Real.inner_apply,hz,sq]
    have energy : HasSum (fun α => c α ^ 2) 1 := by
      rw [← variance]
      convert! B.hasSum_inner_mul_inner X X using 1
      funext α
      change (B.repr X α)^2 = _
      rw [B.repr_apply_apply, sq, real_inner_comm X (B α)]
    have corr : HasSum (fun α => c α^2 * ρ ^ d α)
        (inner ℝ (D X) (A X)) := by
      have h := (B.hasSum_repr X).mapL ((innerSL ℝ (D X)).comp A)
      convert! h using 1
      funext α
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
        innerSL_apply_apply, inner_smul_right]
      rw [real_inner_comm (A (B α)) (D X), evalD]
      change c α ^ 2 * ρ ^ d α = c α * (c α * ρ ^ d α)
      ring
    have pairVal : inner ℝ (D X) (A X) = ∫ p, f p.2 * f p.1 ∂ouPairLaw N ρ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving X fstLaw, Lp.coeFn_compMeasurePreserving X sndLaw,
        fstLaw.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp,
        sndLaw.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with p h1 h2 h3 h4
      change inner ℝ ((Lp.compMeasurePreserving _ sndLaw X) p)
        ((Lp.compMeasurePreserving _ fstLaw X) p) = _
      rw [Real.inner_apply,h1,h2,h3,h4]
      rfl
    have c0 : c 0 = 0 := by
      change B.repr X 0 = 0
      rw [B.repr_apply_apply, MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) hmean
      filter_upwards [Bcoe 0,hf2.coeFn_toLp] with z hz hfz
      change inner ℝ ((B 0) z) ((hf2.toLp f) z) = _
      simp [Real.inner_apply,hz,hfz,multiHermite,hermiteNormalized,hermiteHe]
    have deficitSum := (energy.mul_left ρ).sub corr
    have termPos (α) : 0 ≤ ρ * c α ^ 2 - c α ^ 2 * ρ ^ d α := by
      by_cases h : d α = 0
      · have e : α = 0 := by
          funext i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.le)
        subst α
        simp [c0]
      · have hpow : ρ ^ d α ≤ ρ := by
          simpa using pow_le_pow_of_le_one hρ0.le hρ1.le (show 1 ≤ d α by omega)
        nlinarith [mul_nonneg (sq_nonneg (c α)) (sub_nonneg.mpr hpow)]
    have ub := hasSum_le (g := fun α => ρ * c α ^ 2 - c α ^ 2 * ρ ^ d α)
      termPos hasSum_zero deficitSum
    simp only [mul_one, pairVal] at ub
    refine ⟨by linarith, ?_, fun ⟨q,hq⟩ => linearEquality q hq⟩
    intro heq
    let unit (i : Fin N) : Fin N → ℕ := Pi.single i 1
    have degreeOne (α) (h : d α = 1) : ∃ i, α = unit i := by
      let k : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm α
      have e : k.sum (fun _ n => n) = 1 := by simpa [Finsupp.sum_fintype, k, d] using h
      obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff k).mp e
      exact ⟨i, by simpa [k, unit, Finsupp.single_eq_pi_single] using congrArg DFunLike.coe hi⟩
    have away (α) (h : α ∉ Finset.univ.image unit) : c α = 0 := by
      by_cases h0 : d α = 0
      · have az : α = 0 := by
          funext i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)
        exact az.symm ▸ c0
      have h1 : d α ≠ 1 := by
        rintro h1
        obtain ⟨i,rfl⟩ := degreeOne α h1
        exact h (Finset.mem_image_of_mem unit (Finset.mem_univ i))
      have small := sum_le_hasSum ({α} : Finset _) (fun i _ => termPos i) deficitSum
      simp only [Finset.sum_singleton, mul_one, pairVal, heq, sub_self] at small
      have hp := gap (d α) (by omega)
      by_contra hn
      nlinarith [mul_pos (sq_pos_of_ne_zero hn) (sub_pos.mpr hp)]
    have inj : Function.Injective unit := by
      intro i j h
      by_contra ne
      have e := congrFun h i
      simp [unit, Pi.single_apply, ne, Ne.symm ne] at e
    have sumX : ∑ i, c (unit i) • B (unit i) = X := by
      have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (Fin N → ℕ)) (s := Finset.univ.image unit)
        (f := fun α => c α • B α) (fun α ha => by rw [away α ha, zero_smul])
      rw [Finset.sum_image (fun i _ j _ hij => inj hij)] at hs
      exact hs.unique (B.hasSum_repr X)
    refine ⟨fun i => c (unit i), ?_⟩
    have hu (i : Fin N) (z : Fin N → ℝ) : multiHermite (unit i) z = z i := by
      unfold multiHermite
      rw [Finset.prod_eq_single i]
      · simp [unit,hermiteNormalized,hermiteHe]
      · intro j _ hj
        simp [unit, Pi.single_eq_of_ne hj, hermiteNormalized,hermiteHe]
      · simp
    have ae (i : Fin N) : (fun z => (c (unit i) • B (unit i) : Lp ℝ 2 γ) z)
        =ᵐ[γ] fun z => c (unit i) * z i := by
      filter_upwards [Lp.coeFn_smul (c (unit i)) (B (unit i)), Bcoe (unit i)] with z hz hB
      simpa only [hz, Pi.smul_apply, smul_eq_mul, hB, hu]
    have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i => c (unit i) • B (unit i))
    rw [sumX] at hs
    filter_upwards [hs, hf2.coeFn_toLp, ae_all_iff.mpr ae] with z h1 h2 h3
    exact h2.symm.trans (h1.trans (Finset.sum_congr rfl fun i _ => h3 i))


  classical
  have scalar (i : Fin N) := scalarRigidity (fun z => h z i)
    ((measurable_pi_apply i).comp hmeas) (centered i) (varianceOne i)
  have deficits (i : Fin N) : 0 ≤ ρ - corr i := sub_nonneg.mpr (scalar i).1
  have balance : alignLoss N ρ h - 2*(1-ρ)*N = 2*∑ i, (ρ-corr i) := by
    rw [loss, Finset.sum_sub_distrib]
    simp
    ring
  have eqRows : alignLoss N ρ h = 2*(1-ρ)*N ↔ ∀ i, corr i = ρ := by
    constructor
    · intro he i
      have hz : ∑ i, (ρ-corr i) = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => deficits i).mp hz i (Finset.mem_univ i)
      linarith
    · intro he
      simp [he] at balance
      linarith
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => deficits i)], ?_⟩
  have zL2 (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 γ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  have gram (i j : Fin N) : ∫ z, z i * z j ∂γ = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [γ, stdGaussian, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) γ :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, γ, stdGaussian, integral_eval]
  have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
      ∫ z, A.mulVec z i * z j ∂γ = A i j := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    · intro k _
      exact ((zL2 k).integrable_mul (zL2 j)).const_mul _ 
  have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      MemLp (fun z => A.mulVec z i) 2 γ := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum Finset.univ (fun k _ => (zL2 k).const_mul (A i k))

  have recover (he : alignLoss N ρ h = 2*(1-ρ)*N) :
      ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ᵐ z ∂γ, h z = Q.mulVec z := by
    choose rows hm using fun i => (scalar i).2.mp (eqRows.mp he i)
    let M : Matrix (Fin N) (Fin N) ℝ := rows
    have ae : ∀ᵐ z ∂γ, h z = Matrix.mulVec M z := by
      filter_upwards [ae_all_iff.mpr hm] with z hz
      exact funext (hz)
    refine ⟨M, (Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ae⟩
    have lin (u v : Fin N) : ∫ z, M.mulVec z u * M.mulVec z v ∂γ = (M*M.transpose) u v := by
      have expand (z : Fin N → ℝ) : M.mulVec z u * M.mulVec z v =
          ∑ k, M v k * (M.mulVec z u * z k) := by
        conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [expand]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, mixed, Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · intro k _
        exact ((linL2 M u).integrable_mul (zL2 k)).const_mul _

    ext i j
    rw [← lin]
    calc
      _ = ∫ z, h z i * h z j ∂γ := integral_congr_ae (ae.mono fun z hz => congrArg₂ (· * ·) (congrFun hz.symm i) (congrFun hz.symm j))
      _ = ∫ z, z i * z j ∂γ.map h :=
        (integral_map hmeas.aemeasurable (((measurable_pi_apply i).mul
          (measurable_pi_apply j)).aestronglyMeasurable)).symm
      _ = _ := by rw [hp.map_eq, gram, Matrix.one_apply]
  refine ⟨⟨recover, ?_⟩, ?_⟩
  · rintro ⟨Q, _, hQ⟩
    apply eqRows.mpr
    intro i
    exact (scalar i).2.mpr ⟨Q i, hQ.mono fun z hz => congrFun hz i⟩
  · intro he
    obtain ⟨Q, _, hQ⟩ := recover he
    change h =ᵐ[γ] Q.mulVec at hQ
    have mQ : Measurable Q.mulVec := by
      apply measurable_pi_lambda
      intro i
      simp_rw [Matrix.mulVec_apply_eq_sum]
      fun_prop
    have pres : MeasurePreserving Q.mulVec γ γ :=
      ⟨mQ, (Measure.map_congr hQ.symm).trans hp.map_eq⟩
    let F := Prod.map Q.mulVec Q.mulVec
    have mF : Measurable F := mQ.prodMap mQ
    have pF : MeasurePreserving F (γ.prod γ) (γ.prod γ) := pres.prod pres
    calc
      _ = ν.map F := Measure.map_congr (by
        filter_upwards [fstLaw.quasiMeasurePreserving.ae_eq_comp hQ, sndLaw.quasiMeasurePreserving.ae_eq_comp hQ] with p h₁ h₂
        exact Prod.ext h₁ h₂)
      _ = (γ.prod γ).map (F ∘ T) := by change (ouPairLaw N ρ).map F = _; rw [← hT.map_eq, Measure.map_map mF mT]
      _ = (γ.prod γ).map (T ∘ F) := by
        congr 1
        funext p
        simp [F, T, Function.comp_def, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = _ := by rw [← Measure.map_map mT mF, pF.map_eq]; exact hT.map_eq

end LeJEPAWorldModel
