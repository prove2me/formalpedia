-- Prove2me | solution 1 for rogozinActualStableHeightPowerSingleClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:12:55.8394+00:00
-- url     : https://prove2.me/submissions/cccb4137-ab39-48bc-a29a-8892778d0251

import Theorems.hex_73.hex_ef.Thm_rogozinActualStableHeightPowerFromExpClockV1
import Theorems.hex_3e.hex_03.Thm_rogozinRawPathClockMaximumMeasurableV1
import Theorems.hex_30.hex_06.Thm_rogozinStableClockMaximumScalingViaRawKernelV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma rbBdd {f : NNReal → ℝ}
    (h : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t ∧
      (t = 0 ∨ ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l))) (t : NNReal) :
    BddAbove (f '' Iic t) := by
  have hLeft (t : NNReal) : ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l) := by
    rcases (h t).2 with e | hl
    · subst t
      refine ⟨0,?_⟩
      have he : Iio (0:NNReal) = ∅ := by ext r; simp
      rw [he,nhdsWithin_empty]
      exact tendsto_bot
    · exact hl
  have b := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f
    (fun s => (h s).1) hLeft t
  have he : range (fun s : Icc (0:NNReal) t => f s.1) = f '' Iic t := by
    ext y
    constructor
    · rintro ⟨⟨s,hs⟩, rfl⟩
      exact mem_image_of_mem _ hs.2
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,zero_le,hs⟩,rfl⟩
  rwa [he] at b

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (kappa : ℝ → ℝ → ℝ)
    (alpha rho c : ℝ) (ha : 0 < alpha) (hc : 0 < c)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ) ^ (1/alpha)) * X 1 w ∈ B})
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hK : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ)
        else Real.exp (-a * ((tau.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (tau.untopD 0) w) ∂P) =
      Real.exp (-(t:ℝ) * kappa a b))
    (hTimePower : ∀ q : ℝ, 0 < q → kappa q 0 = c*q^rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => kappa q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (kappa 0 l)))
    (e : Omega → NNReal) (he : Measurable e)
    (hInd : IndepFun e (fun w t => X t w) P)
    (hExpOne : ∀ t : NNReal, P {w | t < e w} = ENNReal.ofReal (Real.exp (-(t:ℝ)))) :
    ∀ l : ℝ, 0 < l → kappa 0 l = l^(alpha*rho)*kappa 0 1 := by
  let E (q : ℝ) (w : Omega) := e w / q.toNNReal
  have hEmeas (q : ℝ) (_hq : 0 < q) : Measurable (E q) := he.div_const _
  have hElaw (q : ℝ) (hq : 0 < q) (t : NNReal) :
      P {w | t < E q w} = ENNReal.ofReal (Real.exp (-q*(t:ℝ))) := by
    have hqN : 0 < q.toNNReal := Real.toNNReal_pos.mpr hq
    have hset : {w | t < E q w} = {w | t*q.toNNReal < e w} := by
      ext w
      change (t < e w/q.toNNReal) ↔ (t*q.toNNReal < e w)
      exact lt_div_iff₀ hqN
    rw [hset, hExpOne, NNReal.coe_mul, Real.coe_toNNReal _ hq.le]
    congr 3
    ring
  have hEI (q : ℝ) (hq : 0 < q) (m : ℕ) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal) (hA : ∀ i, MeasurableSet (A i))
      (hB : MeasurableSet B) :
      P {w | E q w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | E q w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i} := by
    let C : Set (NNReal → ℝ) := {f | ∀ i, f (times i) ∈ A i}
    let D : Set NNReal := (fun t : NNReal => t/q.toNNReal) ⁻¹' B
    have hC : MeasurableSet C := by
      have hC' : C = ⋂ i, (fun f : NNReal → ℝ => f (times i)) ⁻¹' A i := by
        ext f
        simp only [C, mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [hC']
      exact MeasurableSet.iInter (fun i => measurable_pi_apply _ (hA i))
    have hD : MeasurableSet D := (measurable_id.div_const _) hB
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hInd) D C hD hC
  have hOne : E 1 = e := by funext w; simp [E]
  obtain ⟨G,hG,hExact⟩ := rogozinRawPathClockMaximumMeasurableV1
  have hM (t : Omega → NNReal) (ht : Measurable t) :
      AEMeasurable (fun w => runningMaximum X (t w) w) P ∧
      ∀ᵐ w ∂P, 0 ≤ runningMaximum X (t w) w := by
    have hEq : (fun w => (G (t w,fun r => X r w)).toReal) =ᵐ[P]
          (fun w => runningMaximum X (t w) w) := by
      filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hw
      have hB := rbBdd hw (t w)
      have heq : Icc (0:NNReal) (t w) = Iic (t w) := by ext s; simp
      have hh : 0 ≤ runningMaximum X (t w) w := by
        rw [runningMaximum,heq,← h0]
        exact le_csSup hB (mem_image_of_mem (fun u : NNReal => X u w)
          (mem_Iic.mpr (zero_le : (0:NNReal) ≤ t w)))
      rw [hExact (t w) (fun r => X r w) (fun r => (hw r).1) hB,
        ← heq, ← runningMaximum,ENNReal.toReal_ofReal hh]
    refine ⟨((hG.comp (ht.prodMk (measurable_pi_iff.mpr hX.1))).ennreal_toReal).aemeasurable.congr hEq,?_⟩
    filter_upwards [hEq] with w hw
    rw [← hw]
    exact ENNReal.toReal_nonneg
  have hMPos (l : ℝ) (hl : 0 < l) :
      0 < ∫ w, Real.exp (-l*runningMaximum X (E 1 w) w) ∂P := by
    let f (w : Omega) := Real.exp (-l*runningMaximum X (E 1 w) w)
    have hf : AEMeasurable f P := (((aemeasurable_const.mul (hM _ (hEmeas 1 (by norm_num))).1))).exp
    have hfi : Integrable f P := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (by
      filter_upwards [(hM _ (hEmeas 1 (by norm_num))).2] with w hw
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) hw))
    have hn : ∀ᵐ w ∂P, 0 ≤ f w := Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
    by_contra! h
    have hz : (∫ w, f w ∂P) = 0 := le_antisymm h (integral_nonneg_of_ae hn)
    have hA := (integral_eq_zero_iff_of_nonneg_ae hn hfi).mp hz
    obtain ⟨w,hw⟩ := hA.exists
    exact (Real.exp_pos _).ne' hw
  have hScale (q l : ℝ) (hq : 0 < q) (_hl : 0 < l) :
      (∫ w, Real.exp (-l*runningMaximum X (E q w) w) ∂P) =
        ∫ w, Real.exp (-(l*q^(-(1/alpha))) * runningMaximum X (E 1 w) w) ∂P := by
    let a : NNReal := q.toNNReal⁻¹
    have ha : 0 < a := inv_pos.mpr (Real.toNNReal_pos.mpr hq)
    have hA (w : Omega) : a*e w = E q w := by unfold a E; rw [div_eq_mul_inv,mul_comm]
    have hB : ((a:ℝ)^(1/alpha)) = q^(-(1/alpha)) := by
      unfold a
      rw [NNReal.coe_inv,Real.coe_toNNReal _ hq.le,Real.inv_rpow hq.le,Real.rpow_neg hq.le]
    have hLaw := rogozinStableClockMaximumScalingViaRawKernelV1 P X alpha hX hStable e he hInd a ha
    simp_rw [hA,hB,← hOne] at hLaw
    let f (t : ℝ) := Real.exp (-l*t)
    have hf : Measurable f := by unfold f; fun_prop
    have hEq := congrArg (fun m : Measure ℝ => (∫ t, f t ∂m)) hLaw
    have hD : AEMeasurable (fun w => q^(-(1/alpha))*runningMaximum X (E 1 w) w) P :=
      aemeasurable_const.mul (hM _ (hEmeas 1 (by norm_num))).1
    rw [integral_map (hM _ (hEmeas q hq)).1 hf.aestronglyMeasurable,
      integral_map hD hf.aestronglyMeasurable] at hEq
    calc
      _ = _ := hEq
      _ = _ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w
        dsimp only [f]
        congr 1
        ring
  exact rogozinActualStableHeightPowerFromExpClockV1 P X E hX hEmeas hElaw hEI F L kappa hNonSub hL hK
    alpha rho c ha hc hTimePower hBoundary hMPos hScale
