-- Prove2me | solution 1 for Kyprianou.Ch06.expClockSupremumActualLadderRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:38:04.143594+00:00
-- url     : https://prove2.me/submissions/59a68048-b23a-4e06-a8da-5116a1474173

import Theorems.hex_0c.hex_d8.Thm_Kyprianou_Ch06_finiteClockPositiveDiscountExponent
import Theorems.hex_fd.hex_4a.Thm_Kyprianou_Ch06_realMeshRewardRatioLimit
import Theorems.hex_5c.hex_8b.Thm_Kyprianou_Ch06_actualInverseClockDiscountedMeshMixedMoment
import Theorems.hex_0c.hex_07.Thm_Kyprianou_Ch06_expClockActualInverseMeshRewardConvergence
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Reduce the actual ascending ladder ratio to the mixed mesh law and chronological mesh limit. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i}) :
    (¬ IsSubordinatorProcess P X →
      ∀ (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
        (kappa : Real → Real → Real),
        IsAdmissibleLocalTimeAtMaximum P F X L →
        (∀ (alpha beta : Real), 0 ≤ alpha → 0 ≤ beta →
      ∀ t : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L t omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
            beta * runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa alpha beta)) →
      (∀ (alpha : Real), 0 < alpha →
        0 < kappa alpha 0 ∧
        ∀ beta : Real, 0 ≤ beta →
          kappa alpha beta *
            (∫ omega, Real.exp (-beta *
              runningMaximum X (expTime alpha omega) omega) ∂P) =
            kappa alpha 0)) := by
  intro hNot L F kappa hL hKappa p hp
  have hK0 (s : NNReal) :
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Real.exp (-(s:ℝ)*kappa p 0) := by
    simpa using hKappa p 0 hp.le le_rfl s
  have hk0 := finiteClockPositiveDiscountExponent P L
    (hL.2.2.2.1.mono (fun _ hw => hw.2.1)) p (kappa p 0) hp hK0
  refine ⟨hk0,fun beta hb => ?_⟩
  have hKB (s : NNReal) :
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kappa p beta) := hKappa p beta hp.le hb s
  let f0 : Omega → ℝ := fun w =>
    let tau := inverseLocalTime L 1 w
    if tau = ⊤ then 0 else Real.exp (-p*((tau.untopD 0:NNReal):ℝ))
  let fb : Omega → ℝ := fun w =>
    let tau := inverseLocalTime L 1 w
    if tau = ⊤ then 0 else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
      beta*runningMaximum X (tau.untopD 0) w)
  have h0 : (∫ w, f0 w ∂P) = Real.exp (-kappa p 0) := by simpa [f0] using hK0 1
  have hB : (∫ w, fb w ∂P) = Real.exp (-kappa p beta) := by simpa [fb] using hKB 1
  have hf0 : Integrable f0 P := by
    by_contra hn
    rw [integral_undef hn] at h0
    exact (Real.exp_pos _).ne' h0.symm
  have hfb : Integrable fb P := by
    by_contra hn
    rw [integral_undef hn] at hB
    exact (Real.exp_pos _).ne' hB.symm
  have hc := Bridges.genericCadlag P X hX.2.2.2.2
  have hle : ∀ᵐ w ∂P, fb w ≤ f0 w := by
    filter_upwards [hc,hX.2.1] with w hcad hzero
    have hn (t : NNReal) : 0 ≤ runningMaximum X t w := by
      have hbd : BddAbove ((fun u => X u w) '' Icc 0 t) := by
        simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hcad 1 t
      rw [runningMaximum,← hzero]
      exact le_csSup hbd ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    dsimp only [fb,f0]
    split_ifs
    · exact le_rfl
    · apply Real.exp_le_exp.mpr
      exact sub_le_self _ (mul_nonneg hb (hn _))
  have hki := integral_mono_ae hfb hf0 hle
  rw [hB,h0,Real.exp_le_exp] at hki
  have hkB : 0 < kappa p beta := by linarith
  let U : ℝ → ℕ → ℝ := fun h n => ∫ w,
    let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
      beta*runningMaximum X (tau.untopD 0) w) ∂P
  let V : ℝ → ℕ → ℝ := fun h n => ∫ w,
    let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
    if tauNext = ⊤ then (0:ℝ) else Real.exp (-p*((tauNext.untopD 0:NNReal):ℝ) -
      beta*runningMaximum X (tau.untopD 0) w) ∂P
  have hU (h : ℝ) (hh : 0 < h) (n : ℕ) :
      U h n = Real.exp (-h*kappa p beta)^n := by
    dsimp only [U]
    rw [hKB,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hh.le,← Real.exp_nat_mul]
    congr 1
    ring
  have hV := actualInverseClockDiscountedMeshMixedMoment P X hX L F hL
    p beta (kappa p 0) (kappa p beta) hp.le hb hK0 hKB
  have hlim := expClockActualInverseMeshRewardConvergence P X hX L F hL
    p beta (kappa p 0) (kappa p beta) hp hb hK0 hKB
    (expTime p) (hExpTimeMeas p hp) (hExpTime p hp) (hExpIndependent p hp)
  exact realMeshRewardRatioLimit (kappa p 0) (kappa p beta) _ hkB U V hU hV hlim
