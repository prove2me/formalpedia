-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckean93FromChapterEightExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:22:01.142705+00:00
-- url     : https://prove2.me/submissions/c16323a4-2489-48cb-a295-5a40dfbdbe4c

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_8e.hex_f0.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_ii_v2
import Theorems.hex_d7.hex_76.Thm_Kyprianou_Ch09_McKean_mckeanScalePayoffSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Use the exact Chapter 8 Esscher exercise at parameters zero and one on
the same original stopped path, with no shift of the stopping filtration. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (D.toData P) ψ)
    (hψ₀ : ψ 0 = 0) (hV : HasSourceScaleFamily ψ V)
    (q K x z : ℝ) (hq : 0 ≤ q) (hx : z < x) (hz : Real.exp z ≤ K) :
    let τ := firstStrictBelow (fun t w => x + D.X t w) z
    let W := V q
    let W₁ := fun y => Real.exp (-y) * W y
    let d₀ := esscherDownCoefficient ψ 0 q
    let d₁ := esscherDownCoefficient ψ 1 q
    Measurable τ → Measurable (fun w => D.X ((τ w).untopD 0) w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → x + D.X t w ≤ z) →
    (∫ w, stoppedGain D.X (putGain K) q x (fun _ => 0) τ w ∂P) =
      K*(scaleZ q W (x-z)-d₀*W (x-z)) -
        Real.exp x*(scaleZ (q-ψ 1) W₁ (x-z)-d₁*W₁ (x-z)) := by
  intro τ W W₁ d₀ d₁ hτ hState hContact
  have hTau : τ = tauMinus D.X (-(x-z)) := by
    funext w
    unfold τ firstStrictBelow tauMinus
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,hs',rfl⟩
      exact ⟨s,hs,rfl,by linarith⟩
    · rintro ⟨s,hs,rfl,hs'⟩
      exact ⟨s,hs,by linarith,rfl⟩
  have hY : 0 < x-z := sub_pos.mpr hx
  have h0 := (part_exercise8_7_ii_v2 Ω P D ψ V hψ hV (x-z) 0 q hY le_rfl hq).1
  have h1 := (part_exercise8_7_ii_v2 Ω P D ψ V hψ hV (x-z) 1 q hY zero_le_one hq).1
  have hT := Kyprianou.Ch09.McKean.mckeanScalePayoffSplit P D.X q K x z hq hz τ hτ hState hContact
  have h0' : (∫ w, (match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ))) ∂P) =
      scaleZ q W (x-z) - d₀*W (x-z) := by
    have hzero : tiltedScale 0 (V q) = W := by funext y; simp [tiltedScale,W]
    simp only [hψ₀,sub_zero,hzero,zero_mul,Real.exp_zero,one_mul] at h0
    rw [hTau]
    simp [downEsscherPayoff,scaleZ,Zscale,d₀,max_eq_left hY.le] at h0 ⊢
    convert h0 using 1
    apply integral_congr_ae
    filter_upwards [] with w
    generalize tauMinus D.X (z - x) w = t
    induction t using WithTop.recTopCoe <;> rfl
  have h1' : (∫ w, (match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + (D.X t w+(x-z)))) ∂P) =
      Real.exp (x-z) * (scaleZ (q-ψ 1) W₁ (x-z)-d₁*W₁ (x-z)) := by
    have hone : tiltedScale 1 (V q) = W₁ := by funext y; simp [tiltedScale,W₁,W]
    rw [hTau]
    simp [downEsscherPayoff,scaleZ,Zscale,d₁,max_eq_left hY.le,hone] at h1 ⊢
    convert h1 using 1
    apply integral_congr_ae
    filter_upwards [] with w
    generalize tauMinus D.X (z - x) w = t
    induction t using WithTop.recTopCoe <;> rfl
  change (∫ w, stoppedGain D.X (putGain K) q x (fun _ => 0) τ w ∂P) = _ at hT
  rw [hT]
  convert congrArg₂ (fun a b : ℝ => K * a - Real.exp z * b) h0' h1' using 1
  · congr 1 <;> congr 1
    all_goals
      apply integral_congr_ae
      filter_upwards [] with w
      induction τ w using WithTop.recTopCoe <;> rfl
  · have he : Real.exp z * Real.exp (x-z) = Real.exp x := by
      rw [← Real.exp_add, show z+(x-z)=x by ring]
    rw [← he]
    ring
