-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckean93SameSourcePrice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:50:38.999503+00:00
-- url     : https://prove2.me/submissions/40dbe306-46da-4b4e-870b-fa9f0b51e219

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_8c.hex_28.Thm_Kyprianou_Ch09_stageC_result_9_2_v2
import Theorems.hex_0e.hex_29.Thm_Kyprianou_Ch09_McKean_mckeanFiniteThresholdContact
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_31.hex_cc.Thm_Kyprianou_Ch09_McKean_mckean93FromChapterEightExit
import Theorems.hex_46.hex_f9.Thm_Kyprianou_Ch09_McKean_mckean93PriceAssembly

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- The exact scale price on the original source follows by replaying the
Chapter 8 passage theorem in its identical source realisation. This
leaves only the scalar Wiener–Hopf normalization at the Esscher rate. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ) (ψ W : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e)
    (D : SpectrallyNegativeModel Ω P) (hDX : D.X = X)
    (hψ : IsLaplaceExponent (D.toData P) ψ)
    (V : ℝ → ℝ → ℝ) (hV : HasSourceScaleFamily ψ V) (hVW : V q = W) :
    let m := killedInfimumMoment P ν X e
    let z := Real.log (K*m)
    let W₁ := fun y => Real.exp (-y) * W y
    m * esscherDownCoefficient ψ 1 q = esscherDownCoefficient ψ 0 q →
    0 < m ∧ ∀ x : ℝ, optionValue P F X (putGain K) q x (fun _ => 0) =
      K*scaleZ q W (x-z)-Real.exp x*scaleZ (q-ψ 1) W₁ (x-z) := by
  intro m z W₁ hNorm
  have h92 := Kyprianou.Ch09.stageC_result_9_2_v2 P ν F X e q K hX he hK hDomain
  have hq : 0 ≤ q := (hV q (hDomain.2.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl))).1.1
  have hψ₀ : ψ 0 = 0 := by
    rw [(hψ 0 1 le_rfl zero_lt_one).2]
    simp [SpectrallyNegativeModel.toData]
  have hz : Real.exp z ≤ K := by
    rw [show Real.exp z = K*m from Real.exp_log (mul_pos hK h92.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h92.2.1 hK.le
  refine Kyprianou.Ch09.McKean.mckean93PriceAssembly P ν F X e q K ψ W hX he hK hDomain _ _ hNorm ?_
  intro x hx τ
  have hτ : AdmissibleStop F τ := (h92.2.2 x).1
  obtain ⟨hτm,hU,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX τ hτ
  have hXm : Measurable (fun w => X ((τ w).untopD 0) w) := measurable_snd.comp hU
  have hCont := Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact P ν F X e q K hX he hK hDomain x
  have h8 := Kyprianou.Ch09.McKean.mckean93FromChapterEightExit P D ψ V hψ hψ₀ hV q K x z hq hx hz
  simp only [hDX,hVW] at h8
  exact h8 hτm hXm hCont
