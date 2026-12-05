-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.CoSkew.spans
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:09.193981+00:00
-- url     : https://prove2.me/submissions/36c3b6aa-b7cf-41da-8ce6-1b6e144154e4

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
    {r s i₀ i₁ : ℕ} (hsk : W.IsSkew σ B r s) (had : H'.IsAdapted σ B W W₁ i₀ i₁) (v : Fin d → E) :
    ∃ (z : Fin d₁ → E) (a b : E), v = a • H'.x + H'.ι *ᵥ z + b • H'.y := by
  have hv : v ∈ Submodule.span E (W.L : Set (Fin d → E)) := by
    rw [hsk.lat.span_eq_top]; trivial
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, u, -, -, -, h⟩ := had.split z hz
    exact ⟨u, a, b, h⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨z, a, b, rfl⟩ := hp
    obtain ⟨z', a', b', rfl⟩ := hq
    refine ⟨z + z', a + a', b + b', ?_⟩
    rw [Matrix.mulVec_add, add_smul, add_smul]
    abel
  | smul c p _ hp =>
    obtain ⟨z, a, b, rfl⟩ := hp
    refine ⟨c • z, c * a, c * b, ?_⟩
    rw [Matrix.mulVec_smul, smul_add, smul_add, mul_smul, mul_smul]
