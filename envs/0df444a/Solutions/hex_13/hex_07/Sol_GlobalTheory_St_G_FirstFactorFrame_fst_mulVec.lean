-- Prove2me | solution 1 for GlobalTheory.St.G.FirstFactorFrame.fst_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:38.740962+00:00
-- url     : https://prove2.me/submissions/78a406ce-9156-452d-bde6-e58813c872a1

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} (σ : E →ₐ[F] E)
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
theorem solution {n : ℕ} (y : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (c : Fin n → Fin n → E ⊗[F] v.adicCompletion F) (fr : GL (Fin n) (v.adicCompletion F))
    (hfr : (fr : Matrix (Fin n) (Fin n) (v.adicCompletion F)) = Matrix.of (fun a j => (sp (c j a)).1)) (j a : Fin n) :
    (sp ((y.1 *ᵥ c j) a)).1 = ∑ l, (sp (c l a)).1 *
      ((fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr : GL (Fin n) (v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion F)) l j := by
  have hG : fr * (fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr) =
      bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr := by group
  generalize (fr⁻¹ * bc ((RingHom.fst _ _).comp sp.toRingHom) y * fr : GL (Fin n) (v.adicCompletion F)) = Mg at hG ⊢
  have hV := congrArg (fun z : GL (Fin n) (v.adicCompletion F) => (z : Matrix (Fin n) (Fin n) (v.adicCompletion F)) a j) hG
  simp only [Units.val_mul] at hV
  rw [Matrix.mul_apply, Matrix.mul_apply] at hV
  simp only [hfr, Matrix.of_apply] at hV
  rw [hV]
  simp only [Matrix.mulVec, dotProduct, map_sum, Prod.fst_sum, map_mul, Prod.fst_mul]
  apply Finset.sum_congr rfl
  intro d _
  simp [bc]
