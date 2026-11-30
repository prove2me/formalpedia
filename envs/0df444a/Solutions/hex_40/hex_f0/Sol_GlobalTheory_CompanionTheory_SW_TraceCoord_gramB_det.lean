-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.TraceCoord.gramB_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:35:10.194023+00:00
-- url     : https://prove2.me/submissions/33e28881-317f-4b77-8847-4f265b7cf3b5

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Theorems.hex_b7.hex_24.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_trace_hform
import Theorems.hex_ea.hex_18.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_coord_surj
import Theorems.hex_d6.hex_21.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_hform_eq
import Theorems.hex_c4.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_sig_smul
import Theorems.hex_30.hex_62.Thm_GlobalTheory_CompanionTheory_SW_TraceCoord_sig_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.TraceCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.TraceCoord
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) {M d : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (b : Module.Basis (Fin d) F E) :
    (gramB (σ : E →+* E) b J).det ≠ 0 := by
  haveI : Module.Finite F E := Module.Finite.of_basis b
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨y, rfl⟩ := coord_surj (M := M) b v
  have hz : J *ᵥ y = 0 := by
    funext i
    refine (traceForm_nondegenerate F E).1 _ fun a => ?_
    have h1 := trace_hform (σ : E →+* E) (sig_smul σ) b J (Pi.single i (σ a)) y
    rw [hv, dotProduct_zero, hform_eq] at h1
    have h2 : ((σ : E →+* E) ∘ (Pi.single i (σ a) : Fin M → E)) ⬝ᵥ (J *ᵥ y) = a * (J *ᵥ y) i := by
      have h3 : ((σ : E →+* E) ∘ (Pi.single i (σ a) : Fin M → E)) = Pi.single i a := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [sig_sig σ hσ]
        · simp [Pi.single_eq_of_ne hj]
      rw [h3, single_dotProduct]
    rw [h2] at h1
    rw [Algebra.traceForm_apply, mul_comm]
    exact h1
  have hy : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hJ.2 hz
  apply hv0
  funext p
  simp [hy, coord]
end GlobalTheory.CompanionTheory.SW.TraceCoord
