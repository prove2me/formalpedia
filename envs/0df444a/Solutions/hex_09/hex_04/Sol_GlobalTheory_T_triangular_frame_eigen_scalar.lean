-- Prove2me | solution 1 for GlobalTheory.T.triangular_frame_eigen_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:07.369129+00:00
-- url     : https://prove2.me/submissions/355ae7b9-d689-4093-aedd-eeff4fd8a323

import Mathlib
import Definitions.hex_32.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalar
import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalarStatement
import Theorems.hex_be.hex_13.Thm_GlobalTheory_eigenCoord_top_of_triangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (g : ℕ) (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), (∀ τ (i : Fin (Dw.mult τ)), ∃ cf : Fin (Dw.mult τ) → ℂ, IsUnit (cf i) ∧ (∀ j, i < j → cf j = 0) ∧ eb e τ i = h (∑ j, cf j • eb e τ j)) → ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), (∀ j, j ≤ i) → ∃ y : ℂ, ∀ w, h w (e.symm ⟨τ, i⟩) = y * w (e.symm ⟨τ, i⟩) := by
  first | exact @GlobalTheory.eigenCoord_top_of_triangular | exact GlobalTheory.eigenCoord_top_of_triangular | (intros; apply GlobalTheory.eigenCoord_top_of_triangular <;> assumption)
end _root_.GlobalTheory.T
