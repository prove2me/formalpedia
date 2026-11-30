-- Prove2me | solution 1 for GlobalTheory.Doubling.continuous_ioH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:26.131479+00:00
-- url     : https://prove2.me/submissions/3ead33a5-b245-43c6-ace7-541bc50dadeb

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Doubling_continuous_blkGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
namespace GlobalTheory.Doubling
theorem _root_.solution [TopologicalSpace R] : Continuous (ioH R σ h) := by
  rw [(isEmbedding_matHom R σ Q).continuous_iff]
  have e1 : (matHom R σ Q) ∘ (ioH R σ h) =
      (blkGL finSumFinEquiv) ∘ (Prod.map (matHom R σ J) (matHom R σ J)) :=
    funext fun x => matHom_ioH h x.1 x.2
  rw [e1]
  exact (continuous_blkGL _).comp
    ((isEmbedding_matHom R σ J).continuous.prodMap (isEmbedding_matHom R σ J).continuous)
end GlobalTheory.Doubling
