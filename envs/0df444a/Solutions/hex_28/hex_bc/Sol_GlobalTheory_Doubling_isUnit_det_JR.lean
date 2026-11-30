-- Prove2me | solution 1 for GlobalTheory.Doubling.isUnit_det_JR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:40:49.629052+00:00
-- url     : https://prove2.me/submissions/69e74a6c-9a59-4c2b-ba25-e284bae1e2a6

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts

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
theorem _root_.solution (hJ : J.det ≠ 0) : IsUnit (JR (F := F) R J).det := by
  have e1 : (JR (F := F) R J).det = inclR (F := F) R J.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rfl
  rw [e1]
  exact (isUnit_iff_ne_zero.2 hJ).map _
end GlobalTheory.Doubling
