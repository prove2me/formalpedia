-- Prove2me | solution 1 for GlobalTheory.T.glued_lattice_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:51.253469+00:00
-- url     : https://prove2.me/submissions/9135d0b5-4b96-4afc-a63e-0ec94092cef5

import Mathlib
import Definitions.hex_10.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndex
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndexStatement
import Theorems.hex_3a.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_Comm_glued_commensurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (T : FinitePlace L → Matrix (Fin n) (Fin n) L), (∀ v, (T v).det ≠ 0) → {v : FinitePlace L | ¬ UnitAt v (T v)}.Finite → (glued T).toAddSubgroup.relIndex (frame (1 : Matrix (Fin n) (Fin n) L)).toAddSubgroup ≠ 0 ∧ (frame (1 : Matrix (Fin n) (Fin n) L)).toAddSubgroup.relIndex (glued T).toAddSubgroup ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.glued_commensurable | exact GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.glued_commensurable | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.glued_commensurable <;> assumption)
end _root_.GlobalTheory.T
