-- Prove2me | solution 1 for GlobalTheory.T.exists_unimodular_to_basis_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:25:08.14626+00:00
-- url     : https://prove2.me/submissions/e5641e57-6f74-4d0e-a7ec-4d9efb975713

import Mathlib
import Definitions.hex_6d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularToBasisVector
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_b2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularToBasisVectorStatement
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_2d.hex_c7.Thm_GlobalTheory_column_unit_entry_to_first_basis_vector
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {r : ℕ} (a : Fin (r+1) → R) (l0 : Fin (r+1)), IsUnit (a l0) → ∃ Q : GL (Fin (r+1)) R, (Q : Matrix (Fin (r+1)) (Fin (r+1)) R).mulVec a = (Pi.single 0 1 : Fin (r+1) → R) := by
  first | exact @GlobalTheory.column_unit_entry_to_first_basis_vector | exact GlobalTheory.column_unit_entry_to_first_basis_vector | (intros; apply GlobalTheory.column_unit_entry_to_first_basis_vector <;> assumption)
end _root_.GlobalTheory.T
