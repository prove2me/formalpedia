-- Prove2me | Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReordEqConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReordEqConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:34.396787+00:00
-- url     : https://prove2.me/theorems/ea1d7cec-8c7f-5681-9723-2f6553997543
-- title:
--   Reord Eq Conj
-- statement:
--   Definitions and structural lemmas for Reord Eq Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReordEqConj.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
namespace GlobalTheory.ColumnMultSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def permUnit (κ : Type) [CommRing κ] {r : ℕ} (π : Equiv.Perm (Fin r)) : GL (Fin r) κ where
  val := π.toPEquiv.toMatrix
  inv := π.symm.toPEquiv.toMatrix
  val_inv := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  inv_val := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
end GlobalTheory.ColumnMultSum
end


