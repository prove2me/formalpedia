-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.closed_Bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:52.681129+00:00
-- url     : https://prove2.me/submissions/9058b29c-2118-40f5-89b7-af4e07dcf7a1

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_8d.hex_c9.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_mem_Bk
import Theorems.hex_ef.hex_88.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hE : MUnits A p E) (r : Fin n) : Closed E (Bk E r) := fun i j hij => by
  simp only [mem_Bk]
  exact ⟨fun h => E_ne hE h hij, fun h => E_ne hE h (hE.2.2.2.1 i j hij)⟩
end LateralTheory.DivDb.UnitFactorizationTheorem
