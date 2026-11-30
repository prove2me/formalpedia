-- Prove2me | solution 1 for GlobalTheory.PlaceProj.red_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:24:35.583863+00:00
-- url     : https://prove2.me/submissions/d12dd7d9-76e8-418a-9cc2-7d2b6aa42a77

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace GlobalTheory.PlaceProj
theorem _root_.solution {ψ φ : O →+* C} (hψ : ∀ x, V.Ge 0 (ψ x)) (hφ : ∀ x, V.Ge 0 (φ x)) (x y : O) :
    red ψ hψ x = red φ hφ y ↔ V.MM (ψ x - φ y) := Ideal.Quotient.eq
end GlobalTheory.PlaceProj
