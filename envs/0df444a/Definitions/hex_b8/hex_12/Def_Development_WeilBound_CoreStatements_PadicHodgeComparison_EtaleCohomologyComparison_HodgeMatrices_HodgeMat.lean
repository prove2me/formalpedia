-- Prove2me | Definitions.hex_b8.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeMatrices_HodgeMat
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeMatrices_HodgeMat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:44.062337+00:00
-- url     : https://prove2.me/theorems/b8124475-7524-5845-a47f-5b735cce44b4
-- title:
--   Hodge Mat
-- statement:
--   Definitions and structural lemmas for Hodge Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeMatrices/HodgeMat.lean

import Mathlib
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_HTSpecAllHodge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions.Loc GlobalTheory.HTLink
namespace CrystallineSemistableComparison.Jump
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {X X' : Scheme.{0}} {q : X ⟶ Sp ↥K.1} {q' : X' ⟶ Sp ↥K.1} {n : ℕ}
end CrystallineSemistableComparison.Jump
end


