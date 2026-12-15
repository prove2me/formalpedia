-- Prove2me | Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsNoetherianBaseLink
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsNoetherianBaseLink
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:31.138147+00:00
-- url     : https://prove2.me/theorems/3f368522-671e-503e-a43f-bcc3ecf26370
-- title:
--   Exists Noetherian Base Link
-- statement:
--   Definitions and structural lemmas for Exists Noetherian Base Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsNoetherianBaseLink.lean

import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel UpperTheory.QO
namespace UpperTheory.BaseNoeth
variable {p : ℕ} [Fact p.Prime]
end UpperTheory.BaseNoeth


