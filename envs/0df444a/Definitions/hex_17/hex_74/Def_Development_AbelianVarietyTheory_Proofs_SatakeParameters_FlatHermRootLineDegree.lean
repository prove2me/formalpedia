-- Prove2me | Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:23:21.416317+00:00
-- url     : https://prove2.me/theorems/17749a3f-e61c-5fbf-a304-ff40030c2a47
-- title:
--   Flat Herm Root Line Degree
-- statement:
--   Definitions and structural lemmas for Flat Herm Root Line Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FlatHermRootLineDegree.lean

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.PD.PullMap
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
variable {k : Type} [Field k] {E E' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
end GlobalTheory.PD.PullMap
namespace GlobalTheory.PD
end GlobalTheory.PD


