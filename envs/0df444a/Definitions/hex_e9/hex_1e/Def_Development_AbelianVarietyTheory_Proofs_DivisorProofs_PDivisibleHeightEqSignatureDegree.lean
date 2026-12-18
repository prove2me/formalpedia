-- Prove2me | Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:33.211409+00:00
-- url     : https://prove2.me/theorems/e91e37e6-138e-5c92-bc9b-db1fe1f19bb2
-- title:
--   PDivisible Height Eq Signature Degree
-- statement:
--   Definitions and structural lemmas for PDivisible Height Eq Signature Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleHeightEqSignatureDegree.lean

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Closed
end GlobalTheory.GroupBplus.Closed


