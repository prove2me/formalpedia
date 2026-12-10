-- Prove2me | Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionUnique
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:51:56.36395+00:00
-- url     : https://prove2.me/theorems/e71d10fa-8ad0-51f8-836a-a8b1d334b7c4
-- title:
--   Dvr Arc Extension Unique
-- statement:
--   Definitions and structural lemmas for Dvr Arc Extension Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionUnique.lean

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_ed.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLocalExtension
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open scoped CategoryTheory.Obj
namespace GlobalTheory.MemberUnif
end GlobalTheory.MemberUnif


