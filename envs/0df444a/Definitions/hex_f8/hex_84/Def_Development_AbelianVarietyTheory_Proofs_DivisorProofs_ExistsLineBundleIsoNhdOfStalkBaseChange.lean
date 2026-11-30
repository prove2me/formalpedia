-- Prove2me | Definitions.hex_f8.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNhdOfStalkBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNhdOfStalkBaseChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:27:33.639403+00:00
-- url     : https://prove2.me/theorems/f884323f-c0e7-4bfd-a70a-122c882889a8
-- title:
--   Exists Line Bundle Iso Nhd Of Stalk Base Change
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Iso Nhd Of Stalk Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleIsoNhdOfStalkBaseChange.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.StalkLBIso
set_option backward.isDefEq.respectTransparency false
end GlobalTheory.StalkLBIso


