-- Prove2me | Definitions.hex_2f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CdvrExtSt
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CdvrExtSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:06:44.276179+00:00
-- url     : https://prove2.me/theorems/2faa0ba2-70ef-5b20-aa85-8e92720461b9
-- title:
--   Cdvr Ext St
-- statement:
--   Definitions and structural lemmas for Cdvr Ext St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/CdvrExtSt.lean

import Mathlib
import Definitions.hex_d2.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FinExtIn
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PlaceExtField
end GlobalTheory.PlaceExtField


