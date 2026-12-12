-- Prove2me | Definitions.hex_41.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianLocusNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianLocusNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:47.332436+00:00
-- url     : https://prove2.me/theorems/41ad68e6-bbd1-5e66-992a-06437bdeeae9
-- title:
--   Semi Abelian Extension Abelian Locus Nonempty
-- statement:
--   Definitions and structural lemmas for Semi Abelian Extension Abelian Locus Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianExtensionAbelianLocusNonempty.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_58.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializes
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.ZHAbLocusNonempty
end GlobalTheory.ZHAbLocusNonempty


