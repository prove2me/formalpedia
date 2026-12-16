-- Prove2me | Definitions.hex_e5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupIsoAbelianPartCharacterIsos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupIsoAbelianPartCharacterIsos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:48:49.107738+00:00
-- url     : https://prove2.me/theorems/e5113175-0573-50a9-ae22-fa0c013e7086
-- title:
--   Uniformised Group Iso Abelian Part Character Isos
-- statement:
--   Definitions and structural lemmas for Uniformised Group Iso Abelian Part Character Isos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupIsoAbelianPartCharacterIsos.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroups
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinatesCompareNormalisedGenerators
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstant
import Definitions.hex_b5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomInducedMapsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
open GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.TInj
end GlobalTheory.TInj


