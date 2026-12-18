-- Prove2me | Definitions.hex_1c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:42:04.857364+00:00
-- url     : https://prove2.me/theorems/1c238c16-8e4a-51c9-b1d2-da8b10b56527
-- title:
--   Exists Unitary Uniformisation Base Change Injective
-- statement:
--   Definitions and structural lemmas for Exists Unitary Uniformisation Base Change Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryUniformisationBaseChangeInjective.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPullbackLocalMap
import Definitions.hex_55.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfPsiOn
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep
noncomputable section
namespace GlobalTheory.USepBC
end GlobalTheory.USepBC


