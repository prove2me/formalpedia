-- Prove2me | Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitsOfModuliPointHaveIsomorphicProportionalLat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitsOfModuliPointHaveIsomorphicProportionalLat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:49:59.802389+00:00
-- url     : https://prove2.me/theorems/5359351b-0959-544f-ba7b-c5570e923db4
-- title:
--   Traits Of Moduli Point Have Isomorphic Proportional Lat
-- statement:
--   Definitions and structural lemmas for Traits Of Moduli Point Have Isomorphic Proportional Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitsOfModuliPointHaveIsomorphicProportionalLat.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonSemiAbelianPullbackTwoUnitaryTraitsStatement
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationBaseChangeCompleteDvrStatement
import Definitions.hex_81.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationsCharacterIsoAssociatedCoordStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc Formalism.L2.Pj
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc.TraitUniq
end GlobalTheory.UPoinc.TraitUniq


