-- Prove2me | Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreSemiAbelianEndoTorsionExtend
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreSemiAbelianEndoTorsionExtend
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:10:06.072942+00:00
-- url     : https://prove2.me/theorems/c7c36db6-4b5c-5eba-bf93-ef45d4e55e14
-- title:
--   Generic Fibre Semi Abelian Endo Torsion Extend
-- statement:
--   Definitions and structural lemmas for Generic Fibre Semi Abelian Endo Torsion Extend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreSemiAbelianEndoTorsionExtend.lean

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_06.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatEnd
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8
noncomputable section
namespace GlobalTheory.Poinc.FibLat
end GlobalTheory.Poinc.FibLat


