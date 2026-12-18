-- Prove2me | Definitions.hex_8c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactors
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:57:51.20771+00:00
-- url     : https://prove2.me/theorems/8cac9e79-b999-5247-bc36-00fc968205e8
-- title:
--   Exists Trait Finite Extension Classical Point Factors
-- statement:
--   Definitions and structural lemmas for Exists Trait Finite Extension Classical Point Factors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitFiniteExtensionClassicalPointFactors.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_7e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVR
import Definitions.hex_52.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamification
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_c8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBallEqOfIntegralDvr
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicMemRangeCompleteDvrPadicAlgClStatement
import Definitions.hex_6c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionCompleteDvrPadicAlgClStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TraitExtLab
end GlobalTheory.TraitExtLab


