-- Prove2me | Definitions.hex_d4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedDescendFiniteEtaleExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedDescendFiniteEtaleExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:42:30.300547+00:00
-- url     : https://prove2.me/theorems/d4465dcc-44d8-5d67-a37b-f35ac21dafe0
-- title:
--   Frame Carried Descend Finite Etale Extension
-- statement:
--   Definitions and structural lemmas for Frame Carried Descend Finite Etale Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCarriedDescendFiniteEtaleExtension.lean

import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_74.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameOfSectionUnitsOnClosedFibre
import Definitions.hex_77.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocalBaseChangeOfProperProperties
import Definitions.hex_29.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActsTransitivelyFibresFlatBaseChangeStatement
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoefficientsDescendFiniteFreeAffineOpenStatement
import Definitions.hex_28.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameCoefficientUnitGermsFiniteFreeStatement
import Definitions.hex_09.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedSectionOfFrameCarriedAlongLiftsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


