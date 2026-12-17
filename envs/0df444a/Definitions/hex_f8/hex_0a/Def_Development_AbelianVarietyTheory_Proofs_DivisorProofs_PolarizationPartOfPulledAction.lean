-- Prove2me | Definitions.hex_f8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:00.108571+00:00
-- url     : https://prove2.me/theorems/f80a618e-0954-5890-934a-9a8fd8ca1c35
-- title:
--   Polarization Part Of Pulled Action
-- statement:
--   Definitions and structural lemmas for Polarization Part Of Pulled Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationPartOfPulledAction.lean

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_ce.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLiftOfGeometricPointStatement
import Definitions.hex_b2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionPolarizationPartStatement
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PolPoint
open IsLocalRing
end GlobalTheory.PolPoint


