-- Prove2me | Definitions.hex_d1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:03:14.907004+00:00
-- url     : https://prove2.me/theorems/d1ebcdb8-2ac7-5209-9622-c4f17a585df3
-- title:
--   Toric Charts Polarized Model
-- statement:
--   Definitions and structural lemmas for Toric Charts Polarized Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricChartsPolarizedModel.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_f7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushInvertibleOfHasTheta
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_84.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothModeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.FanTheta
end GlobalTheory.FanTheta


