-- Prove2me | Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryIdealPowerMaps
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryIdealPowerMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:14:40.827243+00:00
-- url     : https://prove2.me/theorems/f292659a-9a54-5c1e-8f14-3ff292613f0f
-- title:
--   Boundary Ideal Power Maps
-- statement:
--   Definitions and structural lemmas for Boundary Ideal Power Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryIdealPowerMaps.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_2d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapMapPullbackFstLocalization
import Definitions.hex_99.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapMapEqOfLocallyGenerated
import Definitions.hex_20.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralAppOfUniversallyClosed
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenPowIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


