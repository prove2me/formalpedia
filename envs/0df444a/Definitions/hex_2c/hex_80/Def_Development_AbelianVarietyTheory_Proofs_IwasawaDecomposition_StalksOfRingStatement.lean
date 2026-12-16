-- Prove2me | Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:04:40.745551+00:00
-- url     : https://prove2.me/theorems/2c801c99-47df-569b-938c-6569787dd544
-- title:
--   Stalks Of Ring Statement
-- statement:
--   Definitions and structural lemmas for Stalks Of Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalksOfRingStatement.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.FibreChart
open scoped TensorProduct
end GlobalTheory.FibreChart
namespace GlobalTheory.FibreChart
open scoped TensorProduct
end GlobalTheory.FibreChart


