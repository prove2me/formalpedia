-- Prove2me | Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:07:57.815771+00:00
-- url     : https://prove2.me/theorems/b26e0874-fa31-566c-a1f8-83282e2b13ca
-- title:
--   Exists Local Regular Fn Ordinary
-- statement:
--   Definitions and structural lemmas for Exists Local Regular Fn Ordinary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalRegularFnOrdinary.lean

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivityStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFormsRegularInConeStatement
import Definitions.hex_a5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPointStatement
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriodStatement
import Definitions.hex_ae.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentativeStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


