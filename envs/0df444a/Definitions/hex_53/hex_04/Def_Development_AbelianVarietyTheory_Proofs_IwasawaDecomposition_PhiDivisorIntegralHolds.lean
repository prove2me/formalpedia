-- Prove2me | Definitions.hex_53.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:31:33.482032+00:00
-- url     : https://prove2.me/theorems/5304ef98-e186-541e-9b07-0ce6b8c940fb
-- title:
--   Phi Divisor Integral Holds
-- statement:
--   Definitions and structural lemmas for Phi Divisor Integral Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorIntegralHolds.lean

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_4c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormNonnegStatement
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBoundStatement
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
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


