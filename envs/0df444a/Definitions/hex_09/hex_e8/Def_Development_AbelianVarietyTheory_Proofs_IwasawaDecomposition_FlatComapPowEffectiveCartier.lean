-- Prove2me | Definitions.hex_09.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatComapPowEffectiveCartier
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatComapPowEffectiveCartier
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T17:26:53.036859+00:00
-- url     : https://prove2.me/theorems/09e8b224-4651-512b-89be-c89859d54b21
-- title:
--   Flat Comap Pow Effective Cartier
-- statement:
--   Definitions and structural lemmas for Flat Comap Pow Effective Cartier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatComapPowEffectiveCartier.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EffCartierComapOfDisjoint
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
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
namespace GlobalTheory
end GlobalTheory


