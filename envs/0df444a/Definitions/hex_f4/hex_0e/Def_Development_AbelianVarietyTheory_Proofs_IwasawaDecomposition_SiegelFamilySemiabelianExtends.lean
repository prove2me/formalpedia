-- Prove2me | Definitions.hex_f4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilySemiabelianExtends
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilySemiabelianExtends
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:55:27.424242+00:00
-- url     : https://prove2.me/theorems/f40e1831-cbe8-5a44-b76f-c2e1d9128d61
-- title:
--   Siegel Family Semiabelian Extends
-- statement:
--   Definitions and structural lemmas for Siegel Family Semiabelian Extends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilySemiabelianExtends.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_e3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoDetAffDetOm
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroEssFiniteTypeStalk
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
namespace GlobalTheory.SiegLoc
end GlobalTheory.SiegLoc


