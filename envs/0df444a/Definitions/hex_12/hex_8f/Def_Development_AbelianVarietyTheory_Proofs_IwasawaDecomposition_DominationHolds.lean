-- Prove2me | Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominationHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominationHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:49.184335+00:00
-- url     : https://prove2.me/theorems/128f79b2-be79-5e18-b354-76251186888e
-- title:
--   Domination Holds
-- statement:
--   Definitions and structural lemmas for Domination Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominationHolds.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOnLocalizedModelStatement
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomTrans
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHoldsStatement
import Definitions.hex_ce.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHoldsStatement
import Definitions.hex_72.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHoldsStatement
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
import Definitions.hex_85.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueSt
import Definitions.hex_4c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAmpleCoverLevelsStatement
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.DomModels
end GlobalTheory.DomModels


