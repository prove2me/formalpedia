-- Prove2me | Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelClassifiedAtPrimeSpreadsBasicOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelClassifiedAtPrimeSpreadsBasicOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:48.175106+00:00
-- url     : https://prove2.me/theorems/98e09302-7454-5f6b-9212-2be8e4e864c5
-- title:
--   Siegel Classified At Prime Spreads Basic Open
-- statement:
--   Definitions and structural lemmas for Siegel Classified At Prime Spreads Basic Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelClassifiedAtPrimeSpreadsBasicOpen.lean

import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_9f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAwaySpreadPointLocalizationAtPrimeStatement
import Definitions.hex_e6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadOfPullbacksStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegSpread
end GlobalTheory.SiegSpread


