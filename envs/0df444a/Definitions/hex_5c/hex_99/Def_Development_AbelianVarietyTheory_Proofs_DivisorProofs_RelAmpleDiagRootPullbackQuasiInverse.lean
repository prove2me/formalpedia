-- Prove2me | Definitions.hex_5c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagRootPullbackQuasiInverse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagRootPullbackQuasiInverse
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:32:50.273485+00:00
-- url     : https://prove2.me/theorems/5c998c9a-0ae2-5577-9a55-61c3479437ef
-- title:
--   Rel Ample Diag Root Pullback Quasi Inverse
-- statement:
--   Definitions and structural lemmas for Rel Ample Diag Root Pullback Quasi Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleDiagRootPullbackQuasiInverse.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_fc.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmplePullOfIsFinite
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteEtaleSurjectiveOfIsQuasiInv
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
namespace GlobalTheory.UPel.HT.ES
open GlobalTheory.CechPic
end GlobalTheory.UPel.HT.ES


