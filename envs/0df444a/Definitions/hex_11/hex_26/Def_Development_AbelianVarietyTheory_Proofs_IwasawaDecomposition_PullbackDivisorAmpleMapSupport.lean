-- Prove2me | Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackDivisorAmpleMapSupport
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackDivisorAmpleMapSupport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:55:35.143194+00:00
-- url     : https://prove2.me/theorems/1126791f-4f0d-5202-9018-c301b20bdd19
-- title:
--   Pullback Divisor Ample Map Support
-- statement:
--   Definitions and structural lemmas for Pullback Divisor Ample Map Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackDivisorAmpleMapSupport.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_88.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupSeparated
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmIsLBOfAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_de.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteFiberAmpleTorsionStatement
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleTrivialOnFibersStatement
import Definitions.hex_dc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorTrivialOnFibersStatement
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
namespace GlobalTheory.BlowQF
end GlobalTheory.BlowQF


