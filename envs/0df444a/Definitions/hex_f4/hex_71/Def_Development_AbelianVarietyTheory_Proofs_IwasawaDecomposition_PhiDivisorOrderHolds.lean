-- Prove2me | Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:18.751566+00:00
-- url     : https://prove2.me/theorems/f4712257-5de5-5a66-90e7-d60f004ee301
-- title:
--   Phi Divisor Order Holds
-- statement:
--   Definitions and structural lemmas for Phi Divisor Order Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorOrderHolds.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnConesStatement
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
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
namespace GlobalTheory.TorRef.PhiDivO
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.TorRef.PhiDivO
namespace GlobalTheory.TorRef.PhiDivO
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.TorRef.PhiDivO


