-- Prove2me | Definitions.hex_62.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaInductiveStep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaInductiveStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:04:30.715578+00:00
-- url     : https://prove2.me/theorems/62abaf84-e6e8-5164-94a6-af77610c8ecb
-- title:
--   Arith Height Projection Formula Inductive Step
-- statement:
--   Definitions and structural lemmas for Arith Height Projection Formula Inductive Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHeightProjectionFormulaInductiveStep.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntegralPullMulDegreeStatement
import Definitions.hex_c7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTopPowerPullbackSmallerDimEqZeroStatement
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbientStatement
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointClosureDimLeAndResidueDegreeNeZeroIffStatement
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
import Definitions.hex_3e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantRestrictionPointClosuresStatement
import Definitions.hex_3c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMultPullbackRationalSectionPushforwardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
noncomputable section
open GlobalTheory.TwistTop
namespace GlobalTheory.ProjStep
end GlobalTheory.ProjStep
namespace GlobalTheory.ProjStep
end GlobalTheory.ProjStep


