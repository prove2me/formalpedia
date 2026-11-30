-- Prove2me | solution 1 for GlobalTheory.MomOne.ScaledQuot.inOK_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:43.432864+00:00
-- url     : https://prove2.me/submissions/c7508d85-b40e-4700-9396-4030a1125733

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_6b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPolesStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_75.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ScaledThetaTranslationQuotientElliptic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ScaledQuot
namespace GlobalTheory.MomOne.ScaledQuot
theorem _root_.solution (d s : ℕ) {l : ℂ} (hl : InOK d l) : InOK d ((s : ℂ) * l) := by
  obtain ⟨u, v, rfl⟩ := hl
  exact ⟨s * u, s * v, by push_cast; ring⟩
end GlobalTheory.MomOne.ScaledQuot
