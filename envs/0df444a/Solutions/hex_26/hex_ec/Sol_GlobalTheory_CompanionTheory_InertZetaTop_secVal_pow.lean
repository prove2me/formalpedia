-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertZetaTop.secVal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:43.544217+00:00
-- url     : https://prove2.me/submissions/193c56b2-0461-4bab-8ff2-14239ca52eb6

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_2e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumSpherical
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Definitions.hex_41.hex_48.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_FractionExistsOfSmithStatement
import Definitions.hex_de.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExistsStatement
import Definitions.hex_3c.hex_98.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_AdditiveVectorExistsStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DualPairingExistsStatement
import Definitions.hex_19.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SpanEqualityStatement
import Definitions.hex_46.hex_89.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFactsStatement
import Definitions.hex_2d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_PointwiseOfSpanHeisenbergStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmithStatement
import Definitions.hex_27.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_TraceIndexFormulaStatement
import Definitions.hex_9f.hex_da.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallCornerOfHeisenbergDualStatement
import Definitions.hex_f4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CountOfHeisenbergIndexStatement
import Definitions.hex_81.hex_73.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LeviDecompositionExistsStatement
import Definitions.hex_26.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetSurjectiveOfLeviStatement
import Definitions.hex_92.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetInjectiveStatement
import Definitions.hex_b9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalTransitiveOfLeviStatement
import Definitions.hex_86.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallRankBoundStatement
import Definitions.hex_2b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetIntegralStatement
import Definitions.hex_c1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DoubleCosetSwapStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GeneratingFunctionIdentityStatement
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_RecursionIdentityStatement
import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
import Theorems.hex_42.hex_1f.Thm_Formalism_UG_P_fSatake_ord_zpow
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix MeasureTheory GlobalTheory.SatakeWeyl GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables GlobalTheory GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZetaTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {q n : ℕ}
namespace GlobalTheory.CompanionTheory.InertZetaTop
theorem _root_.solution {ϖ : Lˣ} (hU : IsUnramInv (ϖ : L) σ q) (χ : Lˣ →* ℂˣ) (s : ℂ) (k : ℕ) :
    secVal q χ (s + (n : ℂ) / 2) (ϖ ^ k) = varX q n (χ ϖ) s ^ k := by
  have h := P.fSatake_ord_zpow hU.2.2.2.1 (k : ℤ)
  rw [zpow_natCast] at h
  rw [secVal, Units.val_pow_eq_pow_val, h, map_pow, Units.val_pow_eq_pow_val, varX, mul_pow, ← Complex.cpow_nat_mul]
  congr 2
  push_cast
  ring
end GlobalTheory.CompanionTheory.InertZetaTop
