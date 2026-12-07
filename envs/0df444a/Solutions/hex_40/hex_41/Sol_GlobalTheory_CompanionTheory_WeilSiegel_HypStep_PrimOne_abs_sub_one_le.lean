-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne.abs_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:27.817963+00:00
-- url     : https://prove2.me/submissions/17fde20f-f1a0-4392-81bc-e2c3bf7883a0

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_99.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMeasurableSetPrimV
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
import Definitions.hex_98.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatStabOfIntegral
import Definitions.hex_85.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicRankOneGlobalVolume
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne
theorem _root_.solution {P L : ℝ≥0∞} {r A : ℝ} (hr : 0 ≤ r) (hL : L < ⊤) (hPL : P ≤ L)
    (h : L ≤ P + ENNReal.ofReal (2 * r) * L) (hA : |L.toReal - 1| ≤ A) :
    |P.toReal - 1| ≤ |L.toReal - 1| + 2 * (1 + A) * r := by
  have hP : P < ⊤ := lt_of_le_of_lt hPL hL
  have h1 : P.toReal ≤ L.toReal := ENNReal.toReal_mono hL.ne hPL
  have h2 : L.toReal ≤ P.toReal + 2 * r * L.toReal := by
    have hfin : P + ENNReal.ofReal (2 * r) * L ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hP.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.ne⟩
    have := ENNReal.toReal_mono hfin h
    rwa [ENNReal.toReal_add hP.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : L.toReal ≤ 1 + A := by
    have := (abs_le.1 hA).2
    linarith
  have h4 : 2 * r * L.toReal ≤ 2 * (1 + A) * r := by
    have : 2 * r * L.toReal ≤ 2 * r * (1 + A) := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h5 : |P.toReal - L.toReal| ≤ 2 * (1 + A) * r := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 * r) (ENNReal.toReal_nonneg (a := L))]
  calc |P.toReal - 1| = |(P.toReal - L.toReal) + (L.toReal - 1)| := by ring_nf
    _ ≤ |P.toReal - L.toReal| + |L.toReal - 1| := abs_add_le _ _
    _ ≤ |L.toReal - 1| + 2 * (1 + A) * r := by linarith
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne
