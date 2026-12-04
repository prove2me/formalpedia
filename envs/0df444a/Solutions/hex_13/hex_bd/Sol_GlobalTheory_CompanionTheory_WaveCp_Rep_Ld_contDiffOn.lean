-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.Ld_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:55:39.033665+00:00
-- url     : https://prove2.me/submissions/acc3e697-b0d4-47d4-80e1-4c44bf01bd7a

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_48.hex_79.Thm_GlobalTheory_CompanionTheory_KerUniq_isOpen_GLs
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_CompanionTheory_RCalc_contDiffOn_fderiv_field
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveCp.Rep
theorem _root_.solution (X : Mat n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) :
    ContDiffOn ℝ ∞ (Ld X f) (GLs n) :=
  GlobalTheory.CompanionTheory.RCalc.contDiffOn_fderiv_field GlobalTheory.CompanionTheory.RCalc.isOpen_GLs hf (GlobalTheory.CompanionTheory.RCalc.mulL X)
end GlobalTheory.CompanionTheory.WaveCp.Rep
