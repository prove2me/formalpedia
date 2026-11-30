-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveSymm.sm_dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:41:18.957494+00:00
-- url     : https://prove2.me/submissions/dc7c9b66-32c7-4ca8-b413-7287ea0e1425

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_smooth_deriv_gen
import Theorems.hex_1b.hex_a1.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_isOpen_GLs
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_isOpen_GLs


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
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveSymm
theorem _root_.solution {a : ℝ → Mat n → V} (h : Sm a) : Sm (dt a) :=
  (smooth_deriv_gen a (isOpen_GLs n) h).1
end GlobalTheory.CompanionTheory.WaveMult.WaveSymm
