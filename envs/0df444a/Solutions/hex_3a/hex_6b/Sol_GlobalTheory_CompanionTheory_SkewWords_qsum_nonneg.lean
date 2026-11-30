-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.qsum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:06.375156+00:00
-- url     : https://prove2.me/submissions/95caef6f-64a9-4b8a-b397-072da59a32e8

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.SkewWords
theorem _root_.solution (m : ℕ) (u : V) : 0 ≤ qsum X m u := sum_nonneg fun _ _ => norm_nonneg _
end GlobalTheory.CompanionTheory.SkewWords
