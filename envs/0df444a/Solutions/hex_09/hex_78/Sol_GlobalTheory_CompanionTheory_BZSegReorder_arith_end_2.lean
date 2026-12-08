-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZSegReorder.arith_end
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:13:12.692703+00:00
-- url     : https://prove2.me/submissions/51c9f544-6f2a-40cc-af12-18f25bb6f30a

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
theorem solution {a b h : ℕ} (hab : a < b) (hb : b < h) :
    a + (b - a - 1) < b ∧ a + 1 < h ∧ b - (b - a - 1) = a + 1 ∧ a < b - (b - a - 1) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
