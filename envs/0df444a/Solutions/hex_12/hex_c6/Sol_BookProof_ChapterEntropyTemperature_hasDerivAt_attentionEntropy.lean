-- Prove2me | solution 1 for BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:03:35.379584+00:00
-- url     : https://prove2.me/submissions/04cfbf24-164f-4ee2-91ce-dcd4126949d8

-- Generated from ChapterEntropyTemperature.lean — solution of BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy
import Mathlib
import Definitions.hex_97.hex_db.Def_ChapterEntropyTemperature
import Theorems.hex_9e.hex_8c.Thm_BookProof_ChapterEntropyTemperature_attentionEntropy_eq
import Theorems.hex_6e.hex_1d.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_logPartition
import Theorems.hex_70.hex_14.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_meanScore
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation
open BookProof.ChapterEntropyTemperature



open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun b : ℝ => attentionEntropy b s) (-(beta * varScore beta s)) beta := by

  have hrepr : (fun b : ℝ => attentionEntropy b s)
      = fun b : ℝ => logPartition b s - b * meanScore b s :=
    funext fun b => attentionEntropy_eq b s i
  rw [hrepr]
  have hlog := hasDerivAt_logPartition beta s i
  have hmean := hasDerivAt_meanScore beta s i
  have hprod : HasDerivAt (fun b : ℝ => b * meanScore b s)
      (1 * meanScore beta s + beta * varScore beta s) beta := by
    convert (hasDerivAt_id beta).mul hmean using 1 <;> (first | rfl | simp)
  have := hlog.sub hprod
  refine this.congr_deriv ?_
  ring
