-- Prove2me | solution 2 for BookProof.ChapterSequentialBayes.posterior_eq_bayesUpdate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:57:32.858746+00:00
-- url     : https://prove2.me/submissions/0ea1b904-20fb-4a54-bf30-408b20a6ead8

-- Generated from ChapterSequentialBayes.lean — theorem BookProof.ChapterSequentialBayes.posterior_eq_bayesUpdate
import Mathlib
import Definitions.hex_07.hex_25.Def_ChapterSequentialBayes
import Definitions.hex_54.hex_63.Def_ChapterBayesInference
open BookProof.ChapterBayesInference
open BookProof.ChapterSequentialBayes


open scoped BigOperators


variable {X : Type*} [Fintype X]
theorem solution {Y : Type*}
    (prior : X → ℝ) (L : X → Y → ℝ) (y : Y) :
    BookProof.ChapterBayesInference.posterior prior L y = bayesUpdate prior (fun x => L x y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
