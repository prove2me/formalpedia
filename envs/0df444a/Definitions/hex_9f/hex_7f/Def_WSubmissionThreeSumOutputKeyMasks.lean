-- Prove2me | Definitions.hex_9f.hex_7f.Def_WSubmissionThreeSumOutputKeyMasks
-- name    : WSubmissionThreeSumOutputKeyMasks
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:41:18.452181+00:00
-- url     : https://prove2.me/theorems/9f7f64b9-2196-5eda-8aa9-3a11f165443b
-- title:
--   W module Submission.ThreeSum.OutputKeyMasks
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_92.hex_d0.Def_WSubmissionThreeSumGlobalKeyEnumeration
import Definitions.hex_81.hex_8e.Def_WSubmissionThreeSumBlockCoefficientRows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Local output keys from ordinary stored masks and coefficient rows

This identifies the two nonnegative masked sums used by the imperative
local-key program with the unchanged signed `GlobalEncoding.rawOutput`.
-/

namespace ThreeSum.OutputKeyMasks

open GlobalEncoding LocalHashMoments LocalCoverBounds
open OneHotMask SubsetAddress
open scoped BigOperators

theorem extend_zero (L : ℕ) : extend (fun _ : Fin L => 0)=(fun _ : ℕ => 0) := by
  funext i
  simp [extend]

theorem eval_outside {L : ℕ} (Q : Finset (Fin L)) (w : Fin L → ℕ) :
    (eval (extend w) (fun _ => 0) L (subsetMask Q) : ℤ) =
      ∑ i : Fin L, if i ∈ Q then (0 : ℤ) else (w i : ℤ) := by
  rw [← extend_zero L,eval_subsetMask]
  push_cast
  rfl

theorem eval_difference {h L : ℕ} (w : Weight L (LocalField h))
    (Q : Finset (Fin L)) :
    (eval (extend fun i => (w (i,true)).val) (fun _ => 0) L (subsetMask Q) : ℤ)-
      (eval (extend fun i => (w (i,false)).val) (fun _ => 0) L (subsetMask Q) : ℤ)
      = rawOutput w Q := by
  rw [eval_outside,eval_outside,← Finset.sum_sub_distrib]
  unfold rawOutput
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ Q <;> simp [hi]

theorem mapRow_eq {h : ℕ} (b : Bool) (o : Occurrence h) :
    BlockCoefficientRows.mapRow h b o.val =
      extend (fun i : Fin (512*h) => (mapAt h o (i,b)).val) := by
  simp only [BlockCoefficientRows.mapRow,o.isLt,dite_true]

theorem indexed_blockKey {h : ℕ} (o : Occurrence h)
    (i : Fin ((512*h).choose (2*h))) :
    (eval (BlockCoefficientRows.mapRow h true o.val) (fun _ => 0) (512*h)
      (LocalMaskGraph.maskAt (512*h) (2*h) i.val) : ℤ)-
      (eval (BlockCoefficientRows.mapRow h false o.val) (fun _ => 0) (512*h)
      (LocalMaskGraph.maskAt (512*h) (2*h) i.val) : ℤ) =
      blockKey (o,GlobalKeyEnumeration.layerRecord h i) := by
  rw [mapRow_eq,mapRow_eq,← LocalMaskGraph.subsetMask_setAt i.isLt,eval_difference]
  rfl

end ThreeSum.OutputKeyMasks
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


