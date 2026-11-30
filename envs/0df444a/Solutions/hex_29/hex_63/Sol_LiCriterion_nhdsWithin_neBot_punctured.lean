-- Prove2me | solution 1 for LiCriterion.nhdsWithin_neBot_punctured
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:05.214029+00:00
-- url     : https://prove2.me/submissions/6dbafe2e-3d99-4688-9fdd-8a1b4df33d46

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (z0 : ℂ) : NeBot (𝓝[≠] z0) := by
  refine (nhdsWithin_neBot).2 ?_
  intro t ht
  rcases Metric.mem_nhds_iff.1 ht with ⟨r, hrpos, hrball⟩
  refine ⟨z0 + (r / 2 : ℝ), ?_⟩
  constructor
  · refine hrball ?_
    have hdist : dist (z0 + (r / 2 : ℝ)) z0 = |r| / 2 := by
      simp [dist_eq_norm]
    have : dist (z0 + (r / 2 : ℝ)) z0 < r := by
      have hrabs : |r| = r := abs_of_pos hrpos
      simpa [hdist, hrabs] using (half_lt_self hrpos)
    exact this
  · have hrhalf_ne : (r / 2 : ℝ) ≠ 0 := ne_of_gt (half_pos hrpos)
    intro h
    have : ((r / 2 : ℝ) : ℂ) = 0 := by
      have := congrArg (fun w : ℂ => w - z0) h
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    exact hrhalf_ne (by simpa using congrArg Complex.re this)
end LiCriterion
