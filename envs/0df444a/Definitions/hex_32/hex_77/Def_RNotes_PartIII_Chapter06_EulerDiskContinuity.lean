-- Prove2me | Definitions.hex_32.hex_77.Def_RNotes_PartIII_Chapter06_EulerDiskContinuity
-- name    : RNotes_PartIII_Chapter06_EulerDiskContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:03:11.407607+00:00
-- url     : https://prove2.me/theorems/32775cf1-683a-5e25-a840-d8baa8ec763b
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EulerDiskContinuity
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EulerDiskContinuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EulerDiskContinuity of the rnote repository at 10f18208.

import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Cached compact-Banach-algebra leaf for the literal Euler product.
Exact source audit: Entry_6_4_3_EulerAnalytic at rnote 76bd3dc8, blob
d2d7a34f41cd280810aabc94f768b0333cac67ea, already has the same pointwise
nonvanishing argument, but labels its heavy holomorphic module UNCOMPILED.
We reuse its geometric bound and elementary factor argument here; the new
continuity route uses compact ContinuousMap products and does not import
DedekindEta, locally uniform products, or any coefficient-identity module.
-/

namespace RNotes.PartIII.Chapter06.EtaProductPhase
open Complex Set
open scoped Topology

/-- The literal Euler product is continuous on each compact subdisk. -/
theorem eulerProduct_continuousOn_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ContinuousOn eulerProduct (Metric.closedBall 0 r) := by
  letI : Nonempty (Metric.closedBall (0 : ℂ) r) := ⟨⟨0, by simpa using hr0⟩⟩
  let f : ℕ → C(Metric.closedBall (0 : ℂ) r, ℂ) := fun n =>
    ⟨fun q => -(q.val ^ (n + 1)), by fun_prop⟩
  have hs : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr)
  have hf : Summable (fun n => ‖f n‖) := by
    apply hs.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    apply (ContinuousMap.norm_le _ (pow_nonneg hr0 _)).mpr
    intro q
    change ‖-(q.val ^ (n + 1))‖ ≤ r ^ (n + 1)
    rw [norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Metric.mem_closedBall, dist_zero_right] using q.property) _
  have hp := multipliable_one_add_of_summable hf
  rw [continuousOn_iff_continuous_restrict]
  have he : (Metric.closedBall (0 : ℂ) r).domRestrict eulerProduct =
      (∏' n, (1 + f n)) := by
    funext q
    change (∏' n : ℕ, (1 - q.val ^ (n + 1))) = _
    simpa only [ContinuousMap.add_apply, ContinuousMap.one_apply, f,
      ContinuousMap.coe_mk, sub_eq_add_neg] using ContinuousMap.tprod_apply hp q
  rw [he]
  exact (∏' n, (1 + f n)).continuous

/-- No eta transformation or coefficient identity is used. -/
theorem eulerProduct_continuousAt {q : ℂ} (hq : ‖q‖ < 1) : ContinuousAt eulerProduct q := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  apply (eulerProduct_continuousOn_closedBall (le_of_lt ((norm_nonneg q).trans_lt hqr)) hr).continuousAt
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using hqr))
    Metric.ball_subset_closedBall

theorem eulerProduct_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerProduct q ≠ 0 := by
  have hs : Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
    simpa only [norm_neg, norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hn : ∀ n : ℕ, 1 + -(q ^ (n + 1)) ≠ 0 := by
    intro n he
    have hp : q ^ (n + 1) = 1 := by linear_combination -he
    have hnorm : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [hp, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  simpa only [eulerProduct, sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hn hs

end RNotes.PartIII.Chapter06.EtaProductPhase


