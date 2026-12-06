-- Prove2me | Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:06:24.631087+00:00
-- url     : https://prove2.me/theorems/eda95c55-a901-5d0b-8ffd-08a8ae10a716
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_EulerAnalytic
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_EulerAnalytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_EulerAnalytic of the rnote repository at 163a232e.

/-
Source-only adaptation of Mathlib's locally uniform product argument.
The eta argument at Mathlib v4.28.0 is by Chris Birkbeck and David Loeffler,
Copyright (c) 2024, Apache 2.0. The later unit-disk variant was inspected at
033c22e2f1d9a1a3d694d8354cb3c4892caee931; this candidate targets the older pin
8f9d9cff6bd728b17a24e163c9402775d9e6a365 and uses its `finset_prod` API.
The scalar definitions and derivative-limit packaging below are local candidates.
UNCOMPILED, NOT RUN: no successful elaboration or axiom audit is claimed.
-/
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open Set Filter Metric
open scoped Topology BigOperators

noncomputable def eulerDisk643 (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

noncomputable def eulerFinite643 (N : ℕ) (q : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))

/-- The exact geometric majorant used on compact subsets of the disk. -/
theorem summable_norm_euler_deviation643 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖-q ^ (n + 1)‖) := by
  simpa only [norm_neg, norm_pow] using
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)

@[simp] theorem eulerDisk_zero643 : eulerDisk643 0 = 1 := by
  simp [eulerDisk643]

/-- Nonvanishing needed for the next inverse-power Taylor bridge. -/
theorem eulerDisk_ne_zero643 {q : ℂ} (hq : ‖q‖ < 1) : eulerDisk643 q ≠ 0 := by
  have hfactor (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 := by
    intro hz
    have he : q ^ (n + 1) = 1 := (sub_eq_zero.mp hz).symm
    have hp : ‖q‖ ^ (n + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hn : ‖q‖ ^ (n + 1) = 1 := by rw [← norm_pow, he, norm_one]
    rw [hn] at hp
    exact (lt_irrefl (1 : ℝ)) hp
  simpa only [eulerDisk643, sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1))
      (fun n => by simpa only [sub_eq_add_neg] using hfactor n)
      (summable_norm_euler_deviation643 hq))

/-- Locally uniform convergence in the q-variable, including q=0.
This is not obtained merely by composing the upper-half-plane eta theorem. -/
theorem euler_multipliableLocallyUniformlyOn643 :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (q : ℂ) => 1 - q ^ (n + 1))
      (Metric.ball (0 : ℂ) 1) := by
  use fun q => ∏' n : ℕ, (1 - q ^ (n + 1))
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  by_cases hN : K.Nonempty
  · obtain ⟨q₀, hq₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun q : ℂ => ‖q‖) K by fun_prop)
    have hq₀lt : ‖q₀‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hK hq₀
    have hsum : Summable (fun n : ℕ => ‖q₀‖ ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg q₀) hq₀lt)
    apply hsum.hasProdUniformlyOn_nat_one_add hcK
    · filter_upwards with n x hx
      simpa only [norm_neg, norm_pow] using
        pow_le_pow_left₀ (norm_nonneg x) (HB x hx) (n + 1)
    · intro n
      fun_prop
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [not_nonempty_iff_eq_empty.mp hN] using tendstoUniformlyOn_empty

/-- Identify the locally uniform product limit with the explicit tprod. -/
theorem euler_hasProdLocallyUniformlyOn643 :
    HasProdLocallyUniformlyOn (fun n : ℕ => fun q : ℂ => 1 - q ^ (n + 1))
      eulerDisk643 (Metric.ball (0 : ℂ) 1) := by
  exact euler_multipliableLocallyUniformlyOn643.hasProdLocallyUniformlyOn

/-- Natural partial products converge locally uniformly. -/
theorem eulerFinite_tendstoLocallyUniformlyOn643 :
    TendstoLocallyUniformlyOn eulerFinite643 eulerDisk643 atTop
      (Metric.ball (0 : ℂ) 1) := by
  exact euler_hasProdLocallyUniformlyOn643.tendstoLocallyUniformlyOn_finsetRange

/-- Each partial product is holomorphic on the disk. -/
theorem eulerFinite_differentiableOn643 (N : ℕ) :
    DifferentiableOn ℂ (eulerFinite643 N) (Metric.ball (0 : ℂ) 1) := by
  unfold eulerFinite643
  simpa only [Finset.prod_fn] using
    (DifferentiableOn.finset_prod (fun (n : ℕ) (_hn : n ∈ Finset.range N) =>
      (by fun_prop : DifferentiableOn ℂ (fun q : ℂ => 1 - q ^ (n + 1))
        (Metric.ball (0 : ℂ) 1))))

/-- The infinite Euler product is holomorphic on the whole open disk. -/
theorem eulerDisk_differentiableOn643 :
    DifferentiableOn ℂ eulerDisk643 (Metric.ball (0 : ℂ) 1) := by
  exact eulerFinite_tendstoLocallyUniformlyOn643.differentiableOn
    (Filter.Eventually.of_forall eulerFinite_differentiableOn643) Metric.isOpen_ball

/-- Holomorphy of all finite-product iterated derivatives. -/
theorem eulerFinite_iteratedDeriv_differentiableOn643 (k N : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k (eulerFinite643 N))
      (Metric.ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using eulerFinite_differentiableOn643 N
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball

/-- Locally uniform derivative convergence, for every fixed derivative order.
This is the analytic half of the finite-stable-jet coefficient bridge. -/
theorem eulerFinite_iteratedDeriv_tendstoLocallyUniformlyOn643 (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N : ℕ => iteratedDeriv k (eulerFinite643 N))
      (iteratedDeriv k eulerDisk643) atTop (Metric.ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using eulerFinite_tendstoLocallyUniformlyOn643
  | succ k ih =>
      simp only [iteratedDeriv_succ]
      simpa only [Function.comp_def] using
        ih.deriv (Filter.Eventually.of_forall
          (eulerFinite_iteratedDeriv_differentiableOn643 k)) Metric.isOpen_ball

/-- The derivative sequence converges at q=0. The algebraic finite coefficient
identification and qseries stabilization are the next, separate step. -/
theorem eulerFinite_iteratedDeriv_zero_tendsto643 (k : ℕ) :
    Tendsto (fun N : ℕ => iteratedDeriv k (eulerFinite643 N) 0) atTop
      (𝓝 (iteratedDeriv k eulerDisk643 0)) := by
  exact (eulerFinite_iteratedDeriv_tendstoLocallyUniformlyOn643 k).tendsto_at (by simp)

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


