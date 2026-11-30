-- Prove2me | solution 1 for Phillips.norm_diagonal_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:09.157138+00:00
-- url     : https://prove2.me/submissions/7302ae83-fb56-431a-9ff3-1df0af2ff6d6

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
public import Theorems.hex_aa.hex_c7.Thm_Phillips_diagonal_tendsto_zero
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
namespace Phillips
theorem _root_.solution
    (A : ℕ → (Linfty 𝕜 →L[𝕜] X))
    (hA : ∀ a : Linfty 𝕜,
      Tendsto (fun n => A n a) atTop (𝓝 0)) :
    Tendsto (fun n => ‖A n (e n)‖) atTop (𝓝 0) := by
  classical

  -- Choose a norming functional for each diagonal vector.
  choose φ hφnorm hφeval using
    (fun n : ℕ => exists_dual_vector'' 𝕜 (A n (e n)))

  let μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜) :=
    fun n => (φ n).comp (A n)

  -- The scalar functionals converge pointwise to zero.
  have hμ : ∀ a : Linfty 𝕜,
      Tendsto (fun n => μ n a) atTop (𝓝 0) := by
    intro a
    refine squeeze_zero_norm (a := fun n => ‖A n a‖) ?_ ?_
    · intro n
      change ‖φ n (A n a)‖ ≤ ‖A n a‖
      calc
        ‖φ n (A n a)‖ ≤ ‖φ n‖ * ‖A n a‖ :=
          (φ n).le_opNorm _
        _ ≤ 1 * ‖A n a‖ :=
          mul_le_mul_of_nonneg_right (hφnorm n) (norm_nonneg _)
        _ = ‖A n a‖ := one_mul _
    · simpa only [norm_zero] using (hA a).norm

  -- Taking norms recovers the norms of the diagonal vectors.
  have hnorm (n : ℕ) : ‖μ n (e n)‖ = ‖A n (e n)‖ := by
    change ‖φ n (A n (e n))‖ = ‖A n (e n)‖
    rw [hφeval n]
    exact RCLike.norm_of_nonneg (norm_nonneg _)

  simpa only [hnorm, norm_zero] using
    (diagonal_tendsto_zero μ hμ).norm
end Phillips
