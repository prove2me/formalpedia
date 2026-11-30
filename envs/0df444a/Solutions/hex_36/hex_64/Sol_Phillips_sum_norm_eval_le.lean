-- Prove2me | solution 1 for Phillips.sum_norm_eval_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:38.820966+00:00
-- url     : https://prove2.me/submissions/db22baf3-ce5b-4255-8d4d-588d65457c7f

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
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply
section
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
namespace Phillips
attribute [local instance] Classical.propDecidable
variable {𝕜 : Type*} [RCLike 𝕜]
end Phillips
namespace Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
private theorem phase_mul (z : 𝕜) : phase z * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · exact div_mul_cancel₀ _ hz
private theorem norm_phase_le (z : 𝕜) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · have hn : ‖z‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hz)
    simpa only [phase, norm_div,
      RCLike.norm_of_nonneg (norm_nonneg z), div_self hn] using
      (le_refl (1 : ℝ))
private theorem finiteVector_apply (s : Finset ℕ) (c : ℕ → 𝕜) (k : ℕ) :
    finiteVector s c k = if k ∈ s then c k else 0 := by
  classical
  simp only [finiteVector, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply, e_apply, smul_eq_mul]
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    calc
      (∑ j ∈ s, c j * (if k = j then 1 else 0)) =
          c k * (if k = k then 1 else 0) := by
        apply Finset.sum_eq_single k
        · intro j hj hjk
          simp [Ne.symm hjk]
        · intro hnot
          exact (hnot hk).elim
      _ = c k := by simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hkj : k ≠ j := by
      intro h
      exact hk (h.symm ▸ hj)
    simp [hkj]
private theorem norm_finiteVector_le (s : Finset ℕ) (c : ℕ → 𝕜)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ 1) :
    ‖finiteVector s c‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le (by positivity : (0 : ℝ) ≤ 1)).2
  intro k
  rw [finiteVector_apply]
  by_cases hk : k ∈ s
  · simpa only [if_pos hk] using hc k
  · simp [hk]
private theorem norm_eval_finiteVector
    (φ : Linfty 𝕜 →L[𝕜] 𝕜) (s : Finset ℕ) :
    ‖φ (finiteVector s (fun k => phase (φ (e k))))‖ =
      ∑ k ∈ s, ‖φ (e k)‖ := by
  have heval : φ (finiteVector s (fun k => phase (φ (e k)))) =
      ((∑ k ∈ s, ‖φ (e k)‖ : ℝ) : 𝕜) := by
    simp only [finiteVector, map_sum, map_smul, smul_eq_mul, phase_mul]
  rw [heval]
  exact RCLike.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
end Phillips
namespace Phillips
open Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
end Phillips
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
namespace Phillips
theorem _root_.solution (φ : Linfty 𝕜 →L[𝕜] 𝕜) (s : Finset ℕ) :
    (∑ k ∈ s, ‖φ (e k)‖) ≤ ‖φ‖ := by
  calc
    (∑ k ∈ s, ‖φ (e k)‖) =
        ‖φ (finiteVector s (fun k => phase (φ (e k))))‖ :=
      (norm_eval_finiteVector φ s).symm
    _ ≤ ‖φ‖ * ‖finiteVector s (fun k => phase (φ (e k)))‖ :=
      φ.le_opNorm _
    _ ≤ ‖φ‖ * 1 :=
      mul_le_mul_of_nonneg_left
        (norm_finiteVector_le s _ (fun k => norm_phase_le (φ (e k))))
        (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _
end Phillips
