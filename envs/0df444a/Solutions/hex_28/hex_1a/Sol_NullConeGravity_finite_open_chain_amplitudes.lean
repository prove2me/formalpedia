-- Prove2me | solution 1 for NullConeGravity.finite_open_chain_amplitudes
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:07:12.410266+00:00
-- url     : https://prove2.me/submissions/dbdeb0d3-206d-4d16-90d9-4a50c9be6e0e

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Continuity

/-! Eq. (4.31). Each cut can vary independently. The error uses the exact evolved
state at that cut and only contractivity for subsequent projections. -/
namespace NullConeSewing
open Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def full (U : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => U n (full U x n)

def cut (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => P n (U n (cut U P x n))

theorem state_error (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E)
    (hP : ∀ j z, ‖P j z‖ ≤ ‖z‖) (x : E) (n : ℕ) :
    ‖full U x n - cut U P x n‖ ≤
      ∑ j ∈ Finset.range n, ‖full U x (j+1) - P j (full U x (j+1))‖ := by
  induction n with
  | zero => simp [full, cut]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    let a := full U x (n+1)
    let b := U n (cut U P x n)
    have tri : ‖a - P n b‖ ≤ ‖a - P n a‖ + ‖P n a - P n b‖ := by
      simpa only [dist_eq_norm] using dist_triangle a (P n a) (P n b)
    have small : ‖P n a - P n b‖ ≤ ‖full U x n - cut U P x n‖ := by
      rw [← (P n).map_sub]
      apply (hP n _).trans
      change ‖U n (full U x n) - U n (cut U P x n)‖ ≤ _
      rw [← (U n).map_sub, (U n).norm_map]
    calc
      _ ≤ ‖a - P n a‖ + ‖P n a - P n b‖ := tri
      _ ≤ ‖a - P n a‖ + ∑ j ∈ Finset.range n, ‖full U x (j+1) - P j (full U x (j+1))‖ :=
        add_le_add le_rfl (small.trans ih)
      _ = _ := add_comm _ _

theorem amplitude_error (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E)
    (hP : ∀ j z, ‖P j z‖ ≤ ‖z‖) (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ) :
    ‖inner ℂ φ (last (full U ψ n)) - inner ℂ φ (last (cut U P ψ n))‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range n, ‖full U ψ (j+1) - P j (full U ψ (j+1))‖ := by
  rw [← inner_sub_right, ← last.map_sub]
  apply (norm_inner_le_norm _ _).trans
  rw [last.norm_map]
  exact mul_le_mul_of_nonneg_left (state_error U P hP ψ n) (norm_nonneg _)

/-- The index can be a product of cutoff parameters. Only convergence on the finitely
many exact states encountered along this evolution is needed. -/
theorem cut_states_converge {α : Type*} {F : Filter α}
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : α → ℕ → E →L[ℂ] E)
    (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖) (x : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto (fun a => P a j (full U x (j+1))) F (𝓝 (full U x (j+1)))) :
    Tendsto (fun a => cut U (P a) x n) F (𝓝 (full U x n)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have bound a : ‖cut U (P a) x n - full U x n‖ ≤
      ∑ j ∈ Finset.range n, ‖full U x (j+1) - P a j (full U x (j+1))‖ := by
    rw [norm_sub_rev]
    exact state_error U (P a) (hP a) x n
  have per j (hj : j ∈ Finset.range n) :
      Tendsto (fun a => ‖full U x (j+1) - P a j (full U x (j+1))‖) F (𝓝 0) := by
    have hc : Tendsto (fun _ : α => full U x (j+1)) F (𝓝 (full U x (j+1))) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hc.sub (restore j (Finset.mem_range.mp hj))).norm
  have hs : Tendsto (fun a => ∑ j ∈ Finset.range n, ‖full U x (j+1) -
      P a j (full U x (j+1))‖) F (𝓝 0) := by simpa using tendsto_finsetSum (Finset.range n) per
  exact squeeze_zero (fun _ => norm_nonneg _) bound hs

theorem amplitudes_converge {α : Type*} {F : Filter α} (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : α → ℕ → E →L[ℂ] E) (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖)
    (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto (fun a => P a j (full U ψ (j+1))) F (𝓝 (full U ψ (j+1)))) :
    Tendsto (fun a => inner ℂ φ (last (cut U (P a) ψ n))) F (𝓝 (inner ℂ φ (last (full U ψ n)))) :=
  tendsto_const_nhds.inner ((last.continuous.tendsto _).comp (cut_states_converge U P hP ψ n restore))

end
end NullConeSewing

open Filter NullConeSewing
open scoped Topology InnerProductSpace

private theorem full_eq_rec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (ψ : E) (j : ℕ) :
    Nat.rec ψ (fun k x => U k x) j = full U ψ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change U j (Nat.rec ψ (fun k x => U k x) j) = U j (full U ψ j)
    rw [ih]

private theorem cut_eq_rec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E) (ψ : E) (j : ℕ) :
    Nat.rec ψ (fun k x => P k (U k x)) j = cut U P ψ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change P j (U j (Nat.rec ψ (fun k x => P k (U k x)) j)) = P j (U j (cut U P ψ j))
    rw [ih]

theorem solution {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Filter α}
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : α → ℕ → E →L[ℂ] E)
    (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖) (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto
       (fun a => P a j (Nat.rec ψ (fun k x => U k x) (j+1))) F
       (𝓝 (Nat.rec ψ (fun k x => U k x) (j+1)))) :
    let fullState := fun j => Nat.rec ψ (fun k x => U k x) j
    let cutState := fun a j => Nat.rec ψ (fun k x => P a k (U k x)) j
    let exactAmplitude := ⟪φ, last (fullState n)⟫_ℂ
    let cutAmplitude := fun a => ⟪φ, last (cutState a n)⟫_ℂ
    (∀ a, ‖exactAmplitude - cutAmplitude a‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range n, ‖fullState (j+1) - P a j (fullState (j+1))‖) ∧
    Tendsto cutAmplitude F (𝓝 exactAmplitude) := by
  simp only [full_eq_rec, cut_eq_rec] at restore ⊢
  exact ⟨fun a => amplitude_error U (P a) (hP a) last φ ψ n,
    amplitudes_converge U P hP last φ ψ n restore⟩
