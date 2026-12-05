-- Prove2me | solution 1 for CommitFrontRun.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:44:47.638381+00:00
-- url     : https://prove2.me/submissions/c3446226-8230-415e-8923-53b898a99c27

import Mathlib
import Definitions.hex_2c.hex_da.Def_CommitFrontRun_Model_IsEquilibrium

open CommitFrontRun

theorem solution {S Msg : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] (M : Model S Msg)
    (A : StratA S) (B : StratB Msg) (hE : M.IsEquilibrium A B) :
    (∑ s, M.p s * A.commit s) * B.μ BCommit.clone = 0 ∧
      ∀ s, M.p s * A.commit s * (1 - A.reveal s) = 0 := by
  have hc := M.c_pos
  have hx0 : ∀ s, 0 ≤ A.commit s := fun s => (A.commit_mem s).1
  have hy0 : ∀ s, 0 ≤ A.reveal s := fun s => (A.reveal_mem s).1
  have hy1 : ∀ s, A.reveal s ≤ 1 := fun s => (A.reveal_mem s).2
  have hK : 0 ≤ ∑ s, M.p s * A.commit s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (M.p_nonneg s) (hx0 s)
  constructor
  · -- B moves his clone mass to "no commit"
    let B' : StratB Msg :=
      { μ := fun o => B.μ o + (if o = BCommit.none then B.μ BCommit.clone else 0) -
          (if o = BCommit.clone then B.μ BCommit.clone else 0)
        μ_nonneg := by
          intro o
          cases o with
          | none => simp; linarith [B.μ_nonneg BCommit.none, B.μ_nonneg BCommit.clone]
          | clone => simp
          | guess σ => simp; exact B.μ_nonneg _
        μ_sum := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', B.μ_sum]
          simp
        fire := B.fire
        fire_mem := B.fire_mem }
    have hdev := hE.2 B'
    have hgain : M.payoffB A B' =
        M.payoffB A B + M.c * B.μ BCommit.clone * ∑ s, M.p s * A.commit s := by
      simp only [Model.payoffB, B', Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp
      ring
    have hm := B.μ_nonneg BCommit.clone
    have : M.c * B.μ BCommit.clone * ∑ s, M.p s * A.commit s ≤ 0 := by linarith
    have h0 : B.μ BCommit.clone * ∑ s, M.p s * A.commit s = 0 := by
      apply le_antisymm _ (mul_nonneg hm hK)
      by_contra h
      rw [not_le] at h
      nlinarith
    linarith
  · -- A drops commits she would not reveal
    let A' : StratA S :=
      { commit := fun s => A.commit s * A.reveal s
        reveal := fun _ => 1
        commit_mem := fun s => ⟨mul_nonneg (hx0 s) (hy0 s),
          mul_le_one₀ (A.commit_mem s).2 (hy0 s) (hy1 s)⟩
        reveal_mem := fun _ => ⟨zero_le_one, le_rfl⟩ }
    have hdev := hE.1 A'
    have hgain : M.payoffA A' B =
        M.payoffA A B + M.c * ∑ s, M.p s * A.commit s * (1 - A.reveal s) := by
      simp only [Model.payoffA, Model.stateValueA, A', Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hnn : ∀ s ∈ Finset.univ, 0 ≤ M.p s * A.commit s * (1 - A.reveal s) := fun s _ =>
      mul_nonneg (mul_nonneg (M.p_nonneg s) (hx0 s)) (by linarith [hy1 s])
    have hsum0 : ∑ s, M.p s * A.commit s * (1 - A.reveal s) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg hnn)
      by_contra h
      rw [not_le] at h
      nlinarith
    intro s
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 s (Finset.mem_univ s)
