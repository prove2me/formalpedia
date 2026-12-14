-- Prove2me | solution 1 for BPQMLDPC.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:26:12.939125+00:00
-- url     : https://prove2.me/submissions/926b0ba8-547f-4e37-981d-b9a47c794e57

import Mathlib
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

open BPQMLDPC

namespace P2M_14e2eaa0

/-- A codeword supported on `B` with `|B| < d_min` is zero. -/
theorem eq_zero_of_supp {K : Type} [Field K] [DecidableEq K] {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) K)
    (B : Finset (Fin N)) (hB : ((B.card : ℕ) : ℕ∞) < dmin (codeOf H))
    (v : Fin N → K) (hv : v ∈ codeOf H) (hsupp : ∀ i, i ∉ B → v i = 0) : v = 0 := by
  by_contra hne
  have h1 : dmin (codeOf H) ≤ ((hammingNorm v : ℕ) : ℕ∞) := by
    unfold dmin
    exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hne le_rfl))
  have h2 : hammingNorm v ≤ B.card := by
    unfold hammingNorm
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiB
    exact hi (hsupp i hiB)
  have h3 : ((hammingNorm v : ℕ) : ℕ∞) ≤ ((B.card : ℕ) : ℕ∞) := by exact_mod_cast h2
  exact absurd (lt_of_lt_of_le hB (h1.trans h3)) (lt_irrefl _)

end P2M_14e2eaa0

theorem solution {K : Type} [Field K] [DecidableEq K] {m N : ℕ} (H : Matrix (Fin m) (Fin N) K)
    (B : Finset (Fin N)) (hB : ((B.card : ℕ) : ℕ∞) < dmin (codeOf H)) :
    LinearIndependent K (fun j : B => fun s => H s j) ∧
      ∀ c ∈ codeOf H, ∀ x : B → K,
        ((fun s => ∑ j : B, H s j * x j) = fun s => -∑ j ∈ Bᶜ, H s j * c j) ↔
          x = fun j : B => c j := by
  have hli : LinearIndependent K (fun j : B => fun s => H s j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set v : Fin N → K := fun i => if h : i ∈ B then g ⟨i, h⟩ else 0 with hvdef
    have hv : v ∈ codeOf H := by
      unfold codeOf
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext s
      have hs := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B]
        rw [← hs]
        apply Finset.sum_congr rfl
        intro j _
        simp only [hvdef, dif_pos j.2]
        ring
      · intro i _ hi
        simp [hvdef, hi]
    have hsupp : ∀ i, i ∉ B → v i = 0 := by
      intro i hi
      simp [hvdef, hi]
    have h0 := P2M_14e2eaa0.eq_zero_of_supp H B hB v hv hsupp
    intro j
    have := congrFun h0 j
    simpa [hvdef, dif_pos j.2] using this
  refine ⟨hli, ?_⟩
  intro c hc x
  have hcs : ∀ s, ∑ j : B, H s j * c j = -∑ j ∈ Bᶜ, H s j * c j := by
    intro s
    unfold codeOf at hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have h := congrFun hc s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    rw [← Finset.sum_add_sum_compl B] at h
    rw [Finset.sum_coe_sort B (fun j => H s j * c j)]
    exact eq_neg_of_add_eq_zero_left h
  constructor
  · intro hx
    rw [Fintype.linearIndependent_iff] at hli
    have key : ∑ j : B, (x j - c j) • (fun s => H s j) = 0 := by
      funext s
      have h1 := congrFun hx s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h2 := hcs s
      have : ∑ j : B, (x j - c j) * H s j = ∑ j : B, H s j * x j - ∑ j : B, H s j * c j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [this, h1, h2, sub_self]
    funext j
    have := hli _ key j
    exact sub_eq_zero.mp this
  · intro hx
    subst hx
    funext s
    exact hcs s
