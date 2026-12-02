-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.partition_rank_attained
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T09:05:11.668863+00:00
-- url     : https://prove2.me/submissions/68c90f20-d9a9-44da-b1f0-beefebe7d1f7

import Definitions.hex_a2.hex_76.Def_DetSupportRank_DeterminantSupport_PartitionRank

noncomputable section
open scoped BigOperators
namespace DetSupportRank.DeterminantSupport
open Classical

theorem pra_rs {d m : ℕ} (e : Fin d × Fin m →₀ ℕ) (i : Fin d) :
    (e.sum fun x k => if x.1 = i then k else 0) = ∑ j, e (i, j) := by
  rw [Finsupp.sum_fintype _ _ (by intro x; simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem pra_sml {K : Type*} [Field K] {d m : ℕ} (T : Finset (Fin d))
    (Q : MvPolynomial (Fin d × Fin m) K) :
    SetMultCost.IsSetMultilinearOn Prod.fst T Q ↔
      ∀ e ∈ Q.support, ∀ i, ∑ j, e (i, j) = if i ∈ T then 1 else 0 := by
  unfold SetMultCost.IsSetMultilinearOn
  simp only [pra_rs]

theorem pra_decomp {K : Type*} [Field K] {d m : ℕ}
    (hd : 2 ≤ d) (f : MvPolynomial (Fin d × Fin m) K)
    (hml : SetMultCost.IsSetMultilinearOn Prod.fst Finset.univ f) :
    HasPartitionDecomposition f m := by
  rw [pra_sml] at hml
  simp only [Finset.mem_univ, if_true] at hml
  set i0 : Fin d := ⟨0, by omega⟩
  let s : Fin m → (Fin d × Fin m →₀ ℕ) := fun j => Finsupp.single (i0, j) 1
  let h : Fin m → MvPolynomial (Fin d × Fin m) K := fun j =>
    ∑ e ∈ f.support.filter (fun e => 1 ≤ e (i0, j)),
      MvPolynomial.monomial (e - s j) (f.coeff e)
  have hs_le : ∀ j (e : Fin d × Fin m →₀ ℕ), 1 ≤ e (i0, j) → s j ≤ e := by
    intro j e he
    simpa [s, Finsupp.single_le_iff] using he
  have hsum_s : ∀ j i, ∑ j', (s j) (i, j') = if i = i0 then 1 else 0 := by
    intro j i
    by_cases hi : i = i0
    · subst hi; simp [s, Finsupp.single_apply]
    · simp [s, Finsupp.single_apply, hi, Ne.symm hi]
  refine ⟨fun _ => {i0}, fun j => MvPolynomial.X (i0, j), h, ?_, ?_⟩
  · intro j
    refine ⟨Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · intro hu
      have hu' : ({i0} : Finset (Fin d)) = Finset.univ := hu
      have : (⟨1, by omega⟩ : Fin d) ∈ ({i0} : Finset (Fin d)) := by rw [hu']; simp
      simp [i0] at this
    · rw [pra_sml]
      intro e he i
      rw [MvPolynomial.support_X, Finset.mem_singleton] at he
      subst he
      have := hsum_s j i
      simpa [s] using this
    · rw [pra_sml]
      intro e' he' i
      have hsub := MvPolynomial.support_sum (s := f.support.filter (fun e => 1 ≤ e (i0, j)))
        (f := fun e => MvPolynomial.monomial (e - s j) (f.coeff e))
      have := hsub he'
      simp only [Finset.mem_biUnion, Finset.mem_filter] at this
      obtain ⟨e, ⟨hef, hej⟩, hmem⟩ := this
      have := MvPolynomial.support_monomial_subset hmem
      rw [Finset.mem_singleton] at this
      subst this
      have hle := hs_le j e hej
      simp only [Finsupp.tsub_apply]
      rw [Finset.sum_tsub_distrib _ (fun j' _ => hle (i, j')), hml e hef i, hsum_s j i]
      by_cases hi : i = i0 <;> simp [hi]
  · -- f = ∑ X * h
    have hX : ∀ j, MvPolynomial.X (i0, j) * h j =
        ∑ e ∈ f.support.filter (fun e => 1 ≤ e (i0, j)),
          MvPolynomial.monomial e (f.coeff e) := by
      intro j
      simp only [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      rw [show (MvPolynomial.X (i0, j) : MvPolynomial (Fin d × Fin m) K) =
          MvPolynomial.monomial (s j) 1 from rfl, MvPolynomial.monomial_mul, one_mul,
        add_tsub_cancel_of_le (hs_le j e he.2)]
    simp only [hX]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 := hml e he i0
    have hle : ∀ j, e (i0, j) ≤ 1 := by
      intro j; rw [← h1]
      exact Finset.single_le_sum (f := fun j => e (i0, j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have : ∀ j, (if 1 ≤ e (i0, j) then MvPolynomial.monomial e (f.coeff e) else 0) =
        (e (i0, j)) • MvPolynomial.monomial e (f.coeff e) := by
      intro j
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hle j) with h0 | h0 <;> simp [h0]
    simp only [this, ← Finset.sum_smul, h1, one_smul]

end DetSupportRank.DeterminantSupport

open DetSupportRank.DeterminantSupport in
theorem solution {K : Type*} [Field K] {d m : ℕ}
    (hd : 2 ≤ d) (hm : 0 < m) (f : MvPolynomial (Fin d × Fin m) K)
    (hml : SetMultCost.IsSetMultilinearOn Prod.fst Finset.univ f) :
    ∃ r : ℕ, r ≤ m ∧ HasPartitionDecomposition f r ∧ partitionRank f = (r : ℕ∞) := by
  classical
  have hex : ∃ r, HasPartitionDecomposition f r := ⟨m, pra_decomp hd f hml⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (pra_decomp hd f hml), Nat.find_spec hex, ?_⟩
  apply le_antisymm
  · exact iInf_le (fun r : {r : ℕ // HasPartitionDecomposition f r} => (r.val : ℕ∞))
      ⟨Nat.find hex, Nat.find_spec hex⟩
  · refine le_iInf fun r => ?_
    exact_mod_cast Nat.find_min' hex r.2
