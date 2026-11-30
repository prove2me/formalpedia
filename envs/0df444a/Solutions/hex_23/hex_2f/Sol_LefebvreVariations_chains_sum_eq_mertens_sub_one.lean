-- Prove2me | solution 1 for LefebvreVariations.chains_sum_eq_mertens_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:17:25.008694+00:00
-- url     : https://prove2.me/submissions/40b236ad-42ef-4578-a417-30c9d7d6e09c

import Mathlib

open Finset

/-- Signed count of all (possibly empty) divisibility chains inside `s`. -/
noncomputable def chainSum (s : Finset ℕ) : ℝ :=
  ∑ T ∈ s.powerset, if (∀ a ∈ T, ∀ b ∈ T, a ≤ b → a ∣ b) then (-1 : ℝ) ^ T.card else 0

lemma sum_moebius_divisors_real {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply, if_neg hn.ne'] at h
  exact h

lemma chainSum_insert {a : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < a) :
    chainSum (insert a s) = chainSum s - chainSum (s.filter (· ∣ a)) := by
  have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
  unfold chainSum
  rw [sum_powerset_insert ha, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  have hpf : (s.filter (· ∣ a)).powerset = s.powerset.filter (fun t => ∀ x ∈ t, x ∣ a) := by
    ext t
    simp only [mem_powerset, mem_filter, subset_iff]
    exact ⟨fun h => ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩,
      fun h x hx => ⟨h.1 hx, h.2 x hx⟩⟩
  rw [hpf, sum_filter]
  refine sum_congr rfl fun t ht => ?_
  have ht' : ∀ x ∈ t, x < a := fun x hx => hs x (mem_powerset.1 ht hx)
  have hat : a ∉ t := fun h => lt_irrefl _ (ht' a h)
  rw [card_insert_of_notMem hat, pow_succ]
  by_cases hc : ∀ x ∈ t, x ∣ a
  · by_cases hch : ∀ a ∈ t, ∀ b ∈ t, a ≤ b → a ∣ b
    · rw [if_pos, if_pos hc, if_pos hch]
      · ring
      intro x hx y hy hxy
      rcases mem_insert.1 hx with hxa | hxt <;> rcases mem_insert.1 hy with hya | hyt
      · rw [hxa, hya]
      · exact absurd (hxa ▸ hxy) (not_le.2 (ht' y hyt))
      · exact hya ▸ hc x hxt
      · exact hch x hxt y hyt hxy
    · rw [if_neg, if_pos hc, if_neg hch]
      · simp
      intro h
      exact hch fun x hx y hy hxy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
  · rw [if_neg hc, if_neg (fun h => hc fun x hx =>
      h x (mem_insert_of_mem hx) a (mem_insert_self _ _) (ht' x hx).le)]

/-- Hall's formula on a divisor-closed set of integers ≥ 2. -/
lemma chainSum_closed (s : Finset ℕ) (h2 : ∀ m ∈ s, 2 ≤ m)
    (hcl : ∀ m ∈ s, ∀ d, d ∣ m → 2 ≤ d → d < m → d ∈ s) :
    chainSum s = 1 + ∑ m ∈ s, (ArithmeticFunction.moebius m : ℝ) := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [chainSum]
  set a := s.max' hne with ha_def
  have has : a ∈ s := s.max'_mem hne
  set t := s.erase a
  have hst : s = insert a t := (insert_erase has).symm
  have ht : ∀ x ∈ t, x < a := fun x hx =>
    lt_of_le_of_ne (s.le_max' x (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
  set P := t.filter (· ∣ a)
  have ha2 : 2 ≤ a := h2 a has
  have hP : P = (a.properDivisors).erase 1 := by
    ext d
    simp only [P, t, mem_filter, mem_erase, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨hda, hds⟩, hd⟩
      have := h2 d hds
      exact ⟨by omega, hd, lt_of_le_of_ne (s.le_max' d hds) hda⟩
    · rintro ⟨hd1, hd, hda⟩
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
      exact ⟨⟨hda.ne, hcl a has d hd (by omega) hda⟩, hd⟩
  have htss : t ⊂ s := erase_ssubset has
  have hPss : P ⊂ s := lt_of_le_of_lt (filter_subset _ _) htss
  have iht := ih t htss (fun m hm => h2 m (mem_of_mem_erase hm)) (fun m hm d hd hd2 hdm =>
    mem_erase.2 ⟨(lt_of_lt_of_le hdm (ht m hm).le).ne, hcl m (mem_of_mem_erase hm) d hd hd2 hdm⟩)
  have ihP := ih P hPss (fun m hm => h2 m (hPss.subset hm)) (fun m hm d hd hd2 hdm => by
    rw [hP] at hm ⊢
    simp only [mem_erase, Nat.mem_properDivisors] at hm ⊢
    exact ⟨by omega, hd.trans hm.2.1, lt_of_lt_of_le hdm hm.2.2.le⟩)
  have hsumP : ∑ m ∈ P, (ArithmeticFunction.moebius m : ℝ) =
      -(ArithmeticFunction.moebius a : ℝ) - 1 := by
    have h0 := sum_moebius_divisors_real (n := a) (by omega)
    rw [← Nat.insert_self_properDivisors (by omega), sum_insert Nat.self_notMem_properDivisors,
      ← add_sum_erase _ _ (Nat.one_mem_properDivisors_iff_one_lt.2 (by omega))] at h0
    rw [hP]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one] at h0
    linarith
  rw [hst, chainSum_insert ht, iht, ihP, hsumP, sum_insert (notMem_erase a s)]
  ring

theorem solution (N : ℕ) (hN : 1 ≤ N) :
    let chains (N : ℕ) := (Finset.Icc 2 N).powerset.filter fun S =>
      S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a ∣ b
    ∑ S ∈ chains N, (-1 : ℝ)^S.card =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) - 1 := by
  intro chains
  have hc := chainSum_closed (Icc 2 N) (fun m hm => (mem_Icc.1 hm).1)
    (fun m hm d _ hd2 hdm => mem_Icc.2 ⟨hd2, hdm.le.trans (mem_Icc.1 hm).2⟩)
  have hsplit : chainSum (Icc 2 N) = 1 + ∑ S ∈ chains N, (-1 : ℝ)^S.card := by
    unfold chainSum
    simp only [chains, sum_filter]
    have h1 : (1 : ℝ) = ∑ x ∈ (Icc 2 N).powerset, if x = ∅ then 1 else 0 := by
      rw [sum_ite_eq' (Icc 2 N).powerset ∅ (fun _ => (1 : ℝ)), if_pos (empty_mem_powerset _)]
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases x.eq_empty_or_nonempty with rfl | hx
    · simp
    · simp [hx, hx.ne_empty]
  have hIcc : Icc 1 N = insert 1 (Icc 2 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp), ArithmeticFunction.moebius_apply_one]
  push_cast
  linarith
