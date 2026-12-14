-- Prove2me | solution 1 for ChainMapGadgets.proposition_6_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:29:41.459834+00:00
-- url     : https://prove2.me/submissions/f1962e6b-e534-4d0f-bbd8-f1ab3d25ac19

import Mathlib
import Definitions.hex_a3.hex_56.Def_ChainMapGadgets_Coupling

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_188f8707

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- degree of a left vertex `a` in the edge set `E` -/
def dA (E : Finset (α × β)) (a : α) : ℕ := (univ.filter fun b => (a, b) ∈ E).card

/-- degree of a right vertex `b` in the edge set `E` -/
def dB (E : Finset (α × β)) (b : β) : ℕ := (univ.filter fun a => (a, b) ∈ E).card

/-- The padded `D`-regular bipartite multigraph on `(α ⊕ β) × (β ⊕ α)`. -/
def W (D : ℕ) (E : Finset (α × β)) : α ⊕ β → β ⊕ α → ℕ
  | Sum.inl a, Sum.inl b => if (a, b) ∈ E then 1 else 0
  | Sum.inl a, Sum.inr a' => if a = a' then D - dA E a else 0
  | Sum.inr b', Sum.inl b => if b' = b then D - dB E b else 0
  | Sum.inr b, Sum.inr a => if (a, b) ∈ E then 1 else 0

theorem rowSum (D : ℕ) (E : Finset (α × β)) (hA : ∀ a, dA E a ≤ D) (hB : ∀ b, dB E b ≤ D)
    (r : α ⊕ β) : ∑ c, W D E r c = D := by
  rcases r with a | b
  · rw [Fintype.sum_sum_type]
    simp only [W, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_boole]
    have := hA a
    have h2 : (univ.filter fun b => (a, b) ∈ E).card = dA E a := rfl
    push_cast
    omega
  · rw [Fintype.sum_sum_type]
    simp only [W, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_boole]
    have := hB b
    have h2 : (univ.filter fun a => (a, b) ∈ E).card = dB E b := rfl
    push_cast
    omega

theorem colSum (D : ℕ) (E : Finset (α × β)) (hA : ∀ a, dA E a ≤ D) (hB : ∀ b, dB E b ≤ D)
    (c : β ⊕ α) : ∑ r, W D E r c = D := by
  rcases c with b | a
  · rw [Fintype.sum_sum_type]
    simp only [W, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_boole]
    have := hB b
    have h2 : (univ.filter fun a => (a, b) ∈ E).card = dB E b := rfl
    push_cast
    omega
  · rw [Fintype.sum_sum_type]
    simp only [W, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_boole]
    have := hA a
    have h2 : (univ.filter fun b => (a, b) ∈ E).card = dA E a := rfl
    push_cast
    omega

theorem hall_cond (D : ℕ) (hD : 0 < D) (E : Finset (α × β)) (hA : ∀ a, dA E a ≤ D)
    (hB : ∀ b, dB E b ≤ D) (S : Finset (α ⊕ β)) :
    S.card ≤ (univ.filter fun c => ∃ r ∈ S, 0 < W D E r c).card := by
  set N := univ.filter fun c => ∃ r ∈ S, 0 < W D E r c with hN
  have h1 : D * S.card = ∑ r ∈ S, ∑ c ∈ N, W D E r c := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_subset (subset_univ N), rowSum D E hA hB r]
    intro c _ hc
    simp only [hN, mem_filter, mem_univ, true_and, not_exists, not_and, not_lt] at hc
    exact Nat.le_zero.1 (hc r hr)
  have h2 : ∑ r ∈ S, ∑ c ∈ N, W D E r c ≤ D * N.card := by
    rw [Finset.sum_comm]
    calc ∑ c ∈ N, ∑ r ∈ S, W D E r c ≤ ∑ c ∈ N, ∑ r, W D E r c := by
          apply Finset.sum_le_sum
          intro c _
          exact Finset.sum_le_sum_of_subset (subset_univ S)
      _ = ∑ c ∈ N, D := by
          apply Finset.sum_congr rfl
          intro c _
          exact colSum D E hA hB c
      _ = D * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h3 : D * S.card ≤ D * N.card := h1 ▸ h2
  exact Nat.le_of_mul_le_mul_left h3 hD

theorem exists_matching (D : ℕ) (hD : 0 < D) (E : Finset (α × β))
    (hA : ∀ a, dA E a ≤ D) (hB : ∀ b, dB E b ≤ D) :
    ∃ M ⊆ E, (∀ e ∈ M, ∀ e' ∈ M, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e') ∧
      (∀ a, dA E a = D → ∃ b, (a, b) ∈ M) ∧
      (∀ b, dB E b = D → ∃ a, (a, b) ∈ M) := by
  obtain ⟨f, hf, hfW⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun r c => 0 < W D E r c)).1 (fun S => hall_cond D hD E hA hB S)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hf, by simp [Fintype.card_sum, add_comm]⟩).2
  refine ⟨E.filter (fun e => f (Sum.inl e.1) = Sum.inl e.2), filter_subset _ _, ?_, ?_, ?_⟩
  · intro e he e' he' hshare
    simp only [mem_filter] at he he'
    rcases hshare with h | h
    · have h' : (Sum.inl e.2 : β ⊕ α) = Sum.inl e'.2 := by rw [← he.2, ← he'.2, h]
      exact Prod.ext h (Sum.inl_injective h')
    · have h' : f (Sum.inl e.1) = f (Sum.inl e'.1) := by rw [he.2, he'.2, h]
      exact Prod.ext (Sum.inl_injective (hf h')) h
  · intro a ha
    have hpos := hfW (Sum.inl a)
    rcases hc : f (Sum.inl a) with b | a'
    · rw [hc] at hpos
      simp only [W] at hpos
      refine ⟨b, ?_⟩
      simp only [mem_filter]
      refine ⟨?_, hc⟩
      by_contra hn
      simp [hn] at hpos
    · rw [hc] at hpos
      simp only [W] at hpos
      split_ifs at hpos with h <;> omega
  · intro b hb
    obtain ⟨r, hr⟩ := hsurj (Sum.inl b)
    have hpos := hfW r
    rw [hr] at hpos
    rcases r with a | b'
    · simp only [W] at hpos
      refine ⟨a, ?_⟩
      simp only [mem_filter]
      refine ⟨?_, hr⟩
      by_contra hn
      simp [hn] at hpos
    · simp only [W] at hpos
      split_ifs at hpos with h <;> omega

theorem konig : ∀ (D : ℕ) (E : Finset (α × β)), (∀ a, dA E a ≤ D) → (∀ b, dB E b ≤ D) →
    ∃ c : α × β → ℕ, (∀ e ∈ E, c e < D) ∧
      ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e.1 = e'.1 ∨ e.2 = e'.2) → c e ≠ c e'
  | 0, E, hA, _ => by
    have hE : ∀ e ∈ E, False := by
      intro e he
      have h1 := hA e.1
      have h2 : 0 < dA E e.1 := Finset.card_pos.2 ⟨e.2, by simp [he]⟩
      omega
    exact ⟨fun _ => 0, fun e he => (hE e he).elim, fun e he _ _ _ _ => (hE e he).elim⟩
  | D + 1, E, hA, hB => by
    obtain ⟨M, hME, hMm, hMA, hMB⟩ := exists_matching (D + 1) (Nat.succ_pos D) E hA hB
    have hA' : ∀ a, dA (E \ M) a ≤ D := by
      intro a
      have hsub : (univ.filter fun b => (a, b) ∈ E \ M) ⊆
          (univ.filter fun b => (a, b) ∈ E) := by
        intro b
        simp only [mem_filter, mem_univ, true_and, mem_sdiff]
        exact fun h => h.1
      have e1 : (univ.filter fun b => (a, b) ∈ E \ M).card = dA (E \ M) a := rfl
      have e2 : (univ.filter fun b => (a, b) ∈ E).card = dA E a := rfl
      by_cases h : dA E a = D + 1
      · obtain ⟨b0, hb0⟩ := hMA a h
        have hss : (univ.filter fun b => (a, b) ∈ E \ M) ⊂
            (univ.filter fun b => (a, b) ∈ E) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          exact ⟨b0, by simp [hME hb0], by simp [hb0]⟩
        have := Finset.card_lt_card hss
        omega
      · have := Finset.card_le_card hsub
        have := hA a
        omega
    have hB' : ∀ b, dB (E \ M) b ≤ D := by
      intro b
      have hsub : (univ.filter fun a => (a, b) ∈ E \ M) ⊆
          (univ.filter fun a => (a, b) ∈ E) := by
        intro a
        simp only [mem_filter, mem_univ, true_and, mem_sdiff]
        exact fun h => h.1
      have e1 : (univ.filter fun a => (a, b) ∈ E \ M).card = dB (E \ M) b := rfl
      have e2 : (univ.filter fun a => (a, b) ∈ E).card = dB E b := rfl
      by_cases h : dB E b = D + 1
      · obtain ⟨a0, ha0⟩ := hMB b h
        have hss : (univ.filter fun a => (a, b) ∈ E \ M) ⊂
            (univ.filter fun a => (a, b) ∈ E) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          exact ⟨a0, by simp [hME ha0], by simp [ha0]⟩
        have := Finset.card_lt_card hss
        omega
      · have := Finset.card_le_card hsub
        have := hB b
        omega
    obtain ⟨c, hc1, hc2⟩ := konig D (E \ M) hA' hB'
    refine ⟨fun e => if e ∈ M then D else c e, ?_, ?_⟩
    · intro e he
      by_cases hm : e ∈ M
      · simp [hm]
      · simp only [hm, if_false]
        have := hc1 e (mem_sdiff.2 ⟨he, hm⟩)
        omega
    · intro e he e' he' hne hshare
      by_cases hm : e ∈ M <;> by_cases hm' : e' ∈ M
      · exact absurd (hMm e hm e' hm' hshare) hne
      · simp only [hm, hm', if_true, if_false]
        have := hc1 e' (mem_sdiff.2 ⟨he', hm'⟩)
        omega
      · simp only [hm, hm', if_true, if_false]
        have := hc1 e (mem_sdiff.2 ⟨he, hm⟩)
        omega
      · simp only [hm, hm', if_false]
        exact hc2 e (mem_sdiff.2 ⟨he, hm⟩) e' (mem_sdiff.2 ⟨he', hm'⟩) hne hshare

end P2M_188f8707

theorem solution {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) :
    minDepth γ1 = maxDegree γ1 := by
  -- lower bound: every schedule uses at least `maxDegree γ1` time steps
  have hlow : ∀ k, (∃ c : {e // e ∈ edgeSet γ1} → Fin k, IsSchedule γ1 k c) →
      maxDegree γ1 ≤ k := by
    rintro k ⟨c, hc⟩
    have hrow : ∀ i, rowDeg γ1 i ≤ k := by
      intro i
      have hmem : ∀ j : {j // γ1 i j = 1}, (i, j.1) ∈ edgeSet γ1 := by
        intro j
        simp [edgeSet, j.2]
      let g : {j // γ1 i j = 1} → Fin k := fun j => c ⟨(i, j.1), hmem j⟩
      have hg : Function.Injective g := by
        intro j j' hjj'
        by_contra hne
        refine hc ⟨(i, j.1), hmem j⟩ ⟨(i, j'.1), hmem j'⟩ ?_ (Or.inl rfl) hjj'
        intro heq
        apply hne
        apply Subtype.ext
        have := congrArg (fun x => x.1.2) heq
        simpa using this
      have := Fintype.card_le_of_injective g hg
      simpa [rowDeg, Fintype.card_subtype] using this
    have hcol : ∀ j, colDeg γ1 j ≤ k := by
      intro j
      have hmem : ∀ i : {i // γ1 i j = 1}, (i.1, j) ∈ edgeSet γ1 := by
        intro i
        simp [edgeSet, i.2]
      let g : {i // γ1 i j = 1} → Fin k := fun i => c ⟨(i.1, j), hmem i⟩
      have hg : Function.Injective g := by
        intro i i' hii'
        by_contra hne
        refine hc ⟨(i.1, j), hmem i⟩ ⟨(i'.1, j), hmem i'⟩ ?_ (Or.inr rfl) hii'
        intro heq
        apply hne
        apply Subtype.ext
        have := congrArg (fun x => x.1.1) heq
        simpa using this
      have := Fintype.card_le_of_injective g hg
      simpa [colDeg, Fintype.card_subtype] using this
    unfold maxDegree DeltaA DeltaB
    exact max_le (Finset.sup_le fun i _ => hrow i) (Finset.sup_le fun j _ => hcol j)
  -- upper bound: König's line colouring theorem
  have hup : ∃ c : {e // e ∈ edgeSet γ1} → Fin (maxDegree γ1),
      IsSchedule γ1 (maxDegree γ1) c := by
    have hA : ∀ a, P2M_188f8707.dA (edgeSet γ1) a ≤ maxDegree γ1 := by
      intro a
      have : P2M_188f8707.dA (edgeSet γ1) a = rowDeg γ1 a := by
        unfold P2M_188f8707.dA rowDeg
        congr 1
        ext j
        simp [edgeSet]
      rw [this]
      exact le_trans (Finset.le_sup (f := rowDeg γ1) (Finset.mem_univ a)) (le_max_left _ _)
    have hB : ∀ b, P2M_188f8707.dB (edgeSet γ1) b ≤ maxDegree γ1 := by
      intro b
      have : P2M_188f8707.dB (edgeSet γ1) b = colDeg γ1 b := by
        unfold P2M_188f8707.dB colDeg
        congr 1
        ext i
        simp [edgeSet]
      rw [this]
      exact le_trans (Finset.le_sup (f := colDeg γ1) (Finset.mem_univ b)) (le_max_right _ _)
    obtain ⟨c, hc1, hc2⟩ := P2M_188f8707.konig (maxDegree γ1) (edgeSet γ1) hA hB
    refine ⟨fun e => ⟨c e.1, hc1 e.1 e.2⟩, ?_⟩
    intro e e' hne hshare heq
    apply hc2 e.1 e.2 e'.1 e'.2 (fun h => hne (Subtype.ext h)) hshare
    exact congrArg Fin.val heq
  apply le_antisymm
  · exact Nat.sInf_le hup
  · exact le_csInf ⟨_, hup⟩ (fun k hk => hlow k hk)
