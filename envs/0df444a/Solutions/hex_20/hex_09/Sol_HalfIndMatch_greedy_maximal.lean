-- Prove2me | solution 1 for HalfIndMatch.greedy_maximal
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:10:37.212791+00:00
-- url     : https://prove2.me/submissions/7ddafaa9-6df5-4e9b-859c-47a7dc3a7b6e

import Mathlib
import Definitions.hex_5a.hex_04.Def_HalfIndMatch_IsInducedMatching
import Definitions.hex_a3.hex_33.Def_HalfIndMatch_greedyOut

open HalfIndMatch
open scoped Classical

namespace GreedyAux

def Inv {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (st : Finset (Sym2 (Fin n)) × Finset (Fin n)) : Prop :=
  (∀ e ∈ st.1, e ∈ G.edgeSet) ∧
  (∀ e ∈ st.1, ∀ f ∈ st.1, e ≠ f → ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v) ∧
  (∀ w, (∃ e ∈ st.1, w ∈ e) → w ∈ P) ∧
  (∀ b ∈ st.2, b ∈ P) ∧
  (∀ b ∈ st.2, ∀ w, (∃ e ∈ st.1, w ∈ e) → b ≠ w ∧ ¬ G.Adj b w) ∧
  (∀ a ∈ st.2, ∀ b ∈ st.2, ¬ G.Adj a b) ∧
  (∀ x ∈ P, (∃ e ∈ st.1, x ∈ e) ∨ x ∈ st.2 ∨ ∃ w, (∃ e ∈ st.1, w ∈ e) ∧ G.Adj x w)

lemma mem_vset {n : ℕ} (M : Finset (Sym2 (Fin n))) (v : Fin n) :
    v ∈ vset M ↔ ∃ e ∈ M, v ∈ e := by
  simp [vset]

lemma greedyChoice_mem {n : ℕ} (pick : ℕ → Finset (Fin n) → Fin n) (t : ℕ)
    (cand : Finset (Fin n)) (h : cand.Nonempty) : greedyChoice pick t cand h ∈ cand := by
  unfold greedyChoice
  split_ifs with h1
  · exact h1
  · exact Finset.min'_mem _ _

lemma step {n : ℕ} (G : SimpleGraph (Fin n)) (pick : ℕ → Finset (Fin n) → Fin n) (t : ℕ)
    (P : Finset (Fin n)) (v : Fin n) (hv : v ∉ P)
    (st : Finset (Sym2 (Fin n)) × Finset (Fin n)) (h : Inv G P st) :
    Inv G (insert v P) (greedyStep G pick t v st) := by
  obtain ⟨M, B⟩ := st
  obtain ⟨h1, h2, h3, h3b, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h3b h4 h5 h6
  unfold greedyStep
  simp only [mem_vset]
  by_cases hc : ∀ w, (∃ e ∈ M, w ∈ e) → ¬ G.Adj v w
  · rw [if_pos hc]
    by_cases hne : (B.filter fun w => G.Adj v w).Nonempty
    · rw [dif_pos hne]
      have hu := greedyChoice_mem pick t _ hne
      set u := greedyChoice pick t (B.filter fun w => G.Adj v w) hne with hudef
      rw [Finset.mem_filter] at hu
      obtain ⟨huB, hvu⟩ := hu
      have key : ∀ x ∈ s(u, v), ∀ y, (∃ e ∈ M, y ∈ e) → x ≠ y ∧ ¬ G.Adj x y := by
        intro x hx y hy
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact h4 _ huB y hy
        · exact ⟨fun hxy => hv (hxy ▸ h3 y hy), hc y hy⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        simp only [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact (SimpleGraph.mem_edgeSet G).2 hvu.symm
        · exact h1 e he
      · intro e he f hf hef x hx y hy
        simp only [Finset.mem_insert] at he hf
        rcases he with rfl | he <;> rcases hf with rfl | hf
        · exact absurd rfl hef
        · exact key x hx y ⟨f, hf, hy⟩
        · have := key y hy x ⟨e, he, hx⟩
          exact ⟨fun hh => this.1 hh.symm, fun hh => this.2 hh.symm⟩
        · exact h2 e he f hf hef x hx y hy
      · rintro w ⟨e, he, hw⟩
        simp only [Finset.mem_insert] at he ⊢
        rcases he with rfl | he
        · rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Or.inr (h3b _ huB)
          · exact Or.inl rfl
        · exact Or.inr (h3 w ⟨e, he, hw⟩)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        exact Finset.mem_insert_of_mem (h3b b hb.1)
      · rintro b hb w ⟨e, he, hw⟩
        simp only [Finset.mem_filter] at hb
        simp only [Finset.mem_insert] at he
        rcases he with rfl | he
        · rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact ⟨fun hh => hb.2 (hh ▸ hvu), h5 b hb.1 _ huB⟩
          · exact ⟨fun hh => hv (hh ▸ h3b b hb.1), fun hh => hb.2 hh.symm⟩
        · exact h4 b hb.1 w ⟨e, he, hw⟩
      · intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact h5 a ha.1 b hb.1
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Or.inl ⟨s(u, x), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
        · rcases h6 x hx with ⟨e, he, hxe⟩ | hxB | ⟨w, ⟨e, he, hwe⟩, hxw⟩
          · exact Or.inl ⟨e, Finset.mem_insert_of_mem he, hxe⟩
          · by_cases hvx : G.Adj v x
            · exact Or.inr (Or.inr ⟨v, ⟨s(u, v), Finset.mem_insert_self _ _,
                Sym2.mem_mk_right _ _⟩, hvx.symm⟩)
            · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hxB, hvx⟩))
          · exact Or.inr (Or.inr ⟨w, ⟨e, Finset.mem_insert_of_mem he, hwe⟩, hxw⟩)
    · rw [dif_neg hne]
      have hnb : ∀ b ∈ B, ¬ G.Adj v b := by
        intro b hb hvb
        exact hne ⟨b, Finset.mem_filter.2 ⟨hb, hvb⟩⟩
      refine ⟨h1, h2, fun w hw => Finset.mem_insert_of_mem (h3 w hw), ?_, ?_, ?_, ?_⟩
      · intro b hb
        simp only [Finset.mem_insert] at hb ⊢
        rcases hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (h3b b hb)
      · intro b hb w hw
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact ⟨fun hh => hv (hh ▸ h3 w hw), hc w hw⟩
        · exact h4 b hb w hw
      · intro a ha b hb
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact SimpleGraph.irrefl G
        · exact hnb b hb
        · exact fun hh => hnb a ha hh.symm
        · exact h5 a ha b hb
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
        · rcases h6 x hx with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h))
          · exact Or.inr (Or.inr h)
  · rw [if_neg hc]
    push Not at hc
    obtain ⟨w, hw, hvw⟩ := hc
    refine ⟨h1, h2, fun w hw => Finset.mem_insert_of_mem (h3 w hw),
      fun b hb => Finset.mem_insert_of_mem (h3b b hb), h4, h5, ?_⟩
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Or.inr (Or.inr ⟨w, hw, hvw⟩)
    · exact h6 x hx

lemma run {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (pick : ℕ → Finset (Fin n) → Fin n) (t : ℕ) (ht : t ≤ n) :
    Inv G (Finset.univ.filter fun x => (σ.symm x).val < t) (greedyRun G σ pick t) := by
  induction t with
  | zero =>
    simp [Inv, greedyRun]
  | succ t ih =>
    have htn : t < n := ht
    rw [greedyRun, dif_pos htn]
    have hset : (Finset.univ.filter fun x => (σ.symm x).val < t + 1) =
        insert (σ ⟨t, htn⟩) (Finset.univ.filter fun x => (σ.symm x).val < t) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inr h
        · left
          have : σ.symm x = ⟨t, htn⟩ := Fin.ext h
          rw [← this]; simp
      · rintro (rfl | h)
        · simp
        · omega
    rw [hset]
    apply step
    · simp
    · exact ih (le_of_lt htn)

end GreedyAux

open GreedyAux in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (pick : ℕ → Finset (Fin n) → Fin n) :
    IsMaximalInducedMatching G (greedyOut G σ pick) := by
  have h := run G σ pick n le_rfl
  have hP : (Finset.univ.filter fun x : Fin n => (σ.symm x).val < n) = Finset.univ := by
    ext x; simp
  rw [hP] at h
  unfold greedyOut
  set st := greedyRun G σ pick n
  obtain ⟨h1, h2, h3, h3b, h4, h5, h6⟩ := h
  refine ⟨⟨h1, h2⟩, ?_⟩
  intro e he heM hI
  obtain ⟨_, hI2⟩ := hI
  have hcov : ∀ a ∈ e, a ∈ st.2 := by
    intro a ha
    rcases h6 a (Finset.mem_univ _) with ⟨f, hf, haf⟩ | hB | ⟨w, ⟨f, hf, hwf⟩, haw⟩
    · have hne : e ≠ f := fun hh => heM (hh ▸ hf)
      exact absurd rfl (hI2 e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf)
        hne a ha a haf).1
    · exact hB
    · have hne : e ≠ f := fun hh => heM (hh ▸ hf)
      exact absurd haw (hI2 e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf)
        hne a ha w hwf).2
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).1 he
    exact h5 a (hcov a (Sym2.mem_mk_left _ _)) b (hcov b (Sym2.mem_mk_right _ _)) hab
