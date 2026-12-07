-- Prove2me | solution 1 for SubmodMFG.Supplement.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:49:12.970631+00:00
-- url     : https://prove2.me/submissions/c0b65120-6934-498f-af2e-35ce6ac4f72d

import Mathlib
import Definitions.hex_47.hex_93.Def_SubmodMFG_Supplement_DedekindOrder

open SubmodMFG
open SubmodMFG.Supplement

/-- **Lemma A.3** — a Dedekind σ-complete lattice with a strictly increasing real map is Dedekind
super complete.
Dianetti, Ferrari, Fischer, Nendel, *A Unifying Framework for Submodular Mean Field Games*,
arXiv:2201.07850v1, Appendix A, Lemma A.3, p.33: "Let L be a Dedekind σ-complete lattice. If
there exists a strictly increasing map F : L → R, then L is Dedekind super complete."
Definition A.2, p.33: "F : L → R is strictly increasing if (i) F(x) ≤ F(y) for all x, y ∈ L with
x ≤ y, (ii) for all x, y ∈ L with x ≤ y and F(x) = F(y), it follows that x = y."

**Formalization Note.** `L` is a Mathlib `Lattice` (a partial order with binary suprema and
infima, as on p.33); conditions (i) and (ii) of Definition A.2 are the hypotheses `hF₁`, `hF₂`. -/
theorem solution {L : Type*} [Lattice L] (hL : DedekindSigmaComplete L) (F : L → ℝ)
    (hF₁ : ∀ x y : L, x ≤ y → F x ≤ F y) (hF₂ : ∀ x y : L, x ≤ y → F x = F y → x = y) :
    DedekindSuperCompleteOrd L := by
      have key : ∀ (M : Type _) [Preorder M] (G : M → ℝ),
          (∀ C : Set M, C.Countable → C.Nonempty → BddAbove C → ∃ b, IsLUB C b) →
          (∀ x y : M, x ≤ y → G x ≤ G y) → (∀ x y : M, x ≤ y → G x = G y → x = y) →
          ∀ S : Set M, S.Nonempty → BddAbove S →
            ∃ b, IsLUB S b ∧ ∃ C ⊆ S, C.Countable ∧ IsLUB C b := by
        intro M _ G hM hG₁ hG₂ S hSne hSbdd
        obtain ⟨u, hu⟩ := hSbdd
        let A : Set ℝ := {r | ∃ C ⊆ S, C.Countable ∧ C.Nonempty ∧ ∃ c, IsLUB C c ∧ G c = r}
        have hAbdd : BddAbove A := by
          refine ⟨G u, ?_⟩
          rintro r ⟨C, hCS, -, -, c, hc, rfl⟩
          exact hG₁ _ _ (hc.2 (fun x hx => hu (hCS hx)))
        obtain ⟨x0, hx0⟩ := hSne
        have hAne : A.Nonempty := by
          obtain ⟨c, hc⟩ := hM {x0} (Set.countable_singleton _) (Set.singleton_nonempty _)
            ⟨u, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hu hx0⟩
          exact ⟨G c, {x0}, by simpa using hx0, Set.countable_singleton _,
            Set.singleton_nonempty _, c, hc, rfl⟩
        set s := sSup A with hs
        have hseq : ∀ n : ℕ, ∃ C ⊆ S, C.Countable ∧ C.Nonempty ∧ ∃ c, IsLUB C c ∧
            s - 1 / ((n:ℝ) + 1) < G c := by
          intro n
          obtain ⟨r, ⟨C, hCS, hCc, hCne, c, hc, rfl⟩, hr⟩ :=
            exists_lt_of_lt_csSup hAne (show s - 1 / ((n:ℝ) + 1) < s by
              have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
              linarith)
          exact ⟨C, hCS, hCc, hCne, c, hc, hr⟩
        choose C hCS hCc hCne c hc hcs using hseq
        let D : Set M := ⋃ n, C n
        have hDS : D ⊆ S := Set.iUnion_subset hCS
        have hDc : D.Countable := Set.countable_iUnion hCc
        have hDne : D.Nonempty := by
          obtain ⟨y, hy⟩ := hCne 0
          exact ⟨y, Set.mem_iUnion.mpr ⟨0, hy⟩⟩
        obtain ⟨b, hb⟩ := hM D hDc hDne ⟨u, fun x hx => hu (hDS hx)⟩
        have hbA : G b ∈ A := ⟨D, hDS, hDc, hDne, b, hb, rfl⟩
        have hbs : G b ≤ s := le_csSup hAbdd hbA
        have hsb : s ≤ G b := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < s - G b by linarith)
          have h1 : c n ≤ b := (hc n).2 (fun x hx => hb.1 (Set.mem_iUnion.mpr ⟨n, hx⟩))
          have h2 := hG₁ _ _ h1
          have h3 := hcs n
          linarith
        have hbub : b ∈ upperBounds S := by
          intro x hx
          obtain ⟨c', hc'⟩ := hM (insert x D) (hDc.insert x) (Set.insert_nonempty _ _)
            ⟨u, by
              rintro y (rfl | hy)
              · exact hu hx
              · exact hu (hDS hy)⟩
          have hbc : b ≤ c' := hb.2 (fun y hy => hc'.1 (Set.mem_insert_of_mem _ hy))
          have hc'A : G c' ∈ A := ⟨insert x D, Set.insert_subset hx hDS, hDc.insert x,
            Set.insert_nonempty _ _, c', hc', rfl⟩
          have := le_csSup hAbdd hc'A
          have := hG₁ _ _ hbc
          have heq := hG₂ _ _ hbc (by linarith)
          have : x ≤ c' := hc'.1 (Set.mem_insert _ _)
          rw [← heq] at this
          exact this
        refine ⟨b, ⟨hbub, fun v hv => hb.2 (fun y hy => hv (hDS hy))⟩, D, hDS, hDc, hb⟩
      refine ⟨key L F (fun C hc hne hbdd => (hL C hc hne).1 hbdd) hF₁ hF₂, ?_⟩
      intro S hSne hSbdd
      have := key Lᵒᵈ (fun x => - F (OrderDual.ofDual x))
        (fun C hc hne hbdd => (hL C hc hne).2 hbdd)
        (fun x y hxy => neg_le_neg (hF₁ _ _ hxy))
        (fun x y hxy h => (hF₂ _ _ hxy (by simp at h; exact h.symm)).symm) S hSne hSbdd
      exact this
