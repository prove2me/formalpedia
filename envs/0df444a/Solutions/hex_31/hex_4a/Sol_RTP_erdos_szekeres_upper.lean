-- Prove2me | solution 1 for RTP.erdos_szekeres_upper
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:21.873156+00:00
-- url     : https://prove2.me/submissions/d70513c7-0bb0-49ce-a495-69bcdb1e94d8

import Definitions.hex_07.hex_6c.Def_RTP_Ramsey

open RTP

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem ramsey_binom {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∀ (n s t : ℕ), s + t = n → ∀ U : Finset α, Nat.choose (s + t) s ≤ U.card →
      (∃ S ⊆ U, IsKClique (s + 1) G S) ∨ (∃ S ⊆ U, IsKIndepSet (t + 1) G S) := by
  intro n
  induction n with
  | zero =>
    intro s t h U hU
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    obtain ⟨v, hv⟩ : U.Nonempty := Finset.card_pos.mp (by simpa using hU)
    exact .inl ⟨{v}, by simpa using hv, by simp, by simp_all⟩
  | succ n ih =>
    intro s t h U hU
    obtain ⟨v, hv⟩ : U.Nonempty := Finset.card_pos.mp (by
      have := Nat.choose_pos (Nat.le_add_right s t); omega)
    rcases s with _ | s
    · exact .inl ⟨{v}, by simpa using hv, by simp, by simp_all⟩
    rcases t with _ | t
    · exact .inr ⟨{v}, by simpa using hv, by simp, by simp_all⟩
    set N := (U.erase v).filter (G.Adj v)
    set M := (U.erase v).filter (fun w => ¬ G.Adj v w)
    have hNM : N.card + M.card + 1 = U.card := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hv]
    have hp : Nat.choose (s + 1 + (t + 1)) (s + 1) =
        Nat.choose (s + (t + 1)) s + Nat.choose (s + 1 + t) (s + 1) := by
      rw [show s + 1 + (t + 1) = (s + 1 + t) + 1 by omega, Nat.choose_succ_succ,
        show s + 1 + t = s + (t + 1) by omega]
    have hvN : v ∉ N := by simp [N]
    have hvM : v ∉ M := by simp [M]
    by_cases hN : Nat.choose (s + (t + 1)) s ≤ N.card
    · rcases ih s (t + 1) (by omega) N hN with ⟨S, hSN, hc, hS⟩ | ⟨S, hSN, hi⟩
      · refine .inl ⟨insert v S, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv (hSN.trans ((Finset.filter_subset _ _).trans
            (Finset.erase_subset _ _)))
        · rw [Finset.card_insert_of_notMem (fun h => hvN (hSN h)), hc]
        · have hadj : ∀ w ∈ S, G.Adj v w := fun w hw => (Finset.mem_filter.mp (hSN hw)).2
          intro a b ha hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hadj b hb'
          · exact (hadj a ha').symm
          · exact hS ha' hb' hab
      · exact .inr ⟨S, hSN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
          hi⟩
    · have hM : Nat.choose (s + 1 + t) (s + 1) ≤ M.card := by omega
      rcases ih (s + 1) t (by omega) M hM with ⟨S, hSM, hc⟩ | ⟨S, hSM, hc, hS⟩
      · exact .inl ⟨S, hSM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
          hc⟩
      · refine .inr ⟨insert v S, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv (hSM.trans ((Finset.filter_subset _ _).trans
            (Finset.erase_subset _ _)))
        · rw [Finset.card_insert_of_notMem (fun h => hvM (hSM h)), hc]
        · have hadj : ∀ w ∈ S, ¬ G.Adj v w := fun w hw => (Finset.mem_filter.mp (hSM hw)).2
          intro a b ha hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hadj b hb'
          · exact fun h => hadj a ha' h.symm
          · exact hS ha' hb' hab

theorem solution (k n : ℕ) (G : SimpleGraph (Fin n))
    (h : Nat.choose (2 * k - 2) (k - 1) ≤ n) :
    (∃ S : Finset (Fin n), IsKClique k G S) ∨ (∃ S : Finset (Fin n), IsKIndepSet k G S) := by
  classical
  rcases k with _ | k
  · exact .inl ⟨∅, by simp, by simp⟩
  rcases ramsey_binom G _ k k rfl Finset.univ
      (by simpa [show 2 * (k + 1) - 2 = k + k by omega] using h) with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
  · exact .inl ⟨S, hS⟩
  · exact .inr ⟨S, hS⟩

