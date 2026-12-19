-- Prove2me | solution 1 for ProperEqExtensive.Sec5.symbolic_local_max_nash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:44.790034+00:00
-- url     : https://prove2.me/submissions/4bd1d9b6-02a8-4184-9f94-159107f2b719

import Mathlib
import Theorems.hex_27.hex_e0.Thm_ProperEqExtensive_Sec5_symbolic_compare

namespace ProperEqExtensive.SLM

open Polynomial Filter Topology Classical

/-- the "eventually smaller as ε → 0⁺" relation on polynomials -/
def Lt (P Q : ℝ[X]) : Prop := ∀ᶠ ε in 𝓝[>] (0:ℝ), P.eval ε < Q.eval ε

lemma le_of_not_lt (P Q : ℝ[X]) (h : ¬ Lt P Q) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Q.eval ε ≤ P.eval ε := by
  by_cases hPQ : P = Q
  · subst hPQ; exact Eventually.of_forall fun _ => le_rfl
  have hc := (Sec5.symbolic_compare P Q).1
  have hc' := (Sec5.symbolic_compare Q P).1
  -- the first coefficient where P and Q differ
  have hex : ∃ k, P.coeff k ≠ Q.coeff k := by
    by_contra hne; push_neg at hne; exact hPQ (Polynomial.ext hne)
  let k := Nat.find hex
  have hk : P.coeff k ≠ Q.coeff k := Nat.find_spec hex
  have hlt : ∀ j < k, P.coeff j = Q.coeff j := fun j hj => by
    by_contra h; exact Nat.find_min hex hj h
  rcases hk.lt_or_gt with h1 | h1
  · exact absurd (hc.2 ⟨k, hlt, h1⟩) h
  · have := hc'.2 ⟨k, fun j hj => (hlt j hj).symm, h1⟩
    filter_upwards [this] with ε hε using hε.le

lemma lt_trans' {P Q R : ℝ[X]} (h1 : Lt P Q) (h2 : Lt Q R) : Lt P R := by
  filter_upwards [h1, h2] with ε a b using a.trans b

lemma lt_irrefl' (P : ℝ[X]) : ¬ Lt P P := by
  intro h
  obtain ⟨ε, hε⟩ := h.exists
  exact lt_irrefl _ hε

theorem main {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ i, A i) → ℝ[X]) (Φ : (∀ i, A i) → ℝ[X])
    (hpot : ∀ i a b, u i (Function.update a i b) - u i a = Φ (Function.update a i b) - Φ a) :
    (∀ a : ∀ i, A i, (∀ i b, ¬ ∀ᶠ ε in 𝓝[>] (0:ℝ),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε) →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i b, (u i (Function.update a i b)).eval ε ≤ (u i a).eval ε) ∧
    ∃ a : ∀ i, A i, ∀ i b, ¬ ∀ᶠ ε in 𝓝[>] (0:ℝ),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε := by
  constructor
  · intro a ha
    rw [eventually_all]; intro i
    rw [eventually_all]; intro b
    have h := le_of_not_lt _ _ (ha i b)
    filter_upwards [h] with ε hε
    have := congrArg (Polynomial.eval ε) (hpot i a b)
    simp only [eval_sub] at this
    linarith
  · -- a maximal element of the finite strict order `Lt ∘ Φ`
    let R : (∀ i, A i) → (∀ i, A i) → Prop := fun x y => Lt (Φ y) (Φ x)
    haveI : IsTrans _ R := ⟨fun x y z h1 h2 => lt_trans' h2 h1⟩
    haveI : Std.Irrefl R := ⟨fun x => lt_irrefl' _⟩
    have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
    obtain ⟨a, -, hmin⟩ := wf.has_min Set.univ ⟨fun i => Classical.arbitrary _, trivial⟩
    · exact ⟨a, fun i b h => hmin (Function.update a i b) trivial h⟩

end ProperEqExtensive.SLM

open Classical in
theorem solution {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ i, A i) → Polynomial ℝ) (Φ : (∀ i, A i) → Polynomial ℝ)
    (hpot : ∀ i a b, u i (Function.update a i b) - u i a = Φ (Function.update a i b) - Φ a) :
    (∀ a : ∀ i, A i, (∀ i b, ¬ ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε) →
      ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i b,
        (u i (Function.update a i b)).eval ε ≤ (u i a).eval ε) ∧
    ∃ a : ∀ i, A i, ∀ i b, ¬ ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
        (Φ a).eval ε < (Φ (Function.update a i b)).eval ε :=
  ProperEqExtensive.SLM.main u Φ hpot
