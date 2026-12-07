-- Prove2me | solution 1 for CitySigma.fs_sound_d
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:15.75274+00:00
-- url     : https://prove2.me/submissions/2c6681a1-8977-4c63-be22-ffad1c3dd8e3

import Mathlib
import Definitions.hex_13.hex_71.Def_CitySigma

-- ===== FS =====

namespace CitySigma

namespace FSAux

variable {Q R O : Type} (P : OracleAlg Q R O) (fin : P.Ω → List R → Q)

/-- The `i`-th point: the `i`-th query for `i < q`, the output point for `i = q`. -/
def pt (ω : P.Ω) (H : Q → R) (i : ℕ) : Q :=
  if i = P.q then fin ω (P.answers ω H i) else P.query ω (P.answers ω H i)

theorem answers_congr (ω : P.Ω) (H H' : Q → R) :
    ∀ i, i ≤ P.q → (∀ j < i, H' (pt P fin ω H j) = H (pt P fin ω H j)) →
      P.answers ω H' i = P.answers ω H i
  | 0, _, _ => rfl
  | i + 1, hi, h => by
    have ih := answers_congr ω H H' i (by omega) (fun j hj => h j (by omega))
    have hq : i ≠ P.q := by omega
    have := h i (by omega)
    simp only [pt, hq, if_false] at this
    simp only [OracleAlg.answers, ih, this]

theorem pt_congr (ω : P.Ω) (H H' : Q → R) (i : ℕ) (hi : i ≤ P.q)
    (h : ∀ j < i, H' (pt P fin ω H j) = H (pt P fin ω H j)) :
    pt P fin ω H' i = pt P fin ω H i := by
  unfold pt; rw [answers_congr P fin ω H H' i hi h]

def Fresh (ω : P.Ω) (H : Q → R) (i : ℕ) : Prop :=
  ∀ j < i, pt P fin ω H j ≠ pt P fin ω H i

theorem exists_first (ω : P.Ω) (H : Q → R) (good : Q → Finset R)
    (h : H (pt P fin ω H P.q) ∈ good (pt P fin ω H P.q)) :
    ∃ i, i < P.q + 1 ∧ Fresh P fin ω H i ∧ H (pt P fin ω H i) ∈ good (pt P fin ω H i) := by
  classical
  have hex : ∃ j, j ≤ P.q ∧ pt P fin ω H j = pt P fin ω H P.q := ⟨P.q, le_rfl, rfl⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, by omega, ?_, ?_⟩
  · intro j hj heq
    exact Nat.find_min hex hj ⟨by omega, heq.trans hspec.2⟩
  · rw [hspec.2]; exact h

open Classical in
theorem count_fresh [Fintype Q] [DecidableEq Q] [Fintype R] (ω : P.Ω) (i : ℕ) (hi : i ≤ P.q)
    (good : Q → Finset R) (d : ℕ) (hd : ∀ p, (good p).card ≤ d) :
    (Finset.univ.filter fun H : Q → R =>
        Fresh P fin ω H i ∧ H (pt P fin ω H i) ∈ good (pt P fin ω H i)).card * Fintype.card R
      ≤ d * Fintype.card (Q → R) := by
  classical
  set A := Finset.univ.filter fun H : Q → R =>
    Fresh P fin ω H i ∧ H (pt P fin ω H i) ∈ good (pt P fin ω H i) with hA
  set T := Finset.univ.filter fun Gc : (Q → R) × R => Gc.2 ∈ good (pt P fin ω Gc.1 i) with hT
  have key : ∀ H ∈ A, ∀ c,
      pt P fin ω (Function.update H (pt P fin ω H i) c) i = pt P fin ω H i := by
    intro H hH c
    apply pt_congr P fin ω H _ i hi
    intro j hj
    have := (Finset.mem_filter.1 hH).2.1 j hj
    exact Function.update_of_ne this _ _
  have h1 : (A ×ˢ (Finset.univ : Finset R)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn
      (fun Hc => (Function.update Hc.1 (pt P fin ω Hc.1 i) Hc.2, Hc.1 (pt P fin ω Hc.1 i)))
    · intro Hc hHc
      rw [Finset.mem_coe, Finset.mem_product] at hHc
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [key _ hHc.1]
      exact (Finset.mem_filter.1 hHc.1).2.2
    · intro Hc hHc Hc' hHc' heq
      rw [Finset.mem_coe, Finset.mem_product] at hHc hHc'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      have hp : pt P fin ω Hc.1 i = pt P fin ω Hc'.1 i := by
        rw [← key _ hHc.1 Hc.2, ← key _ hHc'.1 Hc'.2, e1]
      have hc : Hc.2 = Hc'.2 := by
        have := congrFun e1 (pt P fin ω Hc.1 i)
        rwa [Function.update_self, hp, Function.update_self] at this
      have hH : Hc.1 = Hc'.1 := by
        have := congrArg
          (fun G => Function.update G (pt P fin ω Hc.1 i) (Hc.1 (pt P fin ω Hc.1 i))) e1
        simp only [Function.update_idem, Function.update_eq_self] at this
        rw [this, e2, hp, Function.update_idem, Function.update_eq_self]
      exact Prod.ext hH hc
  have h2 : T.card ≤ d * Fintype.card (Q → R) := by
    have : T.card = ∑ G : Q → R, (good (pt P fin ω G i)).card := by
      rw [hT, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext c; simp
    rw [this]
    calc ∑ G : Q → R, (good (pt P fin ω G i)).card ≤ ∑ _G : Q → R, d :=
          Finset.sum_le_sum fun G _ => hd _
      _ = d * Fintype.card (Q → R) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Finset.card_product, Finset.card_univ] at h1
  exact h1.trans h2

end FSAux

open FSAux in
theorem fs_sound_d {Ch : Type} [Fintype Ch] [Nonempty Ch] (S : SigmaProtocol Ch)
    [Fintype S.X] [DecidableEq S.X] [Fintype S.A] [DecidableEq S.A] (d : ℕ)
    (hd : ∀ x, (¬ ∃ w, S.Rel x w) → ∀ a, (answerable S x a).card ≤ d)
    (P : FSProver S) :
    fsWin S P ≤ ((P.q : ℝ) + 1) * d / Fintype.card Ch := by
  classical
  let fin : P.Ω → List Ch → S.X × S.A := fun ω l => ((P.out ω l).1, (P.out ω l).2.1)
  let good : S.X × S.A → Finset Ch := fun p =>
    if ∃ w, S.Rel p.1 w then ∅ else answerable S p.1 p.2
  have hgood : ∀ p, (good p).card ≤ d := by
    intro p; simp only [good]; split_ifs with h
    · simp
    · exact hd _ h _
  let E : P.Ω × (S.X × S.A → Ch) → Prop := fun w =>
    (¬ ∃ wit, S.Rel (P.run w.1 w.2).1 wit) ∧
      S.verify (P.run w.1 w.2).1 (P.run w.1 w.2).2.1 (w.2 ((P.run w.1 w.2).1,
        (P.run w.1 w.2).2.1)) (P.run w.1 w.2).2.2 = true
  have hwin : ∀ ω H, E (ω, H) → H (pt P fin ω H P.q) ∈ good (pt P fin ω H P.q) := by
    intro ω H hE
    have hpt : pt P fin ω H P.q = ((P.run ω H).1, (P.run ω H).2.1) := by
      simp [pt, fin, OracleAlg.run]
    rw [hpt]
    simp only [good, if_neg hE.1, answerable, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, hE.2⟩
  have hω : ∀ ω, (Finset.univ.filter fun H => E (ω, H)).card * Fintype.card Ch ≤
      (P.q + 1) * d * Fintype.card (S.X × S.A → Ch) := by
    intro ω
    have hsub : (Finset.univ.filter fun H => E (ω, H)) ⊆ (Finset.range (P.q + 1)).biUnion
        fun i => Finset.univ.filter fun H : S.X × S.A → Ch =>
          Fresh P fin ω H i ∧ H (pt P fin ω H i) ∈ good (pt P fin ω H i) := by
      intro H hH
      rw [Finset.mem_filter] at hH
      obtain ⟨i, hi, hf, hg⟩ := exists_first P fin ω H good (hwin ω H hH.2)
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨i, hi, hf, hg⟩
    calc (Finset.univ.filter fun H => E (ω, H)).card * Fintype.card Ch
        ≤ (∑ i ∈ Finset.range (P.q + 1), (Finset.univ.filter fun H : S.X × S.A → Ch =>
          Fresh P fin ω H i ∧ H (pt P fin ω H i) ∈ good (pt P fin ω H i)).card)
            * Fintype.card Ch :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ ∑ i ∈ Finset.range (P.q + 1), d * Fintype.card (S.X × S.A → Ch) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i hi =>
            count_fresh P fin ω i (by rw [Finset.mem_range] at hi; omega) good d hgood
      _ = (P.q + 1) * d * Fintype.card (S.X × S.A → Ch) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]
  have htot : (Finset.univ.filter E).card * Fintype.card Ch ≤
      Fintype.card P.Ω * ((P.q + 1) * d * Fintype.card (S.X × S.A → Ch)) := by
    have : (Finset.univ.filter E).card =
        ∑ ω : P.Ω, (Finset.univ.filter fun H => E (ω, H)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.card_filter]
    rw [this, Finset.sum_mul]
    calc _ ≤ ∑ _ω : P.Ω, (P.q + 1) * d * Fintype.card (S.X × S.A → Ch) :=
          Finset.sum_le_sum fun ω _ => hω ω
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold fsWin prob
  have hCh : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (P.Ω × (S.X × S.A → Ch)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hN hCh]
  have htot' : ((Finset.univ.filter E).card : ℝ) * Fintype.card Ch ≤
      (Fintype.card P.Ω : ℝ) * (((P.q : ℝ) + 1) * d * Fintype.card (S.X × S.A → Ch)) := by
    exact_mod_cast htot
  rw [Fintype.card_prod, Nat.cast_mul]
  refine le_of_eq_of_le ?_ (htot'.trans_eq ?_)
  · congr 3; ext w; simp only [Finset.mem_filter, E]
  · ring

theorem fs_sound {Ch : Type} [Fintype Ch] [Nonempty Ch] (S : SigmaProtocol Ch)
    [Fintype S.X] [DecidableEq S.X] [Fintype S.A] [DecidableEq S.A]
    (hS : S.SpecialSound) (P : FSProver S) :
    fsWin S P ≤ ((P.q : ℝ) + 1) / Fintype.card Ch := by
  have h := fs_sound_d S 1 ?_ P
  · simpa using h
  intro x hx a
  rw [Finset.card_le_one]
  intro c hc c' hc'
  by_contra hne
  simp only [answerable, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
  obtain ⟨z, hz⟩ := hc
  obtain ⟨z', hz'⟩ := hc'
  exact hx ⟨_, hS x a c z c' z' hne hz hz'⟩

end CitySigma


open CitySigma in
theorem solution {Ch : Type} [Fintype Ch] [Nonempty Ch] (S : SigmaProtocol Ch)
    [Fintype S.X] [DecidableEq S.X] [Fintype S.A] [DecidableEq S.A] (d : ℕ)
    (hd : ∀ x, (¬ ∃ w, S.Rel x w) → ∀ a, (answerable S x a).card ≤ d)
    (P : FSProver S) :
    fsWin S P ≤ ((P.q : ℝ) + 1) * d / Fintype.card Ch := by
  apply CitySigma.fs_sound_d <;> assumption
