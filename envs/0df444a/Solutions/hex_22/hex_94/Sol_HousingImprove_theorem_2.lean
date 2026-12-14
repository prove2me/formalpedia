-- Prove2me | solution 1 for HousingImprove.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T17:35:36.983604+00:00
-- url     : https://prove2.me/submissions/a2d75f7d-a7bb-468b-94a0-fca4d7dfba51

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg
import Theorems.hex_91.hex_8e.Thm_HousingImprove_ttc_core
import Theorems.hex_4f.hex_9d.Thm_HousingImprove_step_invariants
import Theorems.hex_47.hex_d4.Thm_HousingImprove_lemma_3
import Theorems.hex_c5.hex_01.Thm_HousingImprove_lemma_4
import Theorems.hex_96.hex_be.Thm_HousingImprove_p_not_irrelevant

open HousingImprove

namespace Theorem2Proof

universe u

private lemma isQChoice_Qset {N : Type u} (H H' : Market N) (X : Equiv.Perm N) (p : N) :
    IsQChoice H H' X p (Qset H' X p) :=
  ⟨fun _ hap _ hlt => ⟨hap, hlt⟩, Set.Subset.rfl⟩

private noncomputable def hmMeasure {N : Type u} [Fintype N] (H' : Market N) (p : N)
    (Q : Set N) (s : HMState Q) : ℕ := by
  classical
  let K := Fintype.card (Tilde Q) + 1
  let mR := (Finset.univ.filter (fun x : Tilde Q => x ∉ s.R)).card
  let mV := (Finset.univ.filter (fun x : Tilde Q => x ∈ s.V)).card
  let mY := ∑ x : Tilde Q, match s.Y x with
    | none => 0
    | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card
  exact mR * (K * K * K) + mV * (K * K) + mY

private lemma hmStep_measure_lt {N : Type u} [Fintype N] (H' : Market N) (p : N)
    (Q : Set N) {s s' : HMState Q} (hstep : HMStep H' p Q s s') :
    hmMeasure H' p Q s' < hmMeasure H' p Q s := by
  classical
  let K := Fintype.card (Tilde Q) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hmV_lt : ∀ t : HMState Q,
      (Finset.univ.filter (fun x : Tilde Q => x ∈ t.V)).card < K := fun t => by
    calc (Finset.univ.filter (fun x : Tilde Q => x ∈ t.V)).card
        ≤ (Finset.univ : Finset (Tilde Q)).card := Finset.card_le_card (Finset.filter_subset ..)
      _ = Fintype.card (Tilde Q) := Finset.card_univ
      _ < K := Nat.lt_succ_self _
  have hmY_lt : ∀ t : HMState Q,
      (∑ x : Tilde Q, match t.Y x with
        | none => 0
        | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card) <
        K * K := fun t => by
    have hle : (∑ x : Tilde Q, match t.Y x with
        | none => 0
        | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card) ≤
        ∑ _x : Tilde Q, Fintype.card (Tilde Q) := by
      apply Finset.sum_le_sum
      intro x _
      cases t.Y x with
      | none => exact Nat.zero_le _
      | some c =>
        calc (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card
            ≤ (Finset.univ : Finset (Tilde Q)).card := Finset.card_le_card (Finset.filter_subset ..)
          _ = Fintype.card (Tilde Q) := Finset.card_univ
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    have hlt : Fintype.card (Tilde Q) * Fintype.card (Tilde Q) < K * K :=
      Nat.mul_lt_mul'' (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    omega
  cases hstep with
  | step2a a u u' _ _ haug haV hYa =>
    simp only [hmMeasure]
    have hVeq : ({ s with Y := Function.update s.Y a (some u) } : HMState Q).V = s.V := by
      ext x
      simp only [HMState.V, subSinks, HMState.alive, Set.mem_ofPred_eq]
      by_cases hxa : x = a
      · subst hxa; simp [hYa]
      · simp [Function.update_of_ne hxa]
    have hlt_a : (tildeMarket H' p Q).lt a u' u := by
      rcases haug.2.2.2 with ⟨haV', _⟩ | ⟨c, hYc, hlt⟩
      · exact absurd haV' haV
      · rw [hYa] at hYc; cases hYc; exact hlt
    have hsum_lt :
        (∑ x : Tilde Q, match Function.update s.Y a (some u) x with
          | none => 0
          | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card) <
        (∑ x : Tilde Q, match s.Y x with
          | none => 0
          | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card) := by
      apply Finset.sum_lt_sum
      · intro x _
        by_cases hxa : x = a
        · subst hxa
          simp only [Function.update_self, hYa]
          apply Finset.card_le_card
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ((tildeMarket H' p Q).isStrictOrder x).trans u' u b hlt_a hb
        · simp [Function.update_of_ne hxa]
      · refine ⟨a, Finset.mem_univ a, ?_⟩
        simp only [Function.update_self, hYa]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact ((tildeMarket H' p Q).isStrictOrder a).trans u' u b hlt_a hb
        · intro heq
          have hu_in : u ∈ Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt a u' b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt_a⟩
          rw [← heq, Finset.mem_filter] at hu_in
          exact ((tildeMarket H' p Q).isStrictOrder a).irrefl u hu_in.2
    rw [hVeq]
    omega
  | step2b a u _ _ _ haV =>
    simp only [hmMeasure]
    have hV_lt :
        (Finset.univ.filter (fun x : Tilde Q =>
          x ∈ ({ s with Y := Function.update s.Y a (some u) } : HMState Q).V)).card <
        (Finset.univ.filter (fun x : Tilde Q => x ∈ s.V)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp only [HMState.V, subSinks, HMState.alive, Set.mem_setOf_eq] at hx ⊢
        by_cases hxa : x = a
        · subst hxa; simp at hx
        · simp [Function.update_of_ne hxa] at hx; exact hx
      · intro heq
        have ha_in : a ∈ Finset.univ.filter (fun x : Tilde Q => x ∈ s.V) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, haV⟩
        rw [← heq, Finset.mem_filter] at ha_in
        simp [HMState.V, subSinks] at ha_in
    have hY' := hmY_lt { s with Y := Function.update s.Y a (some u) }
    have hmul :
        (Finset.univ.filter (fun x : Tilde Q =>
          x ∈ ({ s with Y := Function.update s.Y a (some u) } : HMState Q).V)).card * (K * K) + K * K ≤
        (Finset.univ.filter (fun x : Tilde Q => x ∈ s.V)).card * (K * K) := by
      calc _ = ((Finset.univ.filter (fun x : Tilde Q =>
              x ∈ ({ s with Y := Function.update s.Y a (some u) } : HMState Q).V)).card + 1) * (K * K) := by
            ring
        _ ≤ (Finset.univ.filter (fun x : Tilde Q => x ∈ s.V)).card * (K * K) :=
            Nat.mul_le_mul_right _ hV_lt
    change _ * (K * K * K) + _ * (K * K) + _ < _ * (K * K * K) + _ * (K * K) + _
    dsimp only at hY'
    omega
  | step3 u u' _ _ huU _ _ =>
    simp only [hmMeasure]
    have huR : u ∉ s.R := huU.1
    have hR_lt :
        (Finset.univ.filter (fun x : Tilde Q => x ∉ insert u s.R)).card <
        (Finset.univ.filter (fun x : Tilde Q => x ∉ s.R)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or] at hx ⊢
        exact hx.2
      · intro heq
        have hu_in : u ∈ Finset.univ.filter (fun x : Tilde Q => x ∉ s.R) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, huR⟩
        rw [← heq, Finset.mem_filter] at hu_in
        exact hu_in.2 (Set.mem_insert u s.R)
    have hV' := hmV_lt { Y := Function.update s.Y u none, R := insert u s.R }
    have hY' := hmY_lt { Y := Function.update s.Y u none, R := insert u s.R }
    have hbound :
        (Finset.univ.filter (fun x : Tilde Q =>
          x ∈ ({ Y := Function.update s.Y u none, R := insert u s.R } : HMState Q).V)).card * (K * K) +
        (∑ x : Tilde Q, match Function.update s.Y u none x with
          | none => 0
          | some c => (Finset.univ.filter (fun b : Tilde Q => (tildeMarket H' p Q).lt x c b)).card) <
        K * K * K := by
      have h1 : (Finset.univ.filter (fun x : Tilde Q =>
          x ∈ ({ Y := Function.update s.Y u none, R := insert u s.R } : HMState Q).V)).card + 1 ≤ K := hV'
      have h2 : ((Finset.univ.filter (fun x : Tilde Q =>
          x ∈ ({ Y := Function.update s.Y u none, R := insert u s.R } : HMState Q).V)).card + 1) * (K * K) ≤
          K * (K * K) := Nat.mul_le_mul_right _ h1
      nlinarith
    have hmul :
        (Finset.univ.filter (fun x : Tilde Q => x ∉ insert u s.R)).card * (K * K * K) + K * K * K ≤
        (Finset.univ.filter (fun x : Tilde Q => x ∉ s.R)).card * (K * K * K) := by
      calc _ = ((Finset.univ.filter (fun x : Tilde Q => x ∉ insert u s.R)).card + 1) * (K * K * K) := by
            ring
        _ ≤ (Finset.univ.filter (fun x : Tilde Q => x ∉ s.R)).card * (K * K * K) :=
            Nat.mul_le_mul_right _ hR_lt
    change _ * (K * K * K) + _ * (K * K) + _ < _ * (K * K * K) + _ * (K * K) + _
    dsimp only at hY'
    omega

private lemma exists_reachable_terminal {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) :
    ∃ s : HMState Q, HMReachable H' X p Q s ∧ s.IsTerminal := by
  suffices h : ∀ m (s : HMState Q), HMReachable H' X p Q s → hmMeasure H' p Q s = m →
      ∃ t : HMState Q, HMReachable H' X p Q t ∧ t.IsTerminal by
    exact h (hmMeasure H' p Q (hmInit X Q)) (hmInit X Q) Relation.ReflTransGen.refl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hs hm
    by_cases hT : s.IsTerminal
    · exact ⟨s, hs, hT⟩
    · obtain ⟨_, _, hnext⟩ := step_invariants H H' p X hX hH Q hQ s hs
      obtain ⟨s', hstep⟩ := hnext hT
      have hlt : hmMeasure H' p Q s' < m := hm ▸ hmStep_measure_lt H' p Q hstep
      exact ih (hmMeasure H' p Q s') hlt s' (Relation.ReflTransGen.tail hs hstep) rfl

private lemma isOutput_unique {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s)
    (XR : Equiv.Perm s.RN) (f g : N → N)
    (hf : s.IsOutput p XR f) (hg : s.IsOutput p XR g) : f = g := by
  funext a
  by_cases ha : a ∈ s.RN
  · rw [hf.1 a ha, hg.1 a ha]
  · have hV := (step_invariants H H' p X hX hH Q hQ s hs).2.1
    cases hy : s.Y (.inl a) with
    | none =>
      have hinV : Sum.inl a ∈ s.V := ⟨ha, hy⟩
      obtain ⟨q, hq⟩ := hV hinV
      cases hq
    | some b =>
      rw [hf.2 a b ha hy, hg.2 a b ha hy]

end Theorem2Proof

universe u

theorem solution :
    (∀ {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N),
      H.IsCore X → IsPImprovement p H H' →
      ∃ X' : Equiv.Perm N, H'.IsCore X' ∧ (X p = X' p ∨ H.lt p (X p) (X' p))) ∧
    (∃ C : ℕ, ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
        (X : Equiv.Perm (Fin n)),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      ∃ X' : Equiv.Perm (Fin n),
        (hmImproveProg I I' X p).run' 0 = ⇑X' ∧ H'.IsCore X' ∧ (X p = X' p ∨ H.lt p (X p) (X' p)) ∧
        ((hmImproveProg I I' X p).run 0).2 ≤ C * I.size) := by
  constructor
  · intro N _ H H' p X hX hH
    classical
    let Q := Qset H' X p
    have hQ : IsQChoice H H' X p Q := Theorem2Proof.isQChoice_Qset H H' X p
    obtain ⟨s, hs, hT⟩ := Theorem2Proof.exists_reachable_terminal H H' p X hX hH Q hQ
    obtain ⟨XR, hXR⟩ := ttc_core.1 (H'.restrict s.RN)
    obtain ⟨X', hout, hcore⟩ := lemma_3 H H' p X hX hH Q hQ s hs hT XR hXR
    have hp := (p_not_irrelevant H H' p X hX hH Q hQ).2 s hs hT XR X' hout
    exact ⟨X', hcore, hp⟩
  · obtain ⟨C, hC⟩ := lemma_4
    refine ⟨C, fun n H H' I I' p X hI hI' hX hH => ?_⟩
    obtain ⟨hcost, s, hs, hT, XR, hXR, hout_prog⟩ := hC n H H' I I' p X hI hI' hX hH
    have hQ : IsQChoice H H' X p (Qset H' X p) := Theorem2Proof.isQChoice_Qset H H' X p
    obtain ⟨X', hout_X', hcore⟩ := lemma_3 H H' p X hX hH (Qset H' X p) hQ s hs hT XR hXR
    have heq : (hmImproveProg I I' X p).run' 0 = ⇑X' :=
      Theorem2Proof.isOutput_unique H H' p X hX hH (Qset H' X p) hQ s hs XR _ _ hout_prog hout_X'
    have hp := (p_not_irrelevant H H' p X hX hH (Qset H' X p) hQ).2 s hs hT XR X' hout_X'
    exact ⟨X', heq, hcore, hp, hcost⟩
