-- Prove2me | solution 1 for GenSort.claim_3_4
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T11:57:49.546481+00:00
-- url     : https://prove2.me/submissions/75f061c2-030e-42cf-8424-f837af3b5f24

import Mathlib
import Definitions.hex_98.hex_0e.Def_GenSort_k0
import Definitions.hex_c2.hex_9f.Def_GenSort_dPar
import Definitions.hex_21.hex_07.Def_GenSort_Split
import Definitions.hex_c6.hex_bb.Def_GenSort_Hedges
import Definitions.hex_07.hex_8e.Def_GenSort_CoarseGood
import Definitions.hex_54.hex_01.Def_GenSort_flagged
import Definitions.hex_de.hex_6e.Def_GenSort_FlagGood

-- Khanna, Putterman and Song, §3.3, Claim 3.4 (STOC 2027 submission 1433).
open GenSort Finset
open Classical in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (π σ : Equiv.Perm (Fin n)) (sp : Split F σ (dPar n F.card))
    (h31 : CoarseGood F π σ) (z : Fin (k0 n) → Hedges sp)
    (h33 : FlagGood (Hedges sp) Prod.fst Prod.fst π (dPar n F.card)
      (flagged (Hedges sp) Prod.fst Prod.fst π (k0 n) z)) :
    (((Hedges sp).filter fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      flagged (Hedges sp) Prod.fst Prod.fst π (k0 n) z p.2).card : ℝ) ≤ F.card / 16 := by
  classical
  let E := Hedges sp
  let B := badEdges E Prod.fst Prod.fst π
  let Fl := flagged E Prod.fst Prod.fst π (k0 n) z
  let D := E.filter fun p => Fl p.2
  let K := (2 : ℝ) ^ 24 * Real.logb 2 n ^ 2
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    have hz : F.card = 0 := by omega
    rw [hz, Nat.cast_zero] at hf
    exact (not_lt_of_ge (by positivity)) hf
  have log : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hk : 0 < K := by unfold K; positivity
  -- Project a bad split edge back to the original disagreement.
  have bad : B.card ≤ distOrd F π σ := by
    unfold distOrd
    apply card_le_card_of_injOn (fun e : (Fin n × Fin n) × (Fin n × Fin n) => s(e.1.1,e.2.1))
    · intro e he
      obtain ⟨he, lt⟩ := mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨mem,ord⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem, p.2, p.1, Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩), lt, ord⟩
    · intro e he f hff eq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp he).1
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hff).1
      change s(p.1,p.2) = s(q.1,q.2) at eq
      rcases Sym2.eq_iff.mp eq with h | ⟨h₁,h₂⟩
      · cases Prod.ext h.1 h.2
        rfl
      · have lt := (mem_filter.mp hp).2.2
        rw [h₁, h₂] at lt
        exact (lt_asymm lt (mem_filter.mp hq).2.2).elim
  -- Bound the deleted degree by K times the bad degree, separately at each right copy.
  have localBound (v : Fin n × Fin n) :
      ((D.filter fun e => e.2 = v).card : ℝ) ≤
        K * ((B.filter fun e => e.2 = v).card : ℝ) := by
    by_cases h : Fl v
    · have sub : (D.filter fun e => e.2 = v) ⊆ (E.filter fun e => e.2 = v) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
      have deg : (E.filter fun e => e.2 = v).card ≤ dPar n F.card := by
        unfold E Hedges
        rw [filter_image]
        refine card_image_le.trans ?_
        rcases v with ⟨u,j⟩
        simpa only [Prod.mk.injEq] using sp.rc_card u j
      refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans deg)) ?_
      rw [mul_comm]
      apply (div_le_iff₀ hk).mp
      convert (h33 v).1 h using 1
      · rfl
      apply congrArg (fun s : Finset ((Fin n × Fin n) × (Fin n × Fin n)) => (s.card : ℝ))
      ext e
      simp [B, E]
    · have empty : (D.filter fun e => e.2 = v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hd,eq⟩ := mem_filter.mp he
        exact h (eq ▸ (mem_filter.mp hd).2 : Fl v)
      rw [empty, card_empty, Nat.cast_zero]
      positivity
  have total : (D.card : ℝ) ≤ K * B.card := by
    have h := sum_le_sum (s := univ) (fun v _ => localBound v)
    rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h
    rw [card_eq_sum_card_fiberwise (s := D) (f := Prod.snd) (fun _ _ => mem_univ _),
        card_eq_sum_card_fiberwise (s := B) (f := Prod.snd) (fun _ _ => mem_univ _)]
    exact h
  have cap : (B.card : ℝ) ≤ F.card / (16 * K) := by
    refine (Nat.cast_le.mpr bad).trans ?_
    unfold CoarseGood at h31
    unfold K
    rw [show 16 * ((2 : ℝ)^24 * Real.logb 2 n ^ 2) =
        2^28 * Real.logb 2 n ^ 2 by ring]
    exact h31
  change (D.card : ℝ) ≤ _
  have aux := (le_div_iff₀ (by positivity : 0 < 16 * K)).mp cap
  linarith
