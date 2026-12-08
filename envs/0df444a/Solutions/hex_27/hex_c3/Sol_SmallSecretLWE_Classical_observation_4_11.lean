-- Prove2me | solution 1 for SmallSecretLWE.Classical.observation_4_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:33:14.658918+00:00
-- url     : https://prove2.me/submissions/c0aec9a6-2be4-42a9-8c68-9fbace866ee1

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open scoped Classical
open SmallSecretLWE.Classical

theorem solution {m n q : ℕ} [NeZero q] (k l : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (hA : HasKSparseRows k A) (hl : (k : ℝ) / 2 ≤ l) :
    (∀ e : KEdge A l, ∃ e' : KEdge A l,
      (kikuchi A l).src e' = (kikuchi A l).tgt e ∧ (kikuchi A l).tgt e' = (kikuchi A l).src e ∧
        kColor e' = kColor e) ∧
    (kikuchi A l).IsDeficient kColor 2 := by
  refine ⟨fun e => ⟨kRev e, rfl, ?_, rfl⟩, ?_⟩
  · apply Subtype.ext
    show (kHead e).val + (sgn (!e.1.2.1) : ZMod q) • A e.1.1 = e.1.2.2.val
    simp only [kHead]
    cases e.1.2.1 <;> simp [sgn]
  · intro v a
    constructor
    · -- outgoing edges of colour `a` at `v` are determined by their sign
      refine le_trans (Finset.card_le_card_of_injOn (fun e : KEdge A l => e.1.2.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ?_) (by simp)
      · intro e he e' he' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        apply Subtype.ext
        have h1 : e.1.1 = e'.1.1 := he.2.trans he'.2.symm
        have h3 : e.1.2.2 = e'.1.2.2 := he.1.trans he'.1.symm
        exact Prod.ext h1 (Prod.ext h h3)
    · refine le_trans (Finset.card_le_card_of_injOn (fun e : KEdge A l => e.1.2.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ?_) (by simp)
      · intro e he e' he' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        apply Subtype.ext
        have h1 : e.1.1 = e'.1.1 := he.2.trans he'.2.symm
        have h2 : e.1.2.1 = e'.1.2.1 := h
        have ht : (kHead e).val = (kHead e').val := congrArg Subtype.val (he.1.trans he'.1.symm)
        simp only [kHead] at ht
        rw [h1, h2] at ht
        have h3 : e.1.2.2 = e'.1.2.2 := Subtype.ext (add_right_cancel ht)
        exact Prod.ext h1 (Prod.ext h2 h3)
