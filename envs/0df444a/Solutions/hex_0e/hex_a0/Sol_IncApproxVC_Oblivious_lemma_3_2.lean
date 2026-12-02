-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.439637+00:00
-- url     : https://prove2.me/submissions/9b08def8-bc2d-4b72-bf8f-676b7304a772

import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L32

open IncApproxVC.Oblivious

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem vol_eq (G : Digraph V) (hG : G.Loopless) (A : Finset V) :
    G.vol A = (G.edges.filter fun e => e.1 ∈ A).card := by
  unfold Digraph.vol
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    (by intro e he; simpa using (Finset.mem_filter.1 he).2)]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold Digraph.outDeg Digraph.outBoundary Digraph.edgesBetween
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_compl]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by rw [h2]; exact hv⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2, fun h3 => hG e h1 (h2.trans h3.symm)⟩

theorem card_subtype_edges (G : Digraph V) (p : V × V → Prop) [DecidablePred p] :
    Fintype.card {e : G.edges // p e.1} = (G.edges.filter p).card := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_filter.2 ⟨e.2, he⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact ⟨⟨e, h1⟩, by simpa using h2, rfl⟩

theorem count_missing (G : Digraph V) (A : Finset V) (N : ℕ) :
    (Finset.univ.filter (fun σ : Fin N → G.edges => ¬ ∃ j, (σ j).1.1 ∈ A)).card =
      (G.edges.filter fun e => e.1 ∉ A).card ^ N := by
  rw [← card_subtype_edges G (fun e => e.1 ∉ A)]
  have : (Finset.univ.filter (fun σ : Fin N → G.edges => ¬ ∃ j, (σ j).1.1 ∈ A)).card =
      Fintype.card {σ : Fin N → G.edges // ∀ j, (σ j).1.1 ∉ A} := by
    rw [Fintype.card_subtype]
    congr 1; ext σ; simp
  rw [this, Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : G.edges) => e.1.1 ∉ A)),
    Fintype.card_pi]
  simp

end IncApproxVC.Oblivious.Dev.L32

namespace IncApproxVC.Oblivious

open Dev.L32 in
theorem chk_lemma_3_2 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (ν : ℝ) (hν : 0 < ν) (A : Finset V) (hA : ν ≤ (G.vol A : ℝ)) :
    ((Finset.univ.filter (fun σ : Fin ⌈10 * Real.logb 2 (Fintype.card V) *
          (G.numEdges : ℝ) / ν⌉₊ → G.edges => ∃ j, (σ j).1.1 ∈ A)).card : ℝ) /
        (Fintype.card (Fin ⌈10 * Real.logb 2 (Fintype.card V) * (G.numEdges : ℝ) / ν⌉₊ →
          G.edges) : ℝ) ≥
      1 - (Fintype.card V : ℝ) ^ (-10 : ℝ) := by
  set N := ⌈10 * Real.logb 2 (Fintype.card V) * (G.numEdges : ℝ) / ν⌉₊ with hN
  have hvol := vol_eq G hG A
  have hsum := Finset.card_filter_add_card_filter_not (s := G.edges) (fun e : V × V => e.1 ∈ A)
  set b := (G.edges.filter fun e => e.1 ∉ A).card with hb
  set a := (G.edges.filter fun e => e.1 ∈ A).card with ha
  have hm : G.numEdges = a + b := by unfold Digraph.numEdges; omega
  have hapos : (0 : ℝ) < a := by rw [← hvol] at *; exact lt_of_lt_of_le hν hA
  have hmpos : (0 : ℝ) < G.numEdges := by
    rw [hm]; push_cast; have : (0:ℝ) ≤ b := Nat.cast_nonneg _; linarith
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    have h0 : a = 0 := by simpa [Digraph.vol] using hvol.symm
    rw [h0] at hapos; simp at hapos
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_pos.2 (Finset.univ_nonempty_iff.2 ⟨hAne.choose⟩)
  have hLn : 0 ≤ Real.logb 2 (Fintype.card V) := Real.logb_nonneg (by norm_num) hn1
  have htot : Fintype.card (Fin N → G.edges) = G.numEdges ^ N := by
    simp [Digraph.numEdges]
  have hcnt : (Finset.univ.filter (fun σ : Fin N → G.edges => ∃ j, (σ j).1.1 ∈ A)).card +
      b ^ N = G.numEdges ^ N := by
    rw [← count_missing G A N]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → G.edges)))
      (fun σ : Fin N → G.edges => ∃ j, (σ j).1.1 ∈ A)
    rw [this, ← htot, Finset.card_univ]
  rw [htot]
  have hfrac : ((Finset.univ.filter (fun σ : Fin N → G.edges => ∃ j, (σ j).1.1 ∈ A)).card : ℝ) /
      ((G.numEdges ^ N : ℕ) : ℝ) = 1 - ((b : ℝ) / G.numEdges) ^ N := by
    have h1 : ((Finset.univ.filter (fun σ : Fin N → G.edges => ∃ j, (σ j).1.1 ∈ A)).card : ℝ)
        = ((G.numEdges ^ N : ℕ) : ℝ) - (b : ℝ) ^ N := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hcnt
      push_cast at this ⊢; linarith
    rw [h1]
    push_cast
    have : (G.numEdges : ℝ) ^ N ≠ 0 := pow_ne_zero _ hmpos.ne'
    rw [div_pow]
    field_simp
  rw [hfrac]
  suffices h : ((b : ℝ) / G.numEdges) ^ N ≤ (Fintype.card V : ℝ) ^ (-10 : ℝ) by linarith
  set p : ℝ := (a : ℝ) / G.numEdges with hp
  have hbm : (b : ℝ) / G.numEdges = 1 - p := by
    rw [hp, hm]; push_cast; field_simp; ring
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hmpos, hm]; push_cast
    have : (0:ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  have h0 : 0 ≤ 1 - p := by linarith
  have e1 : (1 - p) ^ N ≤ Real.exp (-p) ^ N :=
    pow_le_pow_left₀ h0 (by linarith [Real.one_sub_le_exp_neg p]) N
  rw [hbm]
  refine e1.trans ?_
  rw [← Real.exp_nat_mul]
  have hNge : 10 * Real.logb 2 (Fintype.card V) * (G.numEdges : ℝ) / ν ≤ N := Nat.le_ceil _
  have hnp : 10 * Real.logb 2 (Fintype.card V) ≤ N * p := by
    have h1 : 10 * Real.logb 2 (Fintype.card V) * (G.numEdges : ℝ) / ν * p ≤ N * p :=
      mul_le_mul_of_nonneg_right hNge (by positivity)
    refine le_trans ?_ h1
    have : 10 * Real.logb 2 (Fintype.card V) * (G.numEdges : ℝ) / ν * p =
        10 * Real.logb 2 (Fintype.card V) * (a / ν) := by
      rw [hp]; field_simp
    rw [this]
    have hav : (1 : ℝ) ≤ a / ν := by
      rw [one_le_div hν]; rw [← hvol] at *; exact hA
    nlinarith
  have hrhs : (Fintype.card V : ℝ) ^ (-10 : ℝ) = Real.exp (Real.log (Fintype.card V) * (-10)) :=
    Real.rpow_def_of_pos (by linarith) _
  rw [hrhs]
  apply Real.exp_le_exp.2
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg hn1
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb] at hnp
  have : Real.log (Fintype.card V) ≤ Real.log (Fintype.card V) / Real.log 2 := by
    rw [le_div_iff₀ hl2p]; nlinarith
  nlinarith

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_3_2 := @IncApproxVC.Oblivious.chk_lemma_3_2
