-- Prove2me | Definitions.hex_d3.hex_fa.Def_RecGaussColoring_B2R_C2
-- name    : RecGaussColoring_B2R_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:38:34.894522+00:00
-- url     : https://prove2.me/theorems/d3fad361-e474-5f06-9c87-8ee6bf7856c1
-- title:
--   B2R RAM combination, part 2: game and sparse trials
-- statement:
--   Part 2 of the verified integer-RAM implementation of the randomized progress-to-colouring combination (Narang–Tang, Appendix B, Theorem B.2, randomized half).
--
--   It implements and verifies the two branches of one colouring step on the current vertex set $V$ ($m=|V|$):
--
--   1. **GAME** (Karger–Thorup game with Blum's accumulation): repeatedly either peel a vertex $v$ with $\deg_W(v)^q < |W|^p$ into $V_s$, or call the dense program on $G[W]$ (which then lies in the dense domain); a type-1 answer is returned, type-2 answers $S$ are accumulated into an independent set $U$ (removing $S\cup N(S)$), and a type-3 answer is a forced merge. At the end $V_s$ is $m^\beta$-degenerate.
--   2. **SPARSE**: keep the vertices of $V_s$ of low degree (more than $m/8$ of them by degeneracy), call the sparse program on $8\cdot 4^q$ disjoint copies of the induced graph (so that the copies graph lies in the sparse domain), validate each answer, and repeat $n+2$ times; the best validated copy gives an independent set of size $\ge m/(K f(n))$ except with probability $2^{-(n+2)}$.
-- source:
--   Narang–Tang, STOC'27 #295, Appendix B, Theorem B.2 (p. 26); Blum 1994 Lemma 1; Karger–Thorup 2012 §8

import Definitions.hex_b2.hex_71.Def_RecGaussColoring_B2R_C1

set_option maxHeartbeats 1000000

open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
def Degen {n : ℕ} (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (D : ℝ) : Prop :=
  ∃ ord : Fin n → ℕ, (∀ v ∈ Vs, ∀ x ∈ Vs, ord v = ord x → v = x) ∧
    ∀ v ∈ Vs, (((Vs.filter fun x => ord v < ord x ∧ A v x).card : ℕ) : ℝ) < D
structure GPre (P : Prm) (W n STEP : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (NB : ℕ) (σ : ℕ → ℤ) : Prop where
  fpre : FPre P W n STEP A V NB σ
  m : σ 40 = V.card
  big : M0 P ≤ V.card
  w : IsSet σ (rg P n 10) n V
  vs : IsSet σ (rg P n 11) n ∅
  u : IsSet σ (rg P n 12) n ∅
  r2 : σ 41 = 0
  gd : σ 42 = 0
structure GPost (P : Prm) (n STEP : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  frame : ∀ j, 16 ≤ j → ¬ FX P n NB j → σ j = σ0 j
  m : σ 40 = V.card
  nb : ∃ NB' : ℕ, σ 24 = NB' ∧ NB ≤ NB' ∧ NB' ≤ NB + (n + 1) * STEP ∧ ∀ a, NB' ≤ a → σ a = 0
  res : (σ 42 = 2 ∧ FRes P n A V σ ∧ Big P n V σ) ∨
    (σ 42 = 1 ∧ ∃ (Wf Vs U : Finset (Fin n)) (R2 : ℕ), IsSet σ (rg P n 10) n Wf ∧
      IsSet σ (rg P n 11) n Vs ∧ IsSet σ (rg P n 12) n U ∧ σ 41 = R2 ∧ Vs ⊆ V ∧ U ⊆ V ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬ A x y) ∧
      (R2 : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * U.card ∧ (0 < R2 → U.Nonempty) ∧
      V.card ≤ Vs.card + R2 + Wf.card ∧ 2 * Wf.card < V.card ∧
      Degen A Vs ((V.card : ℝ) ^ P.β))
def KG (P : Prm) (n : ℕ) : ℕ := (n + 1) * P.pd.eval n
structure SPre (P : Prm) (W n STEP : ℕ) (A : Fin n → Fin n → Prop) (V Vs : Finset (Fin n))
    (NB : ℕ) (σ : ℕ → ℤ) : Prop where
  lay : Lay P n STEP σ
  stepok : STEPOK P n STEP
  wok : WOK P n STEP W
  symm : ∀ i j, A i j → A j i
  irr : ∀ i, ¬ A i i
  mat : IsMat σ (rg P n 0) n A
  col3 : ∃ κ : Fin n → Fin 3, ∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y
  nb : σ 24 = NB
  nb0 : rg P n 21 ≤ NB
  nbmax : NB + (n + 2) * STEP ≤ NBmax P n STEP
  fresh : ∀ a, NB ≤ a → σ a = 0
  m : σ 40 = V.card
  big : M0 P ≤ V.card
  vs : IsSet σ (rg P n 11) n Vs
  sub : Vs ⊆ V
  quarter : V.card < 4 * Vs.card
  degen : Degen A Vs ((V.card : ℝ) ^ P.β)
structure SPost (P : Prm) (n STEP : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  frame : ∀ j, 16 ≤ j → ¬ FX P n NB j → σ j = σ0 j
  nb : ∃ NB' : ℕ, σ 24 = NB' ∧ NB ≤ NB' ∧ NB' ≤ NB + (n + 2) * STEP ∧ ∀ a, NB' ≤ a → σ a = 0
  res : σ 26 = 1 ∧ ∃ S : Finset (Fin n), IsSet σ (rg P n 5) n S ∧ S.Nonempty ∧ S ⊆ V ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬ A x y
def KS (P : Prm) (n : ℕ) : ℕ := (n + 2) * P.ps.eval (tP P * n)
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
variable {n : ℕ}
def emb (W : Finset (Fin n)) : Fin W.card ↪o Fin n := W.orderEmbOfFin rfl
theorem emb_mem (W : Finset (Fin n)) (a : Fin W.card) : emb W a ∈ W :=
  Finset.orderEmbOfFin_mem _ _ _
theorem emb_surj (W : Finset (Fin n)) (x : Fin n) (hx : x ∈ W) : ∃ a, emb W a = x := by
  have : x ∈ Set.range (emb W) := by
    rw [emb, Finset.range_orderEmbOfFin]; exact hx
  exact this
theorem copies_n (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) :
    (copiesGraph A W 1).n = W.card := by simp [copiesGraph]
theorem pos_lt (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (b : Fin (copiesGraph A W 1).n) :
    b.val < W.card := lt_of_lt_of_eq b.isLt (copies_n A W)
def pE (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (b : Fin (copiesGraph A W 1).n) : Fin n :=
  emb W ⟨b.val, pos_lt A W b⟩
theorem pE_inj (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) : Function.Injective (pE A W) := by
  intro a b h
  have := (emb W).injective h
  ext; simpa using this
theorem pE_mem (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (b : Fin (copiesGraph A W 1).n) :
    pE A W b ∈ W := emb_mem _ _
theorem pE_surj (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (x : Fin n) (hx : x ∈ W) :
    ∃ b, pE A W b = x := by
  obtain ⟨a, rfl⟩ := emb_surj W x hx
  exact ⟨⟨a.val, by rw [copies_n]; exact a.isLt⟩, rfl⟩
theorem cEmb_pE (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (b : Fin (copiesGraph A W 1).n) :
    cEmb W b = pE A W b := by
  unfold cEmb pE emb
  congr 1
  ext
  simp only
  exact Nat.mod_eq_of_lt (pos_lt A W b)
def cE (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) : Fin (copiesGraph A W 1).n ↪ Fin n :=
  ⟨pE A W, pE_inj A W⟩
theorem cE_apply (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (b : Fin (copiesGraph A W 1).n) :
    cE A W b = pE A W b := rfl
theorem adj_iff (A : Fin n → Fin n → Prop) (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i)
    (W : Finset (Fin n)) (a b : Fin (copiesGraph A W 1).n) :
    (copiesGraph A W 1).G.Adj a b ↔ A (pE A W a) (pE A W b) := by
  have ha : a.val / W.card = 0 := Nat.div_eq_of_lt (pos_lt A W a)
  have hb : b.val / W.card = 0 := Nat.div_eq_of_lt (pos_lt A W b)
  rw [← cEmb_pE, ← cEmb_pE]
  have key : (copiesGraph A W 1).G.Adj a b ↔ (a ≠ b ∧
      ((a.val / W.card = b.val / W.card ∧ A (cEmb W a) (cEmb W b)) ∨
       (b.val / W.card = a.val / W.card ∧ A (cEmb W b) (cEmb W a)))) :=
    SimpleGraph.fromRel_adj _ _ _
  rw [key]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.2
    · exact hs _ _ h.2
  · intro h
    refine ⟨fun e => ?_, Or.inl ⟨by rw [ha, hb], h⟩⟩
    subst e; exact hi _ h
def markSet (W : Finset (Fin n)) (l : List ℤ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin W.card => l.getD a.val 0 = 1).map (emb W).toEmbedding
theorem mem_markSet (W : Finset (Fin n)) (l : List ℤ) (x : Fin n) :
    x ∈ markSet W l ↔ ∃ a : Fin W.card, l.getD a.val 0 = 1 ∧ emb W a = x := by
  unfold markSet
  simp
def markUpTo (W : Finset (Fin n)) (l : List ℤ) (j : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin W.card => a.val < j ∧ l.getD a.val 0 = 1).map (emb W).toEmbedding
theorem markUpTo_card (W : Finset (Fin n)) (l : List ℤ) :
    markUpTo W l W.card = markSet W l := by
  unfold markUpTo markSet
  congr 1
  ext a
  simp
theorem markUpTo_zero (W : Finset (Fin n)) (l : List ℤ) : markUpTo W l 0 = ∅ := by
  unfold markUpTo
  ext x; simp
theorem mem_markUpTo (W : Finset (Fin n)) (l : List ℤ) (j : ℕ) (x : Fin n) :
    x ∈ markUpTo W l j ↔ ∃ a : Fin W.card, a.val < j ∧ l.getD a.val 0 = 1 ∧ emb W a = x := by
  unfold markUpTo
  simp [and_assoc]
theorem markUpTo_succ (W : Finset (Fin n)) (l : List ℤ) (j : ℕ) (hj : j < W.card) :
    markUpTo W l (j + 1) =
      if l.getD j 0 = 1 then insert (emb W ⟨j, hj⟩) (markUpTo W l j) else markUpTo W l j := by
  ext x
  split_ifs with h
  · rw [Finset.mem_insert, mem_markUpTo, mem_markUpTo]
    constructor
    · rintro ⟨a, ha, hl, rfl⟩
      by_cases e : a.val = j
      · left; congr 1; ext; exact e
      · right; exact ⟨a, by omega, hl, rfl⟩
    · rintro (rfl | ⟨a, ha, hl, rfl⟩)
      · exact ⟨⟨j, hj⟩, by simp, h, rfl⟩
      · exact ⟨a, by omega, hl, rfl⟩
  · rw [mem_markUpTo, mem_markUpTo]
    constructor
    · rintro ⟨a, ha, hl, rfl⟩
      refine ⟨a, ?_, hl, rfl⟩
      by_contra hc
      have : a.val = j := by omega
      rw [this] at hl; exact h hl
    · rintro ⟨a, ha, hl, rfl⟩
      exact ⟨a, by omega, hl, rfl⟩
theorem decode_mark {A : Fin n → Fin n → Prop} {W : Finset (Fin n)} {l : List ℤ}
    {S' : Finset (Fin (copiesGraph A W 1).n)} (hD : DecodesSet (copiesGraph A W 1) l S') :
    (∀ b : Fin (copiesGraph A W 1).n, l.getD b.val 0 = 1 ↔ b ∈ S') ∧
    (∀ a : ℕ, a < W.card → l.getD a 0 = 0 ∨ l.getD a 0 = 1) ∧ l.length = W.card := by
  obtain ⟨hlen, hget⟩ := hD
  refine ⟨fun b => ?_, fun a ha => ?_, by rw [hlen, copies_n]⟩
  · rw [hget b]; by_cases h : b ∈ S' <;> simp [h]
  · have := hget ⟨a, by rw [copies_n]; exact ha⟩
    simp only at this
    rw [this]; split_ifs <;> simp
theorem markSet_eq {A : Fin n → Fin n → Prop} {W : Finset (Fin n)} {l : List ℤ}
    {S' : Finset (Fin (copiesGraph A W 1).n)} (hD : DecodesSet (copiesGraph A W 1) l S') :
    markSet W l = S'.map (cE A W) := by
  have h1 := (decode_mark hD).1
  ext x
  rw [mem_markSet]
  simp only [Finset.mem_map, cE_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let b : Fin (copiesGraph A W 1).n := ⟨a.val, by rw [copies_n]; exact a.isLt⟩
    exact ⟨b, (h1 b).1 ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b.val, pos_lt A W b⟩, (h1 b).2 hb, rfl⟩
theorem markSet_card {A : Fin n → Fin n → Prop} {W : Finset (Fin n)} {l : List ℤ}
    {S' : Finset (Fin (copiesGraph A W 1).n)} (hD : DecodesSet (copiesGraph A W 1) l S') :
    (markSet W l).card = S'.card := by
  rw [markSet_eq hD, Finset.card_map]
theorem markSet_sub (W : Finset (Fin n)) (l : List ℤ) : markSet W l ⊆ W := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := (mem_markSet W l x).1 hx
  exact emb_mem _ _
theorem markSet_indep {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i)
    (hi : ∀ i, ¬ A i i) {W : Finset (Fin n)} {l : List ℤ}
    {S' : Finset (Fin (copiesGraph A W 1).n)} (hD : DecodesSet (copiesGraph A W 1) l S')
    (hI : Independent (copiesGraph A W 1) S') :
    ∀ x ∈ markSet W l, ∀ y ∈ markSet W l, ¬ A x y := by
  rw [markSet_eq hD]
  intro x hx y hy
  simp only [Finset.mem_map, cE_apply] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  intro hA
  exact hI a ha b hb ((adj_iff A hs hi W a b).2 hA)
def remSet (A : Fin n → Fin n → Prop) (W S : Finset (Fin n)) : Finset (Fin n) :=
  W.filter fun x => x ∈ S ∨ ∃ y ∈ S, A x y
theorem remSet_card_le {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i)
    (hi : ∀ i, ¬ A i i) {W : Finset (Fin n)} {l : List ℤ}
    {S' : Finset (Fin (copiesGraph A W 1).n)} (hD : DecodesSet (copiesGraph A W 1) l S') :
    (remSet A W (markSet W l)).card ≤
      (markSet W l).card + (neighbors (copiesGraph A W 1) S').card := by
  have hsub : remSet A W (markSet W l) ⊆ markSet W l ∪
      (neighbors (copiesGraph A W 1) S').map (cE A W) := by
    intro x hx
    simp only [remSet, Finset.mem_filter] at hx
    obtain ⟨hxW, hx | ⟨y, hy, hA⟩⟩ := hx
    · exact Finset.mem_union_left _ hx
    · apply Finset.mem_union_right
      rw [markSet_eq hD] at hy
      simp only [Finset.mem_map, cE_apply] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨a, rfl⟩ := pE_surj A W x hxW
      simp only [Finset.mem_map, cE_apply]
      refine ⟨a, ?_, rfl⟩
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, hb, (adj_iff A hs hi W b a).2 (hs _ _ hA)⟩
  calc (remSet A W (markSet W l)).card
      ≤ (markSet W l ∪ (neighbors (copiesGraph A W 1) S').map (cE A W)).card :=
        Finset.card_le_card hsub
    _ ≤ (markSet W l).card + ((neighbors (copiesGraph A W 1) S').map (cE A W)).card :=
        Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_map]
theorem rpow_lt_of_pow_lt {d w p q : ℕ} (hq : 0 < q) (h : d ^ q < w ^ p) :
    (d : ℝ) < (w : ℝ) ^ ((p : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : (0 : ℝ) ≤ (w : ℝ) ^ ((p : ℝ) / q) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Real.rpow_lt_rpow_iff (Nat.cast_nonneg d) hw hq']
  rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (ne_of_gt hq'),
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h
theorem le_rpow_of_pow_le {d w p q : ℕ} (hq : 0 < q) (h : w ^ p ≤ d ^ q) :
    (w : ℝ) ^ ((p : ℝ) / q) ≤ (d : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : (0 : ℝ) ≤ (w : ℝ) ^ ((p : ℝ) / q) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Real.rpow_le_rpow_iff hw (Nat.cast_nonneg d) hq']
  rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (ne_of_gt hq'),
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h
def degW (A : Fin n → Fin n → Prop) (W : Finset (Fin n)) (w : Fin n) : ℕ :=
  (W.filter fun x => A w x).card
theorem degree_copies (A : Fin n → Fin n → Prop) (hs : ∀ i j, A i j → A j i)
    (hi : ∀ i, ¬ A i i) (W : Finset (Fin n)) (a : Fin (copiesGraph A W 1).n)
    [Fintype ((copiesGraph A W 1).G.neighborSet a)] :
    (copiesGraph A W 1).G.degree a = degW A W (pE A W a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : ((copiesGraph A W 1).G.neighborFinset a).map (cE A W) =
      W.filter fun x => A (pE A W a) x := by
    ext x
    simp only [Finset.mem_map, cE_apply, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨pE_mem A W b, (adj_iff A hs hi W a b).1 hb⟩
    · rintro ⟨hx, hA⟩
      obtain ⟨c, rfl⟩ := pE_surj A W x hx
      exact ⟨c, (adj_iff A hs hi W a c).2 hA, rfl⟩
  rw [degW, ← this, Finset.card_map]
theorem dense_domain (P : Prm) (hP : Ok P) (A : Fin n → Fin n → Prop)
    (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i) (V W : Finset (Fin n)) (hWV : W ⊆ V)
    (hcol : ∃ κ : Fin n → Fin 3, ∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y)
    (hn0 : P.n0 + 1 ≤ W.card) (hdeg : ∀ w ∈ W, W.card ^ P.p ≤ degW A W w ^ P.q) :
    DenseDomain P.β P.n0 (copiesGraph A W 1) := by
  refine ⟨?_, ?_, by rw [copies_n]; omega⟩
  · obtain ⟨κ, hκ⟩ := hcol
    exact ⟨SimpleGraph.Coloring.mk (fun a => κ (pE A W a)) (fun {a b} hab =>
      hκ _ (hWV (pE_mem A W a)) _ (hWV (pE_mem A W b)) ((adj_iff A hs hi W a b).1 hab))⟩
  · haveI : Nonempty (Fin (copiesGraph A W 1).n) := ⟨⟨0, by rw [copies_n]; omega⟩⟩
    unfold minDeg
    obtain ⟨v, hv⟩ := (copiesGraph A W 1).G.exists_minimal_degree_vertex
    rw [hv, degree_copies A hs hi W v, hP.hβ]
    have := le_rpow_of_pow_le hP.hq (hdeg _ (pE_mem A W v))
    rw [copies_n]; exact this
theorem tag3_pair {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i)
    {V W : Finset (Fin n)} (hWV : W ⊆ V) (u' v' : Fin (copiesGraph A W 1).n) (hne : u' ≠ v')
    (hid : ∀ color : Fin (copiesGraph A W 1).n → Fin 3,
      (∀ i j, (copiesGraph A W 1).G.Adj i j → color i ≠ color j) → color u' = color v') :
    pE A W u' ≠ pE A W v' ∧ pE A W u' ∈ V ∧ pE A W v' ∈ V ∧
      ∀ κ : Fin n → Fin 3, (∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y) →
        κ (pE A W u') = κ (pE A W v') := by
  refine ⟨fun e => hne (pE_inj A W e), hWV (pE_mem A W u'), hWV (pE_mem A W v'), ?_⟩
  intro κ hκ
  exact hid (fun a => κ (pE A W a)) (fun a b hab =>
    hκ _ (hWV (pE_mem A W a)) _ (hWV (pE_mem A W b)) ((adj_iff A hs hi W a b).1 hab))
theorem sp_nonneg (α : ℝ) (k m : ℕ) : 0 ≤ softPower α k m := by
  unfold softPower
  apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply pow_nonneg
  apply Real.log_nonneg
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith
theorem sp_mono {α : ℝ} (hα : 0 < α) (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    softPower α k a ≤ softPower α k b := by
  unfold softPower
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  apply mul_le_mul (Real.rpow_le_rpow ha hab hα.le)
  · apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    exact Real.log_le_log (by linarith) (by linarith)
  · exact pow_nonneg (Real.log_nonneg (by linarith)) _
  · exact Real.rpow_nonneg (by linarith) _
def DInv (A : Fin n → Fin n → Prop) (V W Vs : Finset (Fin n)) (ord : Fin n → ℕ) (B : ℝ) : Prop :=
  (∀ v ∈ Vs, ∀ x ∈ Vs, ord v = ord x → v = x) ∧
  ∀ v ∈ Vs, (((V.filter fun x => (x ∈ W ∨ (x ∈ Vs ∧ ord v < ord x)) ∧ A v x).card : ℕ) : ℝ) < B
theorem DInv.empty (A : Fin n → Fin n → Prop) (V W : Finset (Fin n)) (ord : Fin n → ℕ) (B : ℝ) :
    DInv A V W ∅ ord B := ⟨by simp, by simp⟩
theorem DInv.degen {A : Fin n → Fin n → Prop} {V W Vs : Finset (Fin n)} {ord : Fin n → ℕ} {B : ℝ}
    (h : DInv A V W Vs ord B) (hVs : Vs ⊆ V) : Degen A Vs B := by
  refine ⟨ord, h.1, fun v hv => lt_of_le_of_lt ?_ (h.2 v hv)⟩
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hVs hx.1, Or.inr ⟨hx.1, hx.2.1⟩, hx.2.2⟩)
theorem DInv.shrink {A : Fin n → Fin n → Prop} {V W W' Vs : Finset (Fin n)} {ord : Fin n → ℕ}
    {B : ℝ} (h : DInv A V W Vs ord B) (hW : W' ⊆ W) : DInv A V W' Vs ord B := by
  refine ⟨h.1, fun v hv => lt_of_le_of_lt ?_ (h.2 v hv)⟩
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    rcases hx.2.1 with h1 | h1
    · exact ⟨hx.1, Or.inl (hW h1), hx.2.2⟩
    · exact ⟨hx.1, Or.inr h1, hx.2.2⟩)
theorem DInv.peel {A : Fin n → Fin n → Prop} {V W Vs : Finset (Fin n)} {ord : Fin n → ℕ}
    {B : ℝ} (h : DInv A V W Vs ord B) (J : ℕ) (hJ : ∀ v ∈ Vs, ord v < J) (w : Fin n) (hwW : w ∈ W)
    (hw : w ∉ Vs) (hdeg : ((degW A W w : ℕ) : ℝ) < B) :
    DInv A V (W.erase w) (insert w Vs) (Function.update ord w J) B ∧
      ∀ v ∈ insert w Vs, Function.update ord w J v < J + 1 := by
  have hord : ∀ v ∈ Vs, Function.update ord w J v = ord v := fun v hv =>
    Function.update_of_ne (fun e => hw (by rw [← e]; exact hv)) _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv x hx he
    rw [Finset.mem_insert] at hv hx
    rcases hv with rfl | hv <;> rcases hx with rfl | hx
    · rfl
    · rw [Function.update_self, hord x hx] at he; have := hJ x hx; omega
    · rw [Function.update_self, hord v hv] at he; have := hJ v hv; omega
    · rw [hord v hv, hord x hx] at he; exact h.1 v hv x hx he
  · intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · refine lt_of_le_of_lt ?_ hdeg
      exact_mod_cast Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Function.update_self]
          at hx ⊢
        refine ⟨?_, hx.2.2⟩
        rcases hx.2.1 with h1 | ⟨h1 | h1, h2⟩
        · exact h1.2
        · subst h1; rw [Function.update_self] at h2; omega
        · rw [hord x h1] at h2; have := hJ x h1; omega)
    · refine lt_of_le_of_lt ?_ (h.2 v hv)
      exact_mod_cast Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert] at hx ⊢
        refine ⟨hx.1, ?_, hx.2.2⟩
        rcases hx.2.1 with h1 | ⟨h1 | h1, h2⟩
        · exact Or.inl h1.2
        · subst h1; exact Or.inl hwW
        · rw [hord v hv, hord x h1] at h2; exact Or.inr ⟨h1, h2⟩)
  · intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simp
    · rw [hord v hv]; have := hJ v hv; omega
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
def Fr (X : ℕ → Prop) (σ0 σ : ℕ → ℤ) : Prop := ∀ a, ¬ X a → σ a = σ0 a
theorem Fr.refl (X : ℕ → Prop) (σ : ℕ → ℤ) : Fr X σ σ := fun _ _ => rfl
theorem Fr.trans {X Y : ℕ → Prop} {a b c : ℕ → ℤ} (h1 : Fr X a b) (h2 : Fr Y b c) :
    Fr (fun j => X j ∨ Y j) a c := fun j hj => by
  rw [h2 j (fun h => hj (Or.inr h)), h1 j (fun h => hj (Or.inl h))]
theorem Fr.mono {X Y : ℕ → Prop} {a b : ℕ → ℤ} (h : Fr X a b) (hXY : ∀ j, X j → Y j) : Fr Y a b :=
  fun j hj => h j (fun h' => hj (hXY j h'))
theorem Fr.upd {X : ℕ → Prop} {a b : ℕ → ℤ} (h : Fr X a b) (i : ℕ) (z : ℤ) (hi : X i) :
    Fr X a (Function.update b i z) := fun j hj => by
  rw [Function.update_of_ne (fun e => hj (by rw [e]; exact hi))]; exact h j hj
theorem Fr.tr {X : ℕ → Prop} {a b c : ℕ → ℤ} (h1 : Fr X a b) (h2 : Fr X b c) : Fr X a c :=
  (h1.trans h2).mono (fun _ h => by rcases h with h | h <;> exact h)
theorem SHT.of_eq {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl
def SUML (i acc r : ℕ) (hiE : Ex) (S : St) : St :=
  .seq (.asg acc (.c 0)) (St.forL i hiE (.seq S (.asg acc (.add (.v acc) (.v r)))))
theorem sum_ht {W : ℕ} (i acc r : ℕ) (hiE : Ex) (S : St) (X : ℕ → Prop) (σ0 : ℕ → ℤ)
    (N : ℕ) (F : ℕ → ℤ) (TS : ℕ)
    (hi16 : 16 ≤ i) (ha16 : 16 ≤ acc) (hr16 : 16 ≤ r) (hXi : X i) (hXa : X acc)
    (hia : i ≠ acc) (hra : r ≠ acc) (hdi : hiE.depth ≤ 14)
    (hE : ∀ σ, Fr X σ0 σ → hiE.ok W σ ∧ hiE.eval σ = N)
    (hN : N + 2 < 2 ^ W)
    (hFW : ∀ j < N, (∑ t ∈ Finset.range (j + 1), F t).natAbs < 2 ^ W)
    (hbody : ∀ j < N, ∀ σ, Fr X σ0 σ → σ i = j →
      SHT W S (· = σ) (fun σ' => Fr (fun a => X a ∧ a ≠ i ∧ a ≠ acc) σ σ' ∧ σ' r = F j) TS) :
    SHT W (SUML i acc r hiE S) (· = σ0)
      (fun σ => Fr X σ0 σ ∧ σ acc = ∑ t ∈ Finset.range N, F t)
      (2 + forCost N hiE.size (TS + 4)) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hN
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => Fr X σ0 σ ∧ σ acc = ∑ t ∈ Finset.range j, F t
  have h0 : SHT W (.asg acc (.c 0)) (· = σ0) (fun σ => Fr X σ0 σ ∧ σ acc = 0) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ
    rw [hσ]
    exact ⟨ha16, by simp [Ex.ok], (Fr.refl X σ0).upd acc _ hXa, by simp [Ex.eval]⟩
  have h := SHT.forL (W := W) (i := i) (hi := hiE)
    (body := .seq S (.asg acc (.add (.v acc) (.v r))))
    (P := fun σ => Fr X σ0 σ ∧ σ acc = 0) N Inv (Tb := TS + 4) hi16 hdi hN
    (fun σ hσ => ⟨hσ.1.upd i 0 hXi, by rw [Function.update_of_ne hia.symm, hσ.2]; simp⟩)
    (fun j σ _ hI => hE σ hI.1)
    (fun j σ z hI => ⟨hI.1.upd i z hXi, by rw [Function.update_of_ne hia.symm]; exact hI.2⟩)
    (fun j hj => by
      apply SHT.of_eq
      rintro σ ⟨hI, hσi⟩
      have hS := hbody j hj σ hI.1 hσi
      refine SHT.seq (R := fun σ' => Fr (fun a => X a ∧ a ≠ i ∧ a ≠ acc) σ σ' ∧ σ' r = F j) hS ?_
      apply SHT.of_eq
      rintro σ' ⟨hfr, hr⟩
      have hfr' : Fr X σ0 σ' := fun a ha => by
        rw [hfr a (fun h => ha h.1), hI.1 a ha]
      have hi' : σ' i = j := by rw [hfr i (fun h => h.2.1 rfl), hσi]
      have hacc : σ' acc = ∑ t ∈ Finset.range j, F t := by
        rw [hfr acc (fun h => h.2.2 rfl), hI.2]
      apply SHT.asg (by simp [Ex.depth])
      intro σ'' hσ''
      rw [hσ'']
      refine ⟨ha16, ⟨by simp [Ex.ok]; omega, by simp [Ex.ok]; omega, ?_⟩, ⟨hfr'.upd acc _ hXa, ?_⟩, ?_⟩
      · simp only [Ex.eval, hacc, hr]; rw [← Finset.sum_range_succ]; exact hFW j hj
      · simp only [Function.update_self, Ex.eval, hacc, hr]; rw [Finset.sum_range_succ]
      · rw [Function.update_of_ne hia]; exact hi')
  have := SHT.seq h0 h
  refine this.mono (fun _ h => h) (fun σ ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩) ?_
  simp
theorem forCost_mono {N N' S S' T T' : ℕ} (h1 : N ≤ N') (h2 : S ≤ S') (h3 : T ≤ T') :
    forCost N S T ≤ forCost N' S' T' := by
  unfold forCost
  have : N * (T + 4 + (1 + (S + 2)) + 2) ≤ N' * (T' + 4 + (1 + (S' + 2)) + 2) :=
    Nat.mul_le_mul h1 (by omega)
  omega
def eR (k : ℕ) : Ex := .add (.v 30) (.mul (.c k) (.v 29))
structure Ctx (W n R0 Z : ℕ) (σ : ℕ → ℤ) : Prop where
  h21 : σ 21 = n
  h30 : σ 30 = R0
  h29 : σ 29 = Z
  hZ : n * n + n + 4 ≤ Z
  hR0 : 130 ≤ R0
  hW : 4 * (R0 + 22 * Z) < 2 ^ W
theorem Ctx.fr {W n R0 Z : ℕ} {σ σ' : ℕ → ℤ} (h : Ctx W n R0 Z σ) {X : ℕ → Prop}
    (hf : Fr X σ σ') (h21 : ¬ X 21) (h29 : ¬ X 29) (h30 : ¬ X 30) : Ctx W n R0 Z σ' :=
  ⟨by rw [hf 21 h21, h.h21], by rw [hf 30 h30, h.h30], by rw [hf 29 h29, h.h29], h.hZ, h.hR0, h.hW⟩
theorem eR_eval {W n R0 Z : ℕ} {σ : ℕ → ℤ} (h : Ctx W n R0 Z σ) (k : ℕ) :
    Ex.eval σ (eR k) = ((R0 + k * Z : ℕ) : ℤ) := by
  simp only [eR, Ex.eval, h.h30, h.h29]; push_cast; ring
theorem eR_ok {W n R0 Z : ℕ} {σ : ℕ → ℤ} (h : Ctx W n R0 Z σ) (k : ℕ) (hk : k ≤ 21) :
    Ex.ok W σ (eR k) := by
  have hW := h.hW
  have hk' : k * Z ≤ 21 * Z := Nat.mul_le_mul_right _ hk
  simp only [eR, Ex.ok, Ex.eval, h.h30, h.h29]
  refine ⟨by norm_num, ⟨?_, by norm_num, ?_⟩, ?_⟩
  · simp only [Int.natAbs_natCast]
    have := h.hZ
    omega
  · have : ((k : ℤ) * (Z : ℤ)).natAbs = k * Z := by
      rw [show (k : ℤ) * Z = ((k * Z : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [this]; omega
  · have : ((R0 : ℤ) + (k : ℤ) * (Z : ℤ)).natAbs = R0 + k * Z := by
      rw [show (R0 : ℤ) + k * Z = ((R0 + k * Z : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [this]; omega
theorem add_eR_ok {W n R0 Z : ℕ} {σ : ℕ → ℤ} (h : Ctx W n R0 Z σ) (k : ℕ) (hk : k ≤ 21)
    (e : Ex) (o : ℕ) (he : Ex.ok W σ e) (hev : Ex.eval σ e = o) (ho : o < Z) :
    Ex.ok W σ (.add (eR k) e) ∧ Ex.eval σ (.add (eR k) e) = ((R0 + k * Z + o : ℕ) : ℤ) := by
  have hW := h.hW
  have hk' : k * Z ≤ 21 * Z := Nat.mul_le_mul_right _ hk
  have hv : Ex.eval σ (.add (eR k) e) = ((R0 + k * Z + o : ℕ) : ℤ) := by
    simp only [Ex.eval, eR_eval h, hev]; push_cast; ring
  refine ⟨⟨eR_ok h k hk, he, ?_⟩, hv⟩
  have := hv; simp only [Ex.eval] at this; rw [this, Int.natAbs_natCast]; omega
theorem rd_eR_ok {W n R0 Z : ℕ} {σ : ℕ → ℤ} (h : Ctx W n R0 Z σ) (k : ℕ) (hk : k ≤ 21)
    (e : Ex) (o : ℕ) (he : Ex.ok W σ e) (hev : Ex.eval σ e = o) (ho : o < Z) :
    Ex.ok W σ (.rd (.add (eR k) e)) ∧ Ex.eval σ (.rd (.add (eR k) e)) = σ (R0 + k * Z + o) := by
  obtain ⟨h1, h2⟩ := add_eR_ok h k hk e o he hev ho
  have := h.hR0
  refine ⟨⟨h1, by rw [h2]; push_cast; omega⟩, ?_⟩
  simp only [Ex.eval] at h2 ⊢
  rw [h2, Int.toNat_natCast]
theorem v_ok {W : ℕ} {σ : ℕ → ℤ} (i : ℕ) (hi : 16 ≤ i) : Ex.ok W σ (.v i) := hi
theorem isSet_val {σ : ℕ → ℤ} {b n : ℕ} {S : Finset (Fin n)} (h : IsSet σ b n S) (t : ℕ)
    (ht : t < n) : σ (b + t) = if (⟨t, ht⟩ : Fin n) ∈ S then 1 else 0 := h ⟨t, ht⟩
theorem isSet_fr {σ σ' : ℕ → ℤ} {b n : ℕ} {S : Finset (Fin n)} (h : IsSet σ b n S)
    (hf : ∀ t, t < n → σ' (b + t) = σ (b + t)) : IsSet σ' b n S :=
  fun i => by rw [hf i.val i.isLt]; exact h i
theorem isSet_upd {σ : ℕ → ℤ} {b n : ℕ} {S S' : Finset (Fin n)} (h : IsSet σ b n S) (w : Fin n)
    (hS : ∀ x, x ≠ w → (x ∈ S ↔ x ∈ S')) (z : ℤ) (hz : z = if w ∈ S' then 1 else 0) :
    IsSet (Function.update σ (b + w.val) z) b n S' := by
  intro i
  by_cases hi : i = w
  · subst hi; rw [Function.update_self, hz]
  · rw [Function.update_of_ne (fun e => hi (Fin.ext (by omega))), h i]
    simp only [hS i hi]
theorem isMat_val {σ : ℕ → ℤ} {b n : ℕ} {A : Fin n → Fin n → Prop} (h : IsMat σ b n A)
    (w t : Fin n) : σ (b + w.val * n + t.val) = if A w t then 1 else 0 := h w t
theorem idx_lt {w t n : ℕ} (hw : w < n) (ht : t < n) : w * n + t < n * n := by
  have : (w + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hw
  nlinarith
def COUNTW : St := SUML 46 44 47 (.v 21) (.asg 47 (.rd (.add (eR 10) (.v 46))))
def TCW (n : ℕ) : ℕ := 2 + forCost n 1 (12 + 4)
theorem sum_flags {n : ℕ} (S : Finset (Fin n)) :
    (∑ t ∈ Finset.range n, (if h : t < n then (if (⟨t, h⟩ : Fin n) ∈ S then (1 : ℤ) else 0)
      else 0)) = S.card := by
  rw [Finset.sum_range (fun t => if h : t < n then (if (⟨t, h⟩ : Fin n) ∈ S then (1 : ℤ) else 0)
    else 0)]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  rw [Finset.sum_boole]
  simp
theorem sum_flags_le {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (j : ℕ) :
    (∑ t ∈ Finset.range j, (if h : t < n then (if P ⟨t, h⟩ then (1 : ℤ) else 0) else 0)) ≤ j ∧
    0 ≤ (∑ t ∈ Finset.range j, (if h : t < n then (if P ⟨t, h⟩ then (1 : ℤ) else 0) else 0)) := by
  constructor
  · calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum (fun t _ => by split_ifs <;> norm_num)
      _ = j := by simp
  · exact Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
theorem countw_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc : Finset (Fin n))
    (hW : IsSet σ (R0 + 10 * Z) n Wc) :
    SHT W COUNTW (· = σ) (fun σ' => Fr (fun a => a = 44 ∨ a = 46 ∨ a = 47) σ σ' ∧
      σ' 44 = Wc.card) (TCW n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  let F : ℕ → ℤ := fun t => if h : t < n then (if (⟨t, h⟩ : Fin n) ∈ Wc then 1 else 0) else 0
  have h := sum_ht (W := W) 46 44 47 (.v 21) (.asg 47 (.rd (.add (eR 10) (.v 46))))
    (fun a => a = 44 ∨ a = 46 ∨ a = 47) σ n F ((Ex.rd (.add (eR 10) (.v 46))).size + 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 21 (by simp), hc.h21]⟩)
    (by nlinarith)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := sum_flags_le (fun x => x ∈ Wc) (j + 1)
      have h3 : (j + 1 : ℕ) < 2 ^ W := by nlinarith
      have key : ∀ x : ℤ, 0 ≤ x → x ≤ ((j + 1 : ℕ) : ℤ) → x.natAbs < 2 ^ W := by
        intro x h1 h2; omega
      exact key _ h2 h1)
    (fun j hj σ' hf hi => by
      have hc' := hc.fr hf (by simp) (by simp) (by simp)
      obtain ⟨hok, hev⟩ := rd_eR_ok hc' 10 (by norm_num) (.v 46) j (by simp [Ex.ok])
        (by simp [Ex.eval, hi]) (by omega)
      apply SHT.asg (by simp [Ex.depth, eR])
      rintro σ'' rfl
      refine ⟨by norm_num, hok, fun a ha => ?_, ?_⟩
      · rw [Function.update_of_ne (fun e => ha ⟨Or.inr (Or.inr e), by omega, by omega⟩)]
      · rw [Function.update_self, hev, hf _ (by simp; omega), isSet_val hW j hj]
        simp only [F, dif_pos hj])
  refine (h.mono (fun _ h => h) (fun σ' ⟨h1, h2⟩ => ⟨h1, by rw [h2]; exact sum_flags Wc⟩) ?_)
  simp only [TCW, Ex.size, eR]
  exact Nat.add_le_add_left (forCost_mono le_rfl le_rfl (by norm_num)) _
theorem sum_flagsP {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ t ∈ Finset.range n, (if h : t < n then (if P ⟨t, h⟩ then (1 : ℤ) else 0)
      else 0)) = (Finset.univ.filter P).card := by
  rw [Finset.sum_range (fun t => if h : t < n then (if P ⟨t, h⟩ then (1 : ℤ) else 0) else 0)]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  rw [Finset.sum_boole]
theorem natAbs_small (x : ℤ) (j W : ℕ) (h1 : 0 ≤ x) (h2 : x ≤ j) (h3 : j < 2 ^ W) :
    x.natAbs < 2 ^ W := by omega
def DEGB : St := SUML 51 48 52 (.v 21)
  (.asg 52 (.mul (.rd (.add (eR 10) (.v 51))) (.rd (.add (eR 0) (.add (.mul (.v 46) (.v 21)) (.v 51))))))
def TDG (n : ℕ) : ℕ := 2 + forCost n 1 40
theorem degb_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc : Finset (Fin n))
    (A : Fin n → Fin n → Prop) (hW : IsSet σ (R0 + 10 * Z) n Wc) (hM : IsMat σ R0 n A)
    (w : Fin n) (h46 : σ 46 = w.val) :
    SHT W DEGB (· = σ) (fun σ' => Fr (fun a => a = 48 ∨ a = 51 ∨ a = 52) σ σ' ∧
      σ' 48 = degW A Wc w) (TDG n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  let F : ℕ → ℤ := fun t => if h : t < n then
    (if (⟨t, h⟩ ∈ Wc ∧ A w ⟨t, h⟩) then 1 else 0) else 0
  have h := sum_ht (W := W) 51 48 52 (.v 21)
    (.asg 52 (.mul (.rd (.add (eR 10) (.v 51))) (.rd (.add (eR 0) (.add (.mul (.v 46) (.v 21)) (.v 51))))))
    (fun a => a = 48 ∨ a = 51 ∨ a = 52) σ n F
    ((Ex.mul (.rd (.add (eR 10) (.v 51))) (.rd (.add (eR 0) (.add (.mul (.v 46) (.v 21)) (.v 51))))).size + 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 21 (by simp), hc.h21]⟩)
    (by nlinarith)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := sum_flags_le (fun x => x ∈ Wc ∧ A w x) (j + 1)
      exact natAbs_small _ (j + 1) W h2 h1 (by nlinarith))
    (fun j hj σ' hf hi => by
      have hc' := hc.fr hf (by simp) (by simp) (by simp)
      have h46' : σ' 46 = w.val := by rw [hf 46 (by simp), h46]
      have hwn := idx_lt w.isLt hj
      obtain ⟨hok1, hev1⟩ := rd_eR_ok hc' 10 (by norm_num) (.v 51) j (by simp [Ex.ok])
        (by simp [Ex.eval, hi]) (by omega)
      have hok2' : Ex.ok W σ' (.add (.mul (.v 46) (.v 21)) (.v 51)) := by
        simp only [Ex.ok, Ex.eval, h46', hc'.h21, hi]
        refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩
        · rw [show (w.val : ℤ) * n = ((w.val * n : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
          nlinarith
        · rw [show (w.val : ℤ) * n + j = ((w.val * n + j : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
          nlinarith
      obtain ⟨hok2, hev2⟩ := rd_eR_ok hc' 0 (by norm_num) (.add (.mul (.v 46) (.v 21)) (.v 51))
        (w.val * n + j) hok2' (by simp only [Ex.eval, h46', hc'.h21, hi]; push_cast; ring)
        (by omega)
      have hv1 : σ' (R0 + 10 * Z + j) = if (⟨j, hj⟩ : Fin n) ∈ Wc then 1 else 0 := by
        rw [hf _ (by simp; omega), isSet_val hW j hj]
      have hv2 : σ' (R0 + 0 * Z + (w.val * n + j)) = if A w ⟨j, hj⟩ then 1 else 0 := by
        rw [hf _ (by simp; omega), show R0 + 0 * Z + (w.val * n + j) = R0 + w.val * n + j by ring]
        exact isMat_val hM w ⟨j, hj⟩
      apply SHT.asg (by simp [Ex.depth, eR])
      rintro σ'' rfl
      refine ⟨by norm_num, ⟨hok1, hok2, ?_⟩, fun a ha => ?_, ?_⟩
      · rw [hev1, hev2, hv1, hv2]
        split_ifs <;> simp only [mul_one, mul_zero, Int.natAbs_one, Int.natAbs_zero] <;> omega
      · rw [Function.update_of_ne (fun e => ha ⟨Or.inr (Or.inr e), by omega, by omega⟩)]
      · rw [Function.update_self]
        simp only [Ex.eval] at hev1 hev2 ⊢
        rw [hev1, hev2, hv1, hv2]
        simp only [F, dif_pos hj]
        split_ifs <;> simp_all)
  refine (h.mono (fun _ h => h) (fun σ' ⟨h1, h2⟩ => ⟨h1, ?_⟩) ?_)
  · rw [h2]
    refine (sum_flagsP (fun x => x ∈ Wc ∧ A w x)).trans ?_
    unfold degW
    congr 2
    ext x; simp
  · simp only [TDG, Ex.size, eR]
    exact Nat.add_le_add_left (forCost_mono le_rfl le_rfl (by norm_num)) _
def POWB (dst src k e : ℕ) : St :=
  .seq (.asg dst (.c 1)) (St.forL k (.c e) (.asg dst (.mul (.v dst) (.v src))))
def TPW (e : ℕ) : ℕ := 2 + forCost e 1 4
theorem pow_ht {W : ℕ} (σ : ℕ → ℤ) (dst src k e : ℕ) (hd : 16 ≤ dst) (hs : 16 ≤ src)
    (hk : 16 ≤ k) (h1 : src ≠ dst) (h2 : src ≠ k) (h3 : dst ≠ k) (hx : 0 ≤ σ src)
    (hb : ∀ j ≤ e, (σ src).natAbs ^ j < 2 ^ W) (he : e + 2 < 2 ^ W) :
    SHT W (POWB dst src k e) (· = σ) (fun σ' => Fr (fun a => a = dst ∨ a = k) σ σ' ∧
      σ' dst = σ src ^ e) (TPW e) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at he
  have h0 : SHT W (.asg dst (.c 1)) (· = σ)
      (fun σ' => Fr (fun a => a = dst ∨ a = k) σ σ' ∧ σ' dst = 1) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ' rfl
    exact ⟨hd, by simp [Ex.ok, hW0], (Fr.refl _ _).upd dst _ (Or.inl rfl), by simp [Ex.eval]⟩
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => Fr (fun a => a = dst ∨ a = k) σ σ' ∧
    σ' dst = σ src ^ j
  have hl := SHT.forL (W := W) (i := k) (hi := .c e) (body := .asg dst (.mul (.v dst) (.v src)))
    (P := fun σ' => Fr (fun a => a = dst ∨ a = k) σ σ' ∧ σ' dst = 1) e Inv (Tb := 4)
    hk (by simp [Ex.depth]) he
    (fun σ' ⟨hf, hv⟩ => ⟨hf.upd k 0 (Or.inr rfl), by rw [Function.update_of_ne h3, hv]; simp⟩)
    (fun j σ' _ _ => ⟨by simp [Ex.ok]; omega, by simp [Ex.eval]⟩)
    (fun j σ' z ⟨hf, hv⟩ => ⟨hf.upd k z (Or.inr rfl), by rw [Function.update_of_ne h3, hv]⟩)
    (fun j hj => by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨⟨hf, hv⟩, hi⟩
      have hsrc : σ' src = σ src := hf src (by rintro (h | h) <;> simp_all)
      refine ⟨hd, ⟨hd, hs, ?_⟩, ⟨hf.upd dst _ (Or.inl rfl), ?_⟩, ?_⟩
      · simp only [Ex.eval, hv, hsrc]
        rw [← pow_succ, Int.natAbs_pow]; exact hb (j + 1) hj
      · simp only [Function.update_self, Ex.eval, hv, hsrc]; ring
      · rw [Function.update_of_ne (Ne.symm h3)]; exact hi)
  refine (SHT.seq h0 hl).mono (fun _ h => h) (fun σ' ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩) ?_
  simp only [TPW, Ex.size]; omega
def FBODY (p q : ℕ) : St := .ite (.rd (.add (eR 10) (.v 46))) (.c 0) .skip
  (.seq DEGB (.seq (POWB 49 48 53 q) (.seq (POWB 50 44 53 p)
    (.ite (.v 50) (.v 49) .skip (.asg 45 (.v 46))))))
def FINDLOW (p q : ℕ) : St := .seq (.asg 45 (.v 21)) (St.forL 46 (.v 21) (FBODY p q))
def TFB (n p q : ℕ) : ℕ := 17 + TDG n + TPW q + TPW p
def TFL (n p q : ℕ) : ℕ := 2 + forCost n 1 (TFB n p q)
def FLres {n : ℕ} (A : Fin n → Fin n → Prop) (Wc : Finset (Fin n)) (p q : ℕ) (j : ℕ) (σ : ℕ → ℤ) :
    Prop :=
  (σ 45 = n ∧ ∀ w ∈ Wc, w.val < j → Wc.card ^ p ≤ degW A Wc w ^ q) ∨
  (∃ w ∈ Wc, σ 45 = w.val ∧ degW A Wc w ^ q < Wc.card ^ p)
theorem degW_le {n : ℕ} (A : Fin n → Fin n → Prop) (Wc : Finset (Fin n)) (w : Fin n) :
    degW A Wc w ≤ n := by
  unfold degW
  calc _ ≤ Wc.card := Finset.card_filter_le _ _
    _ ≤ n := by simpa using Finset.card_le_univ Wc
theorem card_le_n {n : ℕ} (Wc : Finset (Fin n)) : Wc.card ≤ n := by
  simpa using Finset.card_le_univ Wc
theorem findlow_ht {W n R0 Z : ℕ} (p q : ℕ) (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ)
    (Wc : Finset (Fin n)) (A : Fin n → Fin n → Prop) (hW : IsSet σ (R0 + 10 * Z) n Wc)
    (hM : IsMat σ R0 n A) (h44 : σ 44 = Wc.card)
    (hpw : ∀ e ≤ p + q, (n + 1) ^ e < 2 ^ W) (hpq : p + q + 2 < 2 ^ W) :
    SHT W (FINDLOW p q) (· = σ) (fun σ' => Fr (fun a => 45 ≤ a ∧ a ≤ 53) σ σ' ∧
      FLres A Wc p q n σ') (TFL n p q) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hn2 : n + 2 < 2 ^ W := by nlinarith
  let X : ℕ → Prop := fun a => 45 ≤ a ∧ a ≤ 53
  have h0 : SHT W (.asg 45 (.v 21)) (· = σ) (fun σ' => Fr X σ σ' ∧ σ' 45 = n) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ' rfl
    exact ⟨by norm_num, by simp [Ex.ok], (Fr.refl _ _).upd 45 _ (by simp [X]),
      by simp [Ex.eval, hc.h21]⟩
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => Fr X σ σ' ∧ FLres A Wc p q j σ'
  have hl := SHT.forL (W := W) (i := 46) (hi := .v 21) (body := FBODY p q)
    (P := fun σ' => Fr X σ σ' ∧ σ' 45 = n) n Inv (Tb := TFB n p q) (by norm_num)
    (by simp [Ex.depth]) hn2
    (fun σ' ⟨hf, hv⟩ => ⟨hf.upd 46 0 (by simp [X]),
      Or.inl ⟨by rw [Function.update_of_ne (by norm_num), hv], fun w _ hw => absurd hw (by omega)⟩⟩)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 21 (by simp [X]), hc.h21]⟩)
    (fun j σ' z ⟨hf, hr⟩ => ⟨hf.upd 46 z (by simp [X]), by
      unfold FLres at hr ⊢
      rw [Function.update_of_ne (by norm_num)]; exact hr⟩)
    (fun j hj => by
      apply SHT.of_eq
      rintro σ' ⟨⟨hf, hr⟩, hi⟩
      have hc' := hc.fr hf (by simp [X]) (by simp [X]) (by simp [X])
      have hW' : IsSet σ' (R0 + 10 * Z) n Wc :=
        isSet_fr hW (fun t ht => hf _ (by simp only [X]; omega))
      have hM' : IsMat σ' R0 n A := fun a b => by
        rw [hf _ (by simp only [X]; have := idx_lt a.isLt b.isLt; omega)]; exact hM a b
      have h44' : σ' 44 = Wc.card := by rw [hf 44 (by simp [X]), h44]
      obtain ⟨hokf, hevf⟩ := rd_eR_ok hc' 10 (by norm_num) (.v 46) j (by simp [Ex.ok])
        (by simp [Ex.eval, hi]) (by omega)
      have hflag := isSet_val hW' j hj
      have hcost : TFB n p q = (Ex.rd (.add (eR 10) (.v 46))).size + (Ex.c 0).size +
          (0 + (TDG n + (TPW q + (TPW p + ((Ex.v 50).size + (Ex.v 49).size +
            (0 + ((Ex.v 46).size + 1) + 2))))) + 2) := by
        simp only [TFB, Ex.size, eR]; ring
      rw [hcost]
      apply SHT.ite (by simp [Ex.depth, eR]) (by simp [Ex.depth])
        (fun σ'' h => by rw [h]; exact ⟨hokf, by simp only [Ex.ok, Int.natAbs_zero]; omega⟩)
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ'' ⟨e, hle⟩
        rw [e] at hle ⊢
        rw [hevf, hflag] at hle
        have hjW : (⟨j, hj⟩ : Fin n) ∉ Wc := by intro h; simp [h, Ex.eval] at hle
        refine ⟨⟨hf, ?_⟩, hi⟩
        rcases hr with ⟨h45, hall⟩ | hfound
        · refine Or.inl ⟨h45, fun w hw hwj => hall w hw ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hwj with h | h
          · exact h
          · have e : w = ⟨j, hj⟩ := by ext; exact h
            exact absurd (e ▸ hw) hjW
        · exact Or.inr hfound
      · apply SHT.of_eq
        rintro σ'' ⟨e, hgt⟩
        rw [e] at hgt ⊢
        rw [hevf, hflag] at hgt
        have hjW : (⟨j, hj⟩ : Fin n) ∈ Wc := by by_contra h; simp [h, Ex.eval] at hgt
        set wj : Fin n := ⟨j, hj⟩ with hwj
        have hdeg := degW_le A Wc wj
        have hcard := card_le_n Wc
        refine SHT.seq (R := fun σa => Fr (fun a => a = 48 ∨ a = 51 ∨ a = 52) σ' σa ∧
          σa 48 = degW A Wc wj) (degb_ht σ' hc' Wc A hW' hM' wj (by rw [hi])) ?_
        apply SHT.of_eq
        rintro σa ⟨hfa, ha48⟩
        refine SHT.seq (R := fun σb => Fr (fun a => a = 49 ∨ a = 53) σa σb ∧
          σb 49 = σa 48 ^ q) (pow_ht σa 49 48 53 q (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by rw [ha48]; positivity)
            (fun e he => by
              rw [ha48, Int.natAbs_natCast]
              calc degW A Wc wj ^ e ≤ (n + 1) ^ e := Nat.pow_le_pow_left (by omega) _
                _ < 2 ^ W := hpw e (by omega))
            (by omega)) ?_
        apply SHT.of_eq
        rintro σb ⟨hfb, hb49⟩
        have hb44 : σb 44 = Wc.card := by
          rw [hfb 44 (by simp), hfa 44 (by simp), h44']
        refine SHT.seq (R := fun σc => Fr (fun a => a = 50 ∨ a = 53) σb σc ∧
          σc 50 = σb 44 ^ p) (pow_ht σb 50 44 53 p (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by rw [hb44]; positivity)
            (fun e he => by
              rw [hb44, Int.natAbs_natCast]
              calc Wc.card ^ e ≤ (n + 1) ^ e := Nat.pow_le_pow_left (by omega) _
                _ < 2 ^ W := hpw e (by omega))
            (by omega)) ?_
        apply SHT.of_eq
        rintro σc ⟨hfc, hc50⟩
        have hc49 : σc 49 = (degW A Wc wj : ℤ) ^ q := by
          rw [hfc 49 (by simp), hb49, ha48]
        have hfrc : Fr X σ σc := by
          have := (((hf.trans hfa).trans hfb).trans hfc)
          exact this.mono (fun a ha => by simp only [X] at ha ⊢; omega)
        have hc46 : σc 46 = j := by
          rw [hfc 46 (by simp), hfb 46 (by simp), hfa 46 (by simp), hi]
        have hc45 : σc 45 = σ' 45 := by
          rw [hfc 45 (by simp), hfb 45 (by simp), hfa 45 (by simp)]
        rw [hb44] at hc50
        apply SHT.ite (by simp [Ex.depth]) (by simp [Ex.depth])
          (fun σd h => by rw [h]; exact ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
        · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
          rintro σd ⟨e, hle⟩
          rw [e] at hle ⊢
          simp only [Ex.eval, hc50, hc49] at hle
          have hle' : Wc.card ^ p ≤ degW A Wc wj ^ q := by exact_mod_cast hle
          refine ⟨⟨hfrc, ?_⟩, hc46⟩
          unfold FLres
          rw [hc45]
          rcases hr with ⟨h45, hall⟩ | hfound
          · refine Or.inl ⟨h45, fun w hw hwj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hwj with h | h
            · exact hall w hw h
            · have : w = wj := Fin.ext h
              rw [this]; exact hle'
          · exact Or.inr hfound
        · apply SHT.asg (by simp [Ex.depth])
          rintro σd ⟨e, hgt'⟩
          rw [e] at hgt' ⊢
          simp only [Ex.eval, hc50, hc49] at hgt'
          have hlt : degW A Wc wj ^ q < Wc.card ^ p := by
            push_neg at hgt'; exact_mod_cast hgt'
          refine ⟨by norm_num, by simp [Ex.ok], ⟨hfrc.upd 45 _ (by simp [X]), ?_⟩, ?_⟩
          · unfold FLres
            refine Or.inr ⟨wj, hjW, ?_, hlt⟩
            simp [Ex.eval, hc46, hwj]
          · rw [Function.update_of_ne (by norm_num)]; exact hc46)
  refine (SHT.seq h0 hl).mono (fun _ h => h) (fun σ' ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩) ?_
  simp only [TFL, Ex.size]; omega
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
theorem c_ok' {W : ℕ} {σ : ℕ → ℤ} (z : ℤ) (h : z.natAbs < 2 ^ W) : Ex.ok W σ (.c z) := h
theorem asg_ht {W : ℕ} (σ : ℕ → ℤ) (i : ℕ) (hi : 16 ≤ i) (e : Ex) (z : ℤ) (hd : e.depth ≤ 16)
    (he : e.ok W σ) (hz : e.eval σ = z) :
    SHT W (.asg i e) (· = σ) (· = Function.update σ i z) (e.size + 1) :=
  SHT.asg hd (fun σ' h => by subst h; exact ⟨hi, he, by rw [hz]⟩)
theorem wr_eR_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (k : ℕ) (hk : k ≤ 21)
    (e : Ex) (o : ℕ) (he : Ex.ok W σ e) (hev : Ex.eval σ e = o) (ho : o < Z) (hde : e.depth ≤ 12)
    (v : Ex) (z : ℤ) (hv : v.ok W σ) (hvz : v.eval σ = z) (hdv : v.depth ≤ 15) :
    SHT W (.wr (.add (eR k) e) v) (· = σ) (· = Function.update σ (R0 + k * Z + o) z)
      ((Ex.add (eR k) e).size + v.size + 1) := by
  obtain ⟨h1, h2⟩ := add_eR_ok hc k hk e o he hev ho
  have := hc.hR0
  apply SHT.wr (by simp [Ex.depth, eR]; omega) hdv
  intro σ' h; subst h
  refine ⟨h1, hv, by rw [h2]; push_cast; omega, ?_⟩
  rw [h2, Int.toNat_natCast, hvz]
def PEEL : St := .seq (.wr (.add (eR 10) (.v 45)) (.c 0)) (.wr (.add (eR 11) (.v 45)) (.c 1))
theorem peel_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (w : ℕ) (hw : w < n)
    (h45 : σ 45 = w) :
    SHT W PEEL (· = σ)
      (· = Function.update (Function.update σ (R0 + 10 * Z + w) 0) (R0 + 11 * Z + w) 1) 18 := by
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hWW := hc.hW
  have hW0 : 2 < 2 ^ W := by omega
  have s1 := wr_eR_ht σ hc 10 (by norm_num) (.v 45) w (by simp [Ex.ok]) (by simp [Ex.eval, h45])
    (by omega) (by simp [Ex.depth]) (.c 0) 0 (c_ok' 0 (by rw [Int.natAbs_zero]; omega))
    (by simp [Ex.eval]) (by simp [Ex.depth])
  have hc1 : Ctx W n R0 Z (Function.update σ (R0 + 10 * Z + w) 0) :=
    hc.fr (X := fun a => a = R0 + 10 * Z + w) (fun a ha => Function.update_of_ne ha _ _)
      (by omega) (by omega) (by omega)
  have h45' : Function.update σ (R0 + 10 * Z + w) 0 45 = w := by
    rw [Function.update_of_ne (by omega), h45]
  have s2 := wr_eR_ht _ hc1 11 (by norm_num) (.v 45) w (by simp [Ex.ok]) (by simp [Ex.eval, h45'])
    (by omega) (by simp [Ex.depth]) (.c 1) 1 (c_ok' 1 (by rw [Int.natAbs_one]; omega))
    (by simp [Ex.eval]) (by simp [Ex.depth])
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by simp [Ex.size, eR])
def DSETUP : St := .seq (.asg 100 (eR 10)) (.asg 101 (.c 1))
theorem dsetup_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) :
    SHT W DSETUP (· = σ)
      (· = Function.update (Function.update σ 100 ((R0 + 10 * Z : ℕ) : ℤ)) 101 1) 8 := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  refine (SHT.seq (asg_ht σ 100 (by norm_num) (eR 10) _ (by simp [Ex.depth, eR])
    (eR_ok hc 10 (by norm_num)) (eR_eval hc 10)) (asg_ht _ 101 (by norm_num) (.c 1) 1
      (by simp [Ex.depth]) (c_ok' 1 (by rw [Int.natAbs_one]; omega)) (by simp [Ex.eval]))).mono
    (fun _ h => h) (fun _ h => h) (by simp [Ex.size, eR])
def CLR (k : ℕ) : St := St.forL 55 (.v 21) (.wr (.add (eR k) (.v 55)) (.c 0))
def TCL (n : ℕ) : ℕ := forCost n 1 9
theorem clr_ht {W n R0 Z : ℕ} (k : ℕ) (hk : k ≤ 21) (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) :
    SHT W (CLR k) (· = σ) (fun σ' => Fr (fun a => a = 55 ∨ (R0 + k * Z ≤ a ∧ a < R0 + k * Z + n))
      σ σ' ∧ IsSet σ' (R0 + k * Z) n ∅) (TCL n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hn2 : n + 2 < 2 ^ W := by nlinarith
  let Y : ℕ → Prop := fun a => a = 55 ∨ (R0 + k * Z ≤ a ∧ a < R0 + k * Z + n)
  have hl := SHT.forL (W := W) (i := 55) (hi := .v 21) (body := .wr (.add (eR k) (.v 55)) (.c 0))
    (P := (· = σ)) n (fun j σ' => Fr Y σ σ' ∧ ∀ t < j, σ' (R0 + k * Z + t) = 0) (Tb := 9)
    (by norm_num) (by simp [Ex.depth]) hn2
    (fun σ' h => by subst h; exact ⟨(Fr.refl _ _).upd 55 0 (Or.inl rfl), fun t ht => absurd ht (by omega)⟩)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 21 (by simp only [Y]; omega), hc.h21]⟩)
    (fun j σ' z ⟨hf, hz⟩ => ⟨hf.upd 55 z (Or.inl rfl), fun t ht => by
      rw [Function.update_of_ne (by omega)]; exact hz t ht⟩)
    (fun j hj => by
      apply SHT.of_eq
      rintro σ' ⟨⟨hf, hz⟩, hi⟩
      have hc' := hc.fr hf (by simp only [Y]; omega) (by simp only [Y]; omega) (by simp only [Y]; omega)
      refine (wr_eR_ht σ' hc' k hk (.v 55) j (by simp [Ex.ok]) (by simp [Ex.eval, hi]) (by omega)
        (by simp [Ex.depth]) (.c 0) 0 (c_ok' 0 (by rw [Int.natAbs_zero]; omega)) (by simp [Ex.eval])
        (by simp [Ex.depth])).mono (fun _ h => h) ?_ (by simp [Ex.size, eR])
      rintro σ'' rfl
      refine ⟨⟨hf.upd _ _ (Or.inr ⟨by omega, by omega⟩), fun t ht => ?_⟩, ?_⟩
      · by_cases e : t = j
        · subst e; simp
        · rw [Function.update_of_ne (by omega)]; exact hz t (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hi)
  refine hl.mono (fun _ h => h) (fun σ' ⟨⟨hf, hz⟩, _⟩ => ⟨hf, fun i => ?_⟩) (by simp [TCL, Ex.size])
  rw [hz i.val i.isLt]; simp
def MARKL (k : ℕ) : St := St.forL 55 (.v 44)
  (.ite (.rd (.add (eR 7) (.add (.c 2) (.v 55)))) (.c 0) .skip
    (.wr (.add (eR k) (.rd (.add (eR 6) (.v 55)))) (.c 1)))
def TMK (n : ℕ) : ℕ := forCost n 1 29
structure AnsArea (n R0 Z : ℕ) (Wc : Finset (Fin n)) (l : List ℤ) (σ : ℕ → ℤ) : Prop where
  pay : ∀ a, a < Wc.card → σ (R0 + 7 * Z + (2 + a)) = l.getD a 0
  bin : ∀ a, a < Wc.card → l.getD a 0 = 0 ∨ l.getD a 0 = 1
  pos : ∀ a : Fin Wc.card, σ (R0 + 6 * Z + a.val) = ((emb Wc a : Fin n) : ℕ)
theorem AnsArea.fr {n R0 Z : ℕ} {Wc : Finset (Fin n)} {l : List ℤ} {σ σ' : ℕ → ℤ}
    (h : AnsArea n R0 Z Wc l σ) (hf : ∀ a, R0 + 6 * Z ≤ a → a < R0 + 8 * Z → σ' a = σ a)
    (hZ : n * n + n + 4 ≤ Z) : AnsArea n R0 Z Wc l σ' := by
  have hcard := card_le_n Wc
  refine ⟨fun a ha => ?_, h.bin, fun a => ?_⟩
  · rw [hf _ (by omega) (by omega)]; exact h.pay a ha
  · rw [hf _ (by omega) (by have := a.isLt; omega)]; exact h.pos a
theorem markl_ht {W n R0 Z : ℕ} (k : ℕ) (hk : k ≤ 21) (hk67 : k ≠ 6 ∧ k ≠ 7) (σ : ℕ → ℤ)
    (hc : Ctx W n R0 Z σ) (Wc S0 : Finset (Fin n)) (l : List ℤ) (h44 : σ 44 = Wc.card)
    (hA : AnsArea n R0 Z Wc l σ) (hS : IsSet σ (R0 + k * Z) n S0) :
    SHT W (MARKL k) (· = σ) (fun σ' => Fr (fun a => a = 55 ∨ (R0 + k * Z ≤ a ∧ a < R0 + k * Z + n))
      σ σ' ∧ IsSet σ' (R0 + k * Z) n (S0 ∪ markSet Wc l)) (TMK n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hcard := card_le_n Wc
  have hn2 : Wc.card + 2 < 2 ^ W := by nlinarith
  let Y : ℕ → Prop := fun a => a = 55 ∨ (R0 + k * Z ≤ a ∧ a < R0 + k * Z + n)
  have hkZ : ∀ a, R0 + k * Z ≤ a → a < R0 + k * Z + n → ¬ (R0 + 6 * Z ≤ a ∧ a < R0 + 8 * Z) := by
    intro a h1 h2 ⟨h3, h4⟩
    rcases Nat.lt_or_ge k 6 with hk6 | hk6
    · have : k * Z + Z ≤ 6 * Z := by nlinarith
      omega
    · have hk8 : 8 ≤ k := by omega
      have : 8 * Z ≤ k * Z := Nat.mul_le_mul_right _ hk8
      omega
  have hl := SHT.forL (W := W) (i := 55) (hi := .v 44)
    (body := .ite (.rd (.add (eR 7) (.add (.c 2) (.v 55)))) (.c 0) .skip
      (.wr (.add (eR k) (.rd (.add (eR 6) (.v 55)))) (.c 1)))
    (P := (· = σ)) Wc.card (fun j σ' => Fr Y σ σ' ∧ IsSet σ' (R0 + k * Z) n (S0 ∪ markUpTo Wc l j))
    (Tb := 29) (by norm_num) (by simp [Ex.depth]) hn2
    (fun σ' h => by
      subst h
      refine ⟨(Fr.refl _ _).upd 55 0 (Or.inl rfl), ?_⟩
      rw [markUpTo_zero, Finset.union_empty]
      exact isSet_fr hS (fun t ht => Function.update_of_ne (by omega) _ _))
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 44 (by simp only [Y]; omega), h44]⟩)
    (fun j σ' z ⟨hf, hz⟩ => ⟨hf.upd 55 z (Or.inl rfl),
      isSet_fr hz (fun t ht => Function.update_of_ne (by omega) _ _)⟩)
    (fun j hj => by
      apply SHT.of_eq
      rintro σ' ⟨⟨hf, hz⟩, hi⟩
      have hc' := hc.fr hf (by simp only [Y]; omega) (by simp only [Y]; omega) (by simp only [Y]; omega)
      have hA' : AnsArea n R0 Z Wc l σ' :=
        hA.fr (fun a h1 h2 => hf a (by
          simp only [Y]; rintro (h | ⟨h3, h4⟩)
          · omega
          · exact hkZ a h3 h4 ⟨h1, h2⟩)) hZ
      obtain ⟨hok1, hev1⟩ := rd_eR_ok hc' 7 (by norm_num) (.add (.c 2) (.v 55)) (2 + j)
        (by simp only [Ex.ok, Ex.eval, hi]; refine ⟨by norm_num; omega, by norm_num, ?_⟩
            rw [show (2 : ℤ) + j = ((2 + j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega)
        (by simp only [Ex.eval, hi]; push_cast; ring) (by omega)
      have hpay := hA'.pay j hj
      have hbin := hA'.bin j hj
      have hcost : (29 : ℕ) = (Ex.rd (.add (eR 7) (.add (.c 2) (.v 55)))).size + (Ex.c 0).size +
          (0 + ((Ex.add (eR k) (.rd (.add (eR 6) (.v 55)))).size + (Ex.c 1).size + 1) + 2) := by
        simp [Ex.size, eR]
      rw [hcost]
      apply SHT.ite (by simp [Ex.depth, eR]) (by simp [Ex.depth])
        (fun σ'' h => by rw [h]; exact ⟨hok1, by simp only [Ex.ok, Int.natAbs_zero]; omega⟩)
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ'' ⟨e, hle⟩
        rw [e] at hle ⊢
        rw [hev1, hpay] at hle
        have h0 : l.getD j 0 ≠ 1 := by
          intro h1; rw [h1] at hle; simp [Ex.eval] at hle
        refine ⟨⟨hf, ?_⟩, hi⟩
        rw [markUpTo_succ Wc l j hj, if_neg h0]; exact hz
      · apply SHT.of_eq
        rintro σ'' ⟨e, hgt⟩
        rw [e] at hgt ⊢
        rw [hev1, hpay] at hgt
        have h1 : l.getD j 0 = 1 := by
          rcases hbin with h | h
          · rw [h] at hgt; simp [Ex.eval] at hgt
          · exact h
        have hposj := hA'.pos ⟨j, hj⟩
        set x : Fin n := emb Wc ⟨j, hj⟩ with hx
        obtain ⟨hok2, hev2⟩ := rd_eR_ok hc' 6 (by norm_num) (.v 55) j (by simp [Ex.ok])
          (by simp [Ex.eval, hi]) (by omega)
        refine (wr_eR_ht σ' hc' k hk (.rd (.add (eR 6) (.v 55))) x.val hok2 (by rw [hev2]; exact hposj)
          (by have := x.isLt; omega) (by simp [Ex.depth, eR]) (.c 1) 1 (c_ok' 1 (by rw [Int.natAbs_one]; omega))
          (by simp [Ex.eval]) (by simp [Ex.depth])).mono (fun _ h => h) ?_ le_rfl
        rintro σ''' rfl
        refine ⟨⟨hf.upd _ _ (Or.inr ⟨by omega, by have := x.isLt; omega⟩), ?_⟩, ?_⟩
        · rw [markUpTo_succ Wc l j hj, if_pos h1, ← hx]
          apply isSet_upd hz x
          · intro y hy
            simp only [Finset.mem_union, Finset.mem_insert, hy, false_or]
          · simp
        · rw [Function.update_of_ne (by have := x.isLt; omega)]; exact hi)
  refine hl.mono (fun _ h => h) (fun σ' ⟨⟨hf, hz⟩, _⟩ => ⟨hf, ?_⟩) ?_
  · rw [← markUpTo_card]; exact hz
  · simp only [TMK, Ex.size]; exact forCost_mono hcard le_rfl (by norm_num)
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
def DEGH : St := SUML 58 57 59 (.v 21)
  (.asg 59 (.mul (.rd (.add (eR 13) (.v 58))) (.rd (.add (eR 0) (.add (.mul (.v 56) (.v 21)) (.v 58))))))
theorem degh_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (S : Finset (Fin n))
    (A : Fin n → Fin n → Prop) (hW : IsSet σ (R0 + 13 * Z) n S) (hM : IsMat σ R0 n A)
    (w : Fin n) (h56 : σ 56 = w.val) :
    SHT W DEGH (· = σ) (fun σ' => Fr (fun a => a = 57 ∨ a = 58 ∨ a = 59) σ σ' ∧
      σ' 57 = degW A S w) (TDG n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  let F : ℕ → ℤ := fun t => if h : t < n then
    (if (⟨t, h⟩ ∈ S ∧ A w ⟨t, h⟩) then 1 else 0) else 0
  have h := sum_ht (W := W) 58 57 59 (.v 21)
    (.asg 59 (.mul (.rd (.add (eR 13) (.v 58))) (.rd (.add (eR 0) (.add (.mul (.v 56) (.v 21)) (.v 58))))))
    (fun a => a = 57 ∨ a = 58 ∨ a = 59) σ n F
    ((Ex.mul (.rd (.add (eR 13) (.v 58))) (.rd (.add (eR 0) (.add (.mul (.v 56) (.v 21)) (.v 58))))).size + 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 21 (by simp), hc.h21]⟩)
    (by nlinarith)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := sum_flags_le (fun x => x ∈ S ∧ A w x) (j + 1)
      exact natAbs_small _ (j + 1) W h2 h1 (by nlinarith))
    (fun j hj σ' hf hi => by
      have hc' := hc.fr hf (by simp) (by simp) (by simp)
      have h56' : σ' 56 = w.val := by rw [hf 56 (by simp), h56]
      have hwn := idx_lt w.isLt hj
      obtain ⟨hok1, hev1⟩ := rd_eR_ok hc' 13 (by norm_num) (.v 58) j (by simp [Ex.ok])
        (by simp [Ex.eval, hi]) (by omega)
      have hok2' : Ex.ok W σ' (.add (.mul (.v 56) (.v 21)) (.v 58)) := by
        simp only [Ex.ok, Ex.eval, h56', hc'.h21, hi]
        refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩
        · rw [show (w.val : ℤ) * n = ((w.val * n : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
          nlinarith
        · rw [show (w.val : ℤ) * n + j = ((w.val * n + j : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
          nlinarith
      obtain ⟨hok2, hev2⟩ := rd_eR_ok hc' 0 (by norm_num) (.add (.mul (.v 56) (.v 21)) (.v 58))
        (w.val * n + j) hok2' (by simp only [Ex.eval, h56', hc'.h21, hi]; push_cast; ring)
        (by omega)
      have hv1 : σ' (R0 + 13 * Z + j) = if (⟨j, hj⟩ : Fin n) ∈ S then 1 else 0 := by
        rw [hf _ (by simp; omega), isSet_val hW j hj]
      have hv2 : σ' (R0 + 0 * Z + (w.val * n + j)) = if A w ⟨j, hj⟩ then 1 else 0 := by
        rw [hf _ (by simp; omega), show R0 + 0 * Z + (w.val * n + j) = R0 + w.val * n + j by ring]
        exact isMat_val hM w ⟨j, hj⟩
      apply SHT.asg (by simp [Ex.depth, eR])
      rintro σ'' rfl
      refine ⟨by norm_num, ⟨hok1, hok2, ?_⟩, fun a ha => ?_, ?_⟩
      · rw [hev1, hev2, hv1, hv2]
        split_ifs <;> simp only [mul_one, mul_zero, Int.natAbs_one, Int.natAbs_zero] <;> omega
      · rw [Function.update_of_ne (fun e => ha ⟨Or.inr (Or.inr e), by omega, by omega⟩)]
      · rw [Function.update_self]
        simp only [Ex.eval] at hev1 hev2 ⊢
        rw [hev1, hev2, hv1, hv2]
        simp only [F, dif_pos hj]
        split_ifs <;> simp_all)
  refine (h.mono (fun _ h => h) (fun σ' ⟨h1, h2⟩ => ⟨h1, ?_⟩) ?_)
  · rw [h2]
    refine (sum_flagsP (fun x => x ∈ S ∧ A w x)).trans ?_
    unfold degW
    congr 2
    ext x; simp
  · simp only [TDG, Ex.size, eR]
    exact Nat.add_le_add_left (forCost_mono le_rfl le_rfl (by norm_num)) _
def HIT : St := .seq DEGH (.asg 57 (.add (.v 57) (.rd (.add (eR 13) (.v 56)))))
def THT (n : ℕ) : ℕ := TDG n + 11
theorem hit_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (S : Finset (Fin n))
    (A : Fin n → Fin n → Prop) (hS : IsSet σ (R0 + 13 * Z) n S) (hM : IsMat σ R0 n A)
    (w : Fin n) (h56 : σ 56 = w.val) :
    SHT W HIT (· = σ) (fun σ' => Fr (fun a => a = 57 ∨ a = 58 ∨ a = 59) σ σ' ∧
      σ' 57 = degW A S w + (if w ∈ S then 1 else 0)) (THT n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  refine SHT.seq (R := fun σa => Fr (fun a => a = 57 ∨ a = 58 ∨ a = 59) σ σa ∧
    σa 57 = degW A S w) (degh_ht σ hc S A hS hM w h56) ?_
  apply SHT.of_eq
  rintro σa ⟨hfa, ha⟩
  have hca := hc.fr hfa (by simp) (by simp) (by simp)
  have h56a : σa 56 = w.val := by rw [hfa 56 (by simp), h56]
  obtain ⟨hok, hev⟩ := rd_eR_ok hca 13 (by norm_num) (.v 56) w.val (by simp [Ex.ok])
    (by simp [Ex.eval, h56a]) (by have := w.isLt; omega)
  have hval : σa (R0 + 13 * Z + w.val) = if w ∈ S then 1 else 0 := by
    rw [hfa _ (by simp; omega)]; exact hS w
  have hdeg := degW_le A S w
  apply SHT.asg (by simp [Ex.depth, eR])
  rintro σb rfl
  refine ⟨by norm_num, ⟨by simp [Ex.ok], hok, ?_⟩, ⟨hfa.upd 57 _ (Or.inl rfl), ?_⟩⟩
  · simp only [Ex.eval] at hev ⊢
    rw [hev, hval, ha]
    exact natAbs_small _ (n + 1) W (by split_ifs <;> positivity)
      (by split_ifs <;> push_cast <;> omega) (by nlinarith)
  · simp only [Function.update_self, Ex.eval] at hev ⊢
    rw [hev, hval, ha]
theorem hit_pos {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) (w : Fin n) :
    0 < degW A S w + (if w ∈ S then 1 else 0) ↔ (w ∈ S ∨ ∃ y ∈ S, A w y) := by
  unfold degW
  constructor
  · intro h
    by_cases hw : w ∈ S
    · exact Or.inl hw
    · simp only [hw, if_false, add_zero] at h
      obtain ⟨y, hy⟩ := Finset.card_pos.1 h
      simp only [Finset.mem_filter] at hy
      exact Or.inr ⟨y, hy.1, hy.2⟩
  · rintro (hw | ⟨y, hy, hA⟩)
    · simp [hw]
    · have : 0 < (S.filter fun x => A w x).card :=
        Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hA⟩⟩
      omega
theorem hit_posZ {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) (w : Fin n) :
    (0 : ℤ) < (degW A S w : ℤ) + (if w ∈ S then 1 else 0) ↔ (w ∈ S ∨ ∃ y ∈ S, A w y) := by
  rw [← hit_pos]; split_ifs <;> push_cast <;> omega
def RBODY : St := .ite (.rd (.add (eR 10) (.v 56))) (.c 0) .skip
  (.seq HIT (.ite (.v 57) (.c 0) .skip
    (.seq (.wr (.add (eR 10) (.v 56)) (.c 0)) (.asg 41 (.add (.v 41) (.c 1))))))
def REMOVE : St := St.forL 56 (.v 21) RBODY
def TRB (n : ℕ) : ℕ := 28 + THT n
def TRM (n : ℕ) : ℕ := forCost n 1 (TRB n)
theorem filt_succ {n : ℕ} (R : Finset (Fin n)) (j : ℕ) (hj : j < n) :
    (R.filter fun x => x.val < j + 1).card =
      (R.filter fun x => x.val < j).card + (if (⟨j, hj⟩ : Fin n) ∈ R then 1 else 0) := by
  have e : (R.filter fun x => x.val < j + 1) =
      (R.filter fun x => x.val < j) ∪ (R.filter fun x => x.val = j) := by
    ext x; by_cases hx : x ∈ R <;> simp [hx] <;> omega
  have hd : Disjoint (R.filter fun x => x.val < j) (R.filter fun x => x.val = j) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  rw [e, Finset.card_union_of_disjoint hd]
  congr 1
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨⟨j, hj⟩, ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩; ext; exact hx
    · rintro rfl; exact ⟨h, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxj
    exact h (by have : x = ⟨j, hj⟩ := Fin.ext hxj; rw [← this]; exact hx)
theorem remSet_sub {n : ℕ} (A : Fin n → Fin n → Prop) (Wc S : Finset (Fin n)) :
    remSet A Wc S ⊆ Wc := Finset.filter_subset _ _
theorem remove_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc S : Finset (Fin n))
    (A : Fin n → Fin n → Prop) (hW : IsSet σ (R0 + 10 * Z) n Wc) (hS : IsSet σ (R0 + 13 * Z) n S)
    (hM : IsMat σ R0 n A) (R2 : ℕ) (h41 : σ 41 = R2) (hR2 : R2 + Wc.card ≤ n) :
    SHT W REMOVE (· = σ) (fun σ' =>
      Fr (fun a => (56 ≤ a ∧ a ≤ 59) ∨ a = 41 ∨ (R0 + 10 * Z ≤ a ∧ a < R0 + 10 * Z + n)) σ σ' ∧
      IsSet σ' (R0 + 10 * Z) n (Wc.filter fun x => x ∉ remSet A Wc S) ∧
      σ' 41 = R2 + (remSet A Wc S).card) (TRM n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hn2 : n + 2 < 2 ^ W := by nlinarith
  set R := remSet A Wc S with hR
  have hRW : R.card ≤ Wc.card := Finset.card_le_card (remSet_sub A Wc S)
  let Y : ℕ → Prop := fun a => (56 ≤ a ∧ a ≤ 59) ∨ a = 41 ∨ (R0 + 10 * Z ≤ a ∧ a < R0 + 10 * Z + n)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => Fr Y σ σ' ∧
    IsSet σ' (R0 + 10 * Z) n (Wc.filter fun x => ¬ (x.val < j ∧ x ∈ R)) ∧
    σ' 41 = R2 + (R.filter fun x => x.val < j).card
  have hl := SHT.forL (W := W) (i := 56) (hi := .v 21) (body := RBODY) (P := (· = σ)) n Inv
    (Tb := TRB n) (by norm_num) (by simp [Ex.depth]) hn2
    (fun σ' h => by
      subst h
      refine ⟨(Fr.refl _ _).upd 56 0 (Or.inl ⟨le_rfl, by norm_num⟩), ?_, ?_⟩
      · refine isSet_fr ?_ (fun t ht => Function.update_of_ne (by omega) _ _)
        have : (Wc.filter fun x => ¬ (x.val < 0 ∧ x ∈ R)) = Wc := by
          ext x; simp
        rw [this]; exact hW
      · rw [Function.update_of_ne (by norm_num), h41]; simp)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 21 (by simp only [Y]; omega), hc.h21]⟩)
    (fun j σ' z ⟨hf, hz, h41'⟩ => ⟨hf.upd 56 z (Or.inl ⟨le_rfl, by norm_num⟩),
      isSet_fr hz (fun t ht => Function.update_of_ne (by omega) _ _),
      by rw [Function.update_of_ne (by norm_num)]; exact h41'⟩)
    (fun j hj => by
      apply SHT.of_eq
      rintro σ' ⟨⟨hf, hz, h41'⟩, hi⟩
      have hc' := hc.fr hf (by simp only [Y]; omega) (by simp only [Y]; omega) (by simp only [Y]; omega)
      have hS' : IsSet σ' (R0 + 13 * Z) n S :=
        isSet_fr hS (fun t ht => hf _ (by simp only [Y]; omega))
      have hM' : IsMat σ' R0 n A := fun a b => by
        rw [hf _ (by simp only [Y]; have := idx_lt a.isLt b.isLt; omega)]; exact hM a b
      set xj : Fin n := ⟨j, hj⟩ with hxj
      obtain ⟨hokf, hevf⟩ := rd_eR_ok hc' 10 (by norm_num) (.v 56) j (by simp [Ex.ok])
        (by simp [Ex.eval, hi]) (by omega)
      have hflag : σ' (R0 + 10 * Z + j) = if xj ∈ Wc then 1 else 0 := by
        rw [isSet_val hz j hj]; simp [hxj]
      have hcardj : (R.filter fun x => x.val < j).card + (if xj ∈ R then 1 else 0) ≤ R.card := by
        rw [← filt_succ R j hj]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hstay : xj ∉ R → Inv (j + 1) σ' := by
        intro hxR
        refine ⟨hf, ?_, ?_⟩
        · have : (Wc.filter fun x => ¬ (x.val < j + 1 ∧ x ∈ R)) =
              (Wc.filter fun x => ¬ (x.val < j ∧ x ∈ R)) := by
            ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨by omega, h4⟩⟩
            · rintro ⟨h1, h2⟩; refine ⟨h1, fun ⟨h3, h4⟩ => ?_⟩
              by_cases e : x.val = j
              · exact hxR (by have : x = xj := Fin.ext e; rw [← this]; exact h4)
              · exact h2 ⟨by omega, h4⟩
          rw [this]; exact hz
        · rw [h41', filt_succ R j hj, if_neg hxR]; ring
      have hcost : TRB n = (Ex.rd (.add (eR 10) (.v 56))).size + (Ex.c 0).size +
          (0 + (THT n + ((Ex.v 57).size + (Ex.c 0).size + (0 +
            (((Ex.add (eR 10) (.v 56)).size + (Ex.c 0).size + 1) +
             ((Ex.add (.v 41) (.c 1)).size + 1)) + 2))) + 2) := by
        simp only [TRB, Ex.size, eR]; ring
      rw [hcost]
      apply SHT.ite (by simp [Ex.depth, eR]) (by simp [Ex.depth])
        (fun σ'' h => by rw [h]; exact ⟨hokf, by simp only [Ex.ok, Int.natAbs_zero]; omega⟩)
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ'' ⟨e, hle⟩
        rw [e] at hle ⊢
        rw [hevf, hflag] at hle
        have hxW : xj ∉ Wc := by intro h; simp [h, Ex.eval] at hle
        exact ⟨hstay (fun h => hxW (remSet_sub A Wc S h)), hi⟩
      · apply SHT.of_eq
        rintro σ'' ⟨e, hgt⟩
        rw [e] at hgt ⊢
        rw [hevf, hflag] at hgt
        have hxW : xj ∈ Wc := by by_contra h; simp [h, Ex.eval] at hgt
        refine SHT.seq (R := fun σa => Fr (fun a => a = 57 ∨ a = 58 ∨ a = 59) σ' σa ∧
          σa 57 = degW A S xj + (if xj ∈ S then 1 else 0)) (hit_ht σ' hc' S A hS' hM' xj (by rw [hi])) ?_
        apply SHT.of_eq
        rintro σa ⟨hfa, ha57⟩
        have hfra : Fr Y σ σa := (hf.trans hfa).mono (fun a ha => by simp only [Y] at ha ⊢; omega)
        have hza : IsSet σa (R0 + 10 * Z) n (Wc.filter fun x => ¬ (x.val < j ∧ x ∈ R)) :=
          isSet_fr hz (fun t ht => hfa _ (by simp; omega))
        have h41a : σa 41 = R2 + (R.filter fun x => x.val < j).card := by
          rw [hfa 41 (by simp), h41']
        have h56a : σa 56 = j := by rw [hfa 56 (by simp), hi]
        have hca := hc'.fr hfa (by simp) (by simp) (by simp)
        have hiff : xj ∈ R ↔ (0 : ℤ) < (degW A S xj : ℤ) + (if xj ∈ S then 1 else 0) := by
          rw [hit_posZ, hR]; unfold remSet; simp [hxW]
        apply SHT.ite (by simp [Ex.depth]) (by simp [Ex.depth])
          (fun σb h => by rw [h]; exact ⟨by simp [Ex.ok], by simp only [Ex.ok, Int.natAbs_zero]; omega⟩)
        · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
          rintro σb ⟨e, hle⟩
          rw [e] at hle ⊢
          simp only [Ex.eval, ha57] at hle
          have hxR : xj ∉ R := by
            rw [hiff]; exact not_lt.2 hle
          refine ⟨⟨hfra, ?_, ?_⟩, h56a⟩
          · have : (Wc.filter fun x => ¬ (x.val < j + 1 ∧ x ∈ R)) =
                (Wc.filter fun x => ¬ (x.val < j ∧ x ∈ R)) := by
              ext x; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨by omega, h4⟩⟩
              · rintro ⟨h1, h2⟩; refine ⟨h1, fun ⟨h3, h4⟩ => ?_⟩
                by_cases e : x.val = j
                · exact hxR (by have : x = xj := Fin.ext e; rw [← this]; exact h4)
                · exact h2 ⟨by omega, h4⟩
            rw [this]; exact hza
          · rw [h41a, filt_succ R j hj, if_neg hxR]; ring
        · apply SHT.of_eq
          rintro σb ⟨e, hgt'⟩
          rw [e] at hgt' ⊢
          simp only [Ex.eval, ha57] at hgt'
          have hxR : xj ∈ R := by
            rw [hiff]; exact lt_of_not_ge hgt'
          have hcR := hcardj
          rw [if_pos hxR] at hcR
          have s1 := wr_eR_ht σa hca 10 (by norm_num) (.v 56) j (by simp [Ex.ok])
            (by simp [Ex.eval, h56a]) (by omega) (by simp [Ex.depth]) (.c 0) 0
            (c_ok' 0 (by rw [Int.natAbs_zero]; omega)) (by simp [Ex.eval]) (by simp [Ex.depth])
          set σc := Function.update σa (R0 + 10 * Z + j) 0 with hσc
          have h41c : σc 41 = R2 + (R.filter fun x => x.val < j).card := by
            rw [hσc, Function.update_of_ne (by omega), h41a]
          have s2 := asg_ht (W := W) σc 41 (by norm_num) (.add (.v 41) (.c 1))
            ((R2 + (R.filter fun x => x.val < j).card : ℕ) + 1) (by simp [Ex.depth])
            (by
              simp only [Ex.ok, Ex.eval, h41c]
              refine ⟨by norm_num, c_ok' (σ := σc) 1 (by rw [Int.natAbs_one]; omega), ?_⟩
              rw [show (R2 : ℤ) + ((R.filter fun x => x.val < j).card : ℕ) + 1 =
                ((R2 + (R.filter fun x => x.val < j).card + 1 : ℕ) : ℤ) by push_cast; ring,
                Int.natAbs_natCast]
              omega)
            (by simp only [Ex.eval, h41c]; push_cast; ring)
          refine (SHT.seq s1 s2).mono (fun _ h => h) ?_ le_rfl
          rintro σd rfl
          refine ⟨⟨(hfra.upd _ _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).upd 41 _ (Or.inr (Or.inl rfl)),
            ?_, ?_⟩, ?_⟩
          · refine isSet_fr (S := Wc.filter fun x => ¬ (x.val < j + 1 ∧ x ∈ R)) ?_
              (fun t ht => Function.update_of_ne (by omega) _ _)
            apply isSet_upd hza xj
            · intro y hy
              simp only [Finset.mem_filter]
              have : y.val ≠ j := fun e => hy (Fin.ext e)
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨by omega, h4⟩⟩
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨by omega, h4⟩⟩
            · rw [if_neg]; rw [Finset.mem_filter]; push_neg; intro _; exact ⟨by simp [hxj], hxR⟩
          · rw [Function.update_self, filt_succ R j hj, if_pos hxR]; push_cast; ring
          · rw [Function.update_of_ne (by norm_num), hσc, Function.update_of_ne (by omega)]
            exact h56a)
  refine hl.mono (fun _ h => h) (fun σ' ⟨⟨hf, hz, h41'⟩, _⟩ => ⟨hf, ?_, ?_⟩) ?_
  · have : (Wc.filter fun x => ¬ (x.val < n ∧ x ∈ R)) = (Wc.filter fun x => x ∉ R) := by
      ext x; simp [x.isLt]
    rw [← this]; exact hz
  · rw [h41', Finset.filter_true_of_mem (fun x _ => x.isLt)]
  · simp only [TRM, Ex.size]; exact le_rfl
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
theorem region_disj {R0 Z n k k' a : ℕ} (hZ : n ≤ Z) (hkk : k ≠ k') (h1 : R0 + k * Z ≤ a)
    (h2 : a < R0 + k * Z + n) (h3 : R0 + k' * Z ≤ a) (h4 : a < R0 + k' * Z + Z) : False := by
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · have : k * Z + Z ≤ k' * Z := by nlinarith
    omega
  · have : k' * Z + Z ≤ k * Z := by nlinarith
    omega
def TAG1 : St := .seq (CLR 5) (.seq (MARKL 5) (.seq (.asg 26 (.c 1)) (.asg 42 (.c 2))))
def TT1 (n : ℕ) : ℕ := TCL n + (TMK n + (2 + 2))
theorem tag1_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc : Finset (Fin n))
    (l : List ℤ) (h44 : σ 44 = Wc.card) (hA : AnsArea n R0 Z Wc l σ) :
    SHT W TAG1 (· = σ) (fun σ' => Fr (fun a => a = 55 ∨ a = 26 ∨ a = 42 ∨
        (R0 + 5 * Z ≤ a ∧ a < R0 + 5 * Z + n)) σ σ' ∧
      IsSet σ' (R0 + 5 * Z) n (markSet Wc l) ∧ σ' 26 = 1 ∧ σ' 42 = 2) (TT1 n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  refine SHT.seq (R := fun σ1 => Fr (fun a => a = 55 ∨ (R0 + 5 * Z ≤ a ∧ a < R0 + 5 * Z + n))
    σ σ1 ∧ IsSet σ1 (R0 + 5 * Z) n ∅) (clr_ht 5 (by norm_num) σ hc) ?_
  apply SHT.of_eq
  rintro σ1 ⟨hf1, hs1⟩
  have hc1 := hc.fr hf1 (by omega) (by omega) (by omega)
  have hA1 : AnsArea n R0 Z Wc l σ1 := hA.fr (fun a h1 h2 => hf1 a (by
    rintro (h | ⟨h3, h4⟩)
    · omega
    · exact region_disj (k := 5) (k' := if a < R0 + 7 * Z then 6 else 7) (by omega)
        (by split_ifs <;> norm_num) h3 h4 (by split_ifs <;> omega) (by split_ifs <;> omega))) hZ
  refine SHT.seq (R := fun σ2 => Fr (fun a => a = 55 ∨ (R0 + 5 * Z ≤ a ∧ a < R0 + 5 * Z + n))
    σ1 σ2 ∧ IsSet σ2 (R0 + 5 * Z) n (∅ ∪ markSet Wc l))
    (markl_ht 5 (by norm_num) (by norm_num) σ1 hc1 Wc ∅ l (by rw [hf1 44 (by omega), h44]) hA1 hs1) ?_
  apply SHT.of_eq
  rintro σ2 ⟨hf2, hs2⟩
  have s1 := asg_ht (W := W) σ2 26 (by norm_num) (.c 1) 1 (by simp [Ex.depth])
    (c_ok' 1 (by rw [Int.natAbs_one]; omega)) (by simp [Ex.eval])
  have s2 := asg_ht (W := W) (Function.update σ2 26 1) 42 (by norm_num) (.c 2) 2 (by simp [Ex.depth])
    (c_ok' 2 (by norm_num; omega)) (by simp [Ex.eval])
  refine (SHT.seq s1 s2).mono (fun _ h => h) ?_ (by simp [Ex.size])
  rintro σ3 rfl
  have hf12 : Fr (fun a => a = 55 ∨ a = 26 ∨ a = 42 ∨ (R0 + 5 * Z ≤ a ∧ a < R0 + 5 * Z + n))
      σ σ2 := fun a ha => by
    have hY : ¬ (a = 55 ∨ (R0 + 5 * Z ≤ a ∧ a < R0 + 5 * Z + n)) := by
      rintro (h | h)
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inr h)))
    rw [hf2 a hY, hf1 a hY]
  refine ⟨(hf12.upd 26 1 (Or.inr (Or.inl rfl))).upd 42 2 (Or.inr (Or.inr (Or.inl rfl))), ?_,
    by simp, by simp⟩
  rw [Finset.empty_union] at hs2
  exact isSet_fr hs2 (fun t ht => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
def TAG2 : St := .seq (CLR 13) (.seq (MARKL 13) (.seq (MARKL 12) REMOVE))
def TT2 (n : ℕ) : ℕ := TCL n + (TMK n + (TMK n + TRM n))
theorem tag2_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc U : Finset (Fin n))
    (A : Fin n → Fin n → Prop) (l : List ℤ) (R2 : ℕ) (h44 : σ 44 = Wc.card)
    (hA : AnsArea n R0 Z Wc l σ) (hW : IsSet σ (R0 + 10 * Z) n Wc)
    (hU : IsSet σ (R0 + 12 * Z) n U) (hM : IsMat σ R0 n A) (h41 : σ 41 = R2)
    (hR2 : R2 + Wc.card ≤ n) :
    SHT W TAG2 (· = σ) (fun σ' => Fr (fun a => (55 ≤ a ∧ a ≤ 59) ∨ a = 41 ∨
        (R0 + 10 * Z ≤ a ∧ a < R0 + 10 * Z + n) ∨ (R0 + 12 * Z ≤ a ∧ a < R0 + 12 * Z + n) ∨
        (R0 + 13 * Z ≤ a ∧ a < R0 + 13 * Z + n)) σ σ' ∧
      IsSet σ' (R0 + 10 * Z) n (Wc.filter fun x => x ∉ remSet A Wc (markSet Wc l)) ∧
      IsSet σ' (R0 + 12 * Z) n (U ∪ markSet Wc l) ∧
      σ' 41 = R2 + (remSet A Wc (markSet Wc l)).card) (TT2 n) := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hMr : ∀ a b : Fin n, R0 + a.val * n + b.val < R0 + n * n := fun a b => by
    have := idx_lt a.isLt b.isLt; omega
  let X : ℕ → Prop := fun a => (55 ≤ a ∧ a ≤ 59) ∨ a = 41 ∨
    (R0 + 10 * Z ≤ a ∧ a < R0 + 10 * Z + n) ∨ (R0 + 12 * Z ≤ a ∧ a < R0 + 12 * Z + n) ∨
    (R0 + 13 * Z ≤ a ∧ a < R0 + 13 * Z + n)
  refine SHT.seq (R := fun σ1 => Fr (fun a => a = 55 ∨ (R0 + 13 * Z ≤ a ∧ a < R0 + 13 * Z + n))
    σ σ1 ∧ IsSet σ1 (R0 + 13 * Z) n ∅) (clr_ht 13 (by norm_num) σ hc) ?_
  apply SHT.of_eq
  rintro σ1 ⟨hf1, hs1⟩
  have hc1 := hc.fr hf1 (by omega) (by omega) (by omega)
  have hnot13 : ∀ a, (R0 + 13 * Z ≤ a ∧ a < R0 + 13 * Z + n) → ∀ k, k ≠ 13 →
      R0 + k * Z ≤ a → a < R0 + k * Z + Z → False := fun a ⟨h1, h2⟩ k hk h3 h4 =>
    region_disj (k := 13) (k' := k) (by omega) (Ne.symm hk) h1 h2 h3 h4
  have hA1 : AnsArea n R0 Z Wc l σ1 := hA.fr (fun a h1 h2 => hf1 a (by
    rintro (h | h)
    · omega
    · by_cases h7 : a < R0 + 7 * Z
      · exact hnot13 a h 6 (by norm_num) h1 (by omega)
      · exact hnot13 a h 7 (by norm_num) (by omega) (by omega))) hZ
  have hW1 : IsSet σ1 (R0 + 10 * Z) n Wc := isSet_fr hW (fun t ht => hf1 _ (by
    rintro (h | h)
    · omega
    · exact hnot13 _ h 10 (by norm_num) (by omega) (by omega)))
  have hU1 : IsSet σ1 (R0 + 12 * Z) n U := isSet_fr hU (fun t ht => hf1 _ (by
    rintro (h | h)
    · omega
    · exact hnot13 _ h 12 (by norm_num) (by omega) (by omega)))
  have hM1 : IsMat σ1 R0 n A := fun a b => by
    rw [hf1 _ (by
      rintro (h | h)
      · have := hMr a b; omega
      · have := hMr a b; exact hnot13 _ h 0 (by norm_num) (by omega) (by omega))]
    exact hM a b
  refine SHT.seq (R := fun σ2 => Fr (fun a => a = 55 ∨ (R0 + 13 * Z ≤ a ∧ a < R0 + 13 * Z + n))
    σ1 σ2 ∧ IsSet σ2 (R0 + 13 * Z) n (∅ ∪ markSet Wc l))
    (markl_ht 13 (by norm_num) (by norm_num) σ1 hc1 Wc ∅ l (by rw [hf1 44 (by omega), h44]) hA1 hs1) ?_
  apply SHT.of_eq
  rintro σ2 ⟨hf2, hs2⟩
  rw [Finset.empty_union] at hs2
  have hc2 := hc1.fr hf2 (by omega) (by omega) (by omega)
  have hA2 : AnsArea n R0 Z Wc l σ2 := hA1.fr (fun a h1 h2 => hf2 a (by
    rintro (h | h)
    · omega
    · by_cases h7 : a < R0 + 7 * Z
      · exact hnot13 a h 6 (by norm_num) h1 (by omega)
      · exact hnot13 a h 7 (by norm_num) (by omega) (by omega))) hZ
  have hW2 : IsSet σ2 (R0 + 10 * Z) n Wc := isSet_fr hW1 (fun t ht => hf2 _ (by
    rintro (h | h)
    · omega
    · exact hnot13 _ h 10 (by norm_num) (by omega) (by omega)))
  have hU2 : IsSet σ2 (R0 + 12 * Z) n U := isSet_fr hU1 (fun t ht => hf2 _ (by
    rintro (h | h)
    · omega
    · exact hnot13 _ h 12 (by norm_num) (by omega) (by omega)))
  have hM2 : IsMat σ2 R0 n A := fun a b => by
    rw [hf2 _ (by
      rintro (h | h)
      · have := hMr a b; omega
      · have := hMr a b; exact hnot13 _ h 0 (by norm_num) (by omega) (by omega))]
    exact hM1 a b
  have hnot12 : ∀ a, (R0 + 12 * Z ≤ a ∧ a < R0 + 12 * Z + n) → ∀ k, k ≠ 12 →
      R0 + k * Z ≤ a → a < R0 + k * Z + Z → False := fun a ⟨h1, h2⟩ k hk h3 h4 =>
    region_disj (k := 12) (k' := k) (by omega) (Ne.symm hk) h1 h2 h3 h4
  refine SHT.seq (R := fun σ3 => Fr (fun a => a = 55 ∨ (R0 + 12 * Z ≤ a ∧ a < R0 + 12 * Z + n))
    σ2 σ3 ∧ IsSet σ3 (R0 + 12 * Z) n (U ∪ markSet Wc l))
    (markl_ht 12 (by norm_num) (by norm_num) σ2 hc2 Wc U l
      (by rw [hf2 44 (by omega), hf1 44 (by omega), h44]) hA2 hU2) ?_
  apply SHT.of_eq
  rintro σ3 ⟨hf3, hs3⟩
  have hc3 := hc2.fr hf3 (by omega) (by omega) (by omega)
  have hW3 : IsSet σ3 (R0 + 10 * Z) n Wc := isSet_fr hW2 (fun t ht => hf3 _ (by
    rintro (h | h)
    · omega
    · exact hnot12 _ h 10 (by norm_num) (by omega) (by omega)))
  have hS3 : IsSet σ3 (R0 + 13 * Z) n (markSet Wc l) := isSet_fr hs2 (fun t ht => hf3 _ (by
    rintro (h | h)
    · omega
    · exact hnot12 _ h 13 (by norm_num) (by omega) (by omega)))
  have hM3 : IsMat σ3 R0 n A := fun a b => by
    rw [hf3 _ (by
      rintro (h | h)
      · have := hMr a b; omega
      · have := hMr a b; exact hnot12 _ h 0 (by norm_num) (by omega) (by omega))]
    exact hM2 a b
  have h413 : σ3 41 = R2 := by
    rw [hf3 41 (by omega), hf2 41 (by omega), hf1 41 (by omega), h41]
  refine (remove_ht σ3 hc3 Wc (markSet Wc l) A hW3 hS3 hM3 R2 h413 hR2).mono (fun _ h => h) ?_
    le_rfl
  rintro σ4 ⟨hf4, hW4, h414⟩
  refine ⟨?_, hW4, ?_, h414⟩
  · intro a ha
    dsimp only at ha
    simp only [not_or] at ha
    rw [hf4 a (by simp only [not_or]; omega), hf3 a (by simp only [not_or]; omega),
      hf2 a (by simp only [not_or]; omega), hf1 a (by simp only [not_or]; omega)]
  · refine isSet_fr hs3 (fun t ht => hf4 _ ?_)
    rintro (h | h | h)
    · omega
    · omega
    · exact region_disj (k := 10) (k' := 12) (by omega) (by norm_num) h.1 h.2 (by omega) (by omega)
def TAG3 : St := .seq (.asg 26 (.c 3)) (.seq (.asg 27 (.rd (.add (eR 6) (.rd (.add (eR 7) (.c 2))))))
  (.seq (.asg 28 (.rd (.add (eR 6) (.rd (.add (eR 7) (.c 3)))))) (.asg 42 (.c 2))))
def TT3 : ℕ := 40
theorem tag3_ht {W n R0 Z : ℕ} (σ : ℕ → ℤ) (hc : Ctx W n R0 Z σ) (Wc : Finset (Fin n))
    (u v : ℕ) (hu : u < Wc.card) (hv : v < Wc.card) (h2 : σ (R0 + 7 * Z + 2) = u)
    (h3 : σ (R0 + 7 * Z + 3) = v)
    (hpos : ∀ a : Fin Wc.card, σ (R0 + 6 * Z + a.val) = ((emb Wc a : Fin n) : ℕ)) :
    SHT W TAG3 (· = σ) (fun σ' => Fr (fun a => a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 42) σ σ' ∧
      σ' 26 = 3 ∧ σ' 27 = ((emb Wc ⟨u, hu⟩ : Fin n) : ℕ) ∧ σ' 28 = ((emb Wc ⟨v, hv⟩ : Fin n) : ℕ) ∧
      σ' 42 = 2) TT3 := by
  have hWW := hc.hW
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hcard := card_le_n Wc
  have rdpair : ∀ τ : ℕ → ℤ, Ctx W n R0 Z τ → ∀ (o x : ℕ) (hx : x < Wc.card), o < Z →
      τ (R0 + 7 * Z + o) = x →
      (∀ a : Fin Wc.card, τ (R0 + 6 * Z + a.val) = ((emb Wc a : Fin n) : ℕ)) →
      Ex.ok W τ (.rd (.add (eR 6) (.rd (.add (eR 7) (.c o))))) ∧
      Ex.eval τ (.rd (.add (eR 6) (.rd (.add (eR 7) (.c o))))) = ((emb Wc ⟨x, hx⟩ : Fin n) : ℕ) := by
    intro τ hτ o x hx ho hτo hτp
    obtain ⟨hok1, hev1⟩ := rd_eR_ok hτ 7 (by norm_num) (.c o) o
      (c_ok' _ (by rw [Int.natAbs_natCast]; omega)) (by simp [Ex.eval]) ho
    obtain ⟨hok2, hev2⟩ := rd_eR_ok hτ 6 (by norm_num) (.rd (.add (eR 7) (.c o))) x hok1
      (by rw [hev1, hτo]) (by omega)
    exact ⟨hok2, by rw [hev2]; exact hτp ⟨x, hx⟩⟩
  have hfr : ∀ (τ : ℕ → ℤ) (i : ℕ) (z : ℤ), i < 130 → ∀ a, R0 ≤ a → Function.update τ i z a = τ a :=
    fun τ i z hi a ha => Function.update_of_ne (by omega) _ _
  set σ1 := Function.update σ 26 3 with hσ1
  have hc1 : Ctx W n R0 Z σ1 := hc.fr (X := fun a => a = 26) (fun a ha => Function.update_of_ne ha _ _)
    (by omega) (by omega) (by omega)
  obtain ⟨ok1, ev1⟩ := rdpair σ1 hc1 2 u hu (by omega) (by rw [hσ1, hfr _ _ _ (by norm_num) _ (by omega), h2])
    (fun a => by rw [hσ1, hfr _ _ _ (by norm_num) _ (by omega), hpos a])
  set σ2 := Function.update σ1 27 ((emb Wc ⟨u, hu⟩ : Fin n) : ℕ) with hσ2
  have hc2 : Ctx W n R0 Z σ2 := hc1.fr (X := fun a => a = 27)
    (fun a ha => Function.update_of_ne ha _ _) (by omega) (by omega) (by omega)
  obtain ⟨ok2, ev2⟩ := rdpair σ2 hc2 3 v hv (by omega)
    (by rw [hσ2, hσ1, hfr _ _ _ (by norm_num) _ (by omega), hfr _ _ _ (by norm_num) _ (by omega), h3])
    (fun a => by rw [hσ2, hσ1, hfr _ _ _ (by norm_num) _ (by omega),
      hfr _ _ _ (by norm_num) _ (by omega), hpos a])
  set σ3 := Function.update σ2 28 ((emb Wc ⟨v, hv⟩ : Fin n) : ℕ) with hσ3
  have s1 := asg_ht (W := W) σ 26 (by norm_num) (.c 3) 3 (by simp [Ex.depth])
    (c_ok' 3 (by norm_num; omega)) (by simp [Ex.eval])
  have s2 := asg_ht (W := W) σ1 27 (by norm_num) _ _ (by simp [Ex.depth, eR]) ok1 ev1
  have s3 := asg_ht (W := W) σ2 28 (by norm_num) _ _ (by simp [Ex.depth, eR]) ok2 ev2
  have s4 := asg_ht (W := W) σ3 42 (by norm_num) (.c 2) 2 (by simp [Ex.depth])
    (c_ok' 2 (by norm_num; omega)) (by simp [Ex.eval])
  refine (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 s4))).mono (fun _ h => h) ?_
    (by simp [Ex.size, eR, TT3])
  rintro σ4 rfl
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, by simp⟩
  · simp only [not_or] at ha
    rw [hσ3, hσ2, hσ1, Function.update_of_ne ha.2.2.2, Function.update_of_ne ha.2.2.1,
      Function.update_of_ne ha.2.1, Function.update_of_ne ha.1]
  · rw [Function.update_of_ne (by norm_num), hσ3, Function.update_of_ne (by norm_num), hσ2,
      Function.update_of_ne (by norm_num), hσ1, Function.update_self]
  · rw [Function.update_of_ne (by norm_num), hσ3, Function.update_of_ne (by norm_num), hσ2,
      Function.update_self]
  · rw [Function.update_of_ne (by norm_num), hσ3, Function.update_self]
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
variable {n : ℕ}
structure G0 (P : Prm) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (j : ℕ)
    (Wc Vs U : Finset (Fin n)) (R2 : ℕ) (ord : Fin n → ℕ) : Prop where
  wV : Wc ⊆ V
  vsV : Vs ⊆ V
  uV : U ⊆ V
  dWVs : Disjoint Wc Vs
  dUW : Disjoint U Wc
  cnt : V.card = Wc.card + Vs.card + R2
  it : Wc.card + j ≤ V.card
  ui : ∀ x ∈ U, ∀ y ∈ U ∪ Wc, ¬ A x y
  r2 : (R2 : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * U.card
  r2u : 0 < R2 → U.Nonempty
  dinv : DInv A V Wc Vs ord ((V.card : ℝ) ^ P.β)
  ordj : ∀ v ∈ Vs, ord v < j
theorem G0.init (P : Prm) (hP : Ok P) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :
    G0 P A V 0 V ∅ ∅ 0 (fun _ => 0) where
  wV := subset_rfl
  vsV := Finset.empty_subset _
  uV := Finset.empty_subset _
  dWVs := Finset.disjoint_empty_right _
  dUW := Finset.disjoint_empty_left _
  cnt := by simp
  it := by simp
  ui := by simp
  r2 := by
    have := sp_nonneg P.α P.k n
    have := hP.hC
    simp
  r2u := by simp
  dinv := DInv.empty _ _ _ _ _
  ordj := by simp
theorem G0.stop {P : Prm} {A : Fin n → Fin n → Prop} {V : Finset (Fin n)} {j : ℕ}
    {Wc Vs U : Finset (Fin n)} {R2 : ℕ} {ord : Fin n → ℕ} (h : G0 P A V j Wc Vs U R2 ord) :
    Vs ⊆ V ∧ U ⊆ V ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ A x y) ∧
      (R2 : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * U.card ∧ (0 < R2 → U.Nonempty) ∧
      V.card ≤ Vs.card + R2 + Wc.card ∧ Degen A Vs ((V.card : ℝ) ^ P.β) := by
  refine ⟨h.vsV, h.uV, fun x hx y hy => h.ui x hx y (Finset.mem_union_left _ hy), h.r2, h.r2u,
    by have := h.cnt; omega, h.dinv.degen h.vsV⟩
theorem G0.peel {P : Prm} (hP : Ok P) {A : Fin n → Fin n → Prop} {V : Finset (Fin n)} {j : ℕ}
    {Wc Vs U : Finset (Fin n)} {R2 : ℕ} {ord : Fin n → ℕ} (h : G0 P A V j Wc Vs U R2 ord)
    (w : Fin n) (hw : w ∈ Wc) (hdeg : degW A Wc w ^ P.q < Wc.card ^ P.p) :
    G0 P A V (j + 1) (Wc.erase w) (insert w Vs) U R2 (Function.update ord w j) := by
  have hwVs : w ∉ Vs := Finset.disjoint_left.1 h.dWVs hw
  have hcard := Finset.card_erase_add_one hw
  have hdegR : ((degW A Wc w : ℕ) : ℝ) < (V.card : ℝ) ^ P.β := by
    have h1 := rpow_lt_of_pow_lt hP.hq hdeg
    rw [hP.hβ]
    refine lt_of_lt_of_le h1 (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ ?_)
    · exact_mod_cast Finset.card_le_card h.wV
    · have := hP.hp; positivity
  obtain ⟨hD, hJ⟩ := h.dinv.peel j h.ordj w hw hwVs hdegR
  refine ⟨fun x hx => h.wV (Finset.mem_of_mem_erase hx), ?_, h.uV, ?_, ?_, ?_, ?_, ?_, h.r2, h.r2u,
    ?_, hJ⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h.wV hw
    · exact h.vsV hx
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    · simp at hx
    · exact Finset.disjoint_left.1 h.dWVs (Finset.mem_of_mem_erase hx) hx'
  · exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) h.dUW
  · rw [Finset.card_insert_of_notMem hwVs]; have := h.cnt; omega
  · have := h.it; omega
  · intro x hx y hy
    exact h.ui x hx y (by
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hy))
  · 
    exact hD
theorem G0.tag2 {P : Prm} {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i)
    {V : Finset (Fin n)} {j : ℕ}
    {Wc Vs U : Finset (Fin n)} {R2 : ℕ} {ord : Fin n → ℕ} (h : G0 P A V j Wc Vs U R2 ord)
    (S : Finset (Fin n)) (hSW : S ⊆ Wc) (hSne : S.Nonempty) (hSi : ∀ x ∈ S, ∀ y ∈ S, ¬ A x y)
    (hR : ((remSet A Wc S).card : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * S.card) :
    G0 P A V (j + 1) (Wc.filter fun x => x ∉ remSet A Wc S) Vs (U ∪ S)
      (R2 + (remSet A Wc S).card) ord := by
  set R := remSet A Wc S with hRdef
  have hSR : S ⊆ R := fun x hx => by
    simp only [hRdef, remSet, Finset.mem_filter]; exact ⟨hSW hx, Or.inl hx⟩
  have hRW : R ⊆ Wc := Finset.filter_subset _ _
  have hW'W : (Wc.filter fun x => x ∉ R) ⊆ Wc := Finset.filter_subset _ _
  have hcardW : (Wc.filter fun x => x ∉ R).card + R.card = Wc.card := by
    have := Finset.card_filter_add_card_filter_not (s := Wc) (fun x => x ∈ R)
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRW] at this
    omega
  have hRpos : 0 < R.card := Finset.card_pos.2 (hSne.mono hSR)
  have hdUS : Disjoint U S := Finset.disjoint_of_subset_right hSW h.dUW
  refine ⟨fun x hx => h.wV (hW'W hx), h.vsV, Finset.union_subset h.uV (fun x hx => h.wV (hSW hx)),
    Finset.disjoint_of_subset_left hW'W h.dWVs, ?_, ?_, ?_, ?_, ?_, ?_, h.dinv.shrink hW'W,
    fun v hv => Nat.lt_succ_of_lt (h.ordj v hv)⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.disjoint_left.1 h.dUW hx (hW'W hx')
    · exact (Finset.mem_filter.1 hx').2 (hSR hx)
  · have := h.cnt; omega
  · have := h.it; omega
  · intro x hx y hy
    rcases Finset.mem_union.1 hx with hxU | hxS
    · rcases Finset.mem_union.1 hy with hyU | hyW
      · rcases Finset.mem_union.1 hyU with hyU | hyS
        · exact h.ui x hxU y (Finset.mem_union_left _ hyU)
        · exact h.ui x hxU y (Finset.mem_union_right _ (hSW hyS))
      · exact h.ui x hxU y (Finset.mem_union_right _ (hW'W hyW))
    · rcases Finset.mem_union.1 hy with hyU | hyW
      · rcases Finset.mem_union.1 hyU with hyU | hyS
        · intro hA
          exact h.ui y hyU x (Finset.mem_union_right _ (hSW hxS)) (hs _ _ hA)
        · exact hSi x hxS y hyS
      · intro hA
        have hyR : y ∈ R := by
          simp only [hRdef, remSet, Finset.mem_filter]
          exact ⟨hW'W hyW, Or.inr ⟨x, hxS, hs _ _ hA⟩⟩
        exact (Finset.mem_filter.1 hyW).2 hyR
  · rw [Finset.card_union_of_disjoint hdUS]
    push_cast
    have := h.r2
    nlinarith
  · intro _; exact ⟨hSne.choose, Finset.mem_union_right _ hSne.choose_spec⟩
theorem ansOf_get {b : ℕ} {σ : ℕ → ℤ} {l : List ℤ} (h : ansOf b σ = l) (i : ℕ) (hi : i < l.length) :
    σ (b + 1 + i) = l.getD i 0 := by
  subst h
  unfold ansOf at hi ⊢
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]
theorem capL_eq {c : ℕ} {l : List ℤ} (h : l.length ≤ c) : capL c l = l := by
  unfold capL; rw [if_pos h]
theorem tag1_math (P : Prm) (hP : Ok P) {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i)
    (hi : ∀ i, ¬ A i i) {V Wc : Finset (Fin n)} (hWV : Wc ⊆ V) (h2 : V.card ≤ 2 * Wc.card)
    (hW1 : 1 ≤ Wc.card) (l : List ℤ)
    (hl : IsProgressP1 P.C (softPower P.α P.k (copiesGraph A Wc 1).n) (copiesGraph A Wc 1) l) :
    (markSet Wc l).Nonempty ∧ markSet Wc l ⊆ V ∧ (∀ x ∈ markSet Wc l, ∀ y ∈ markSet Wc l, ¬ A x y) ∧
      (V.card : ℝ) ≤ Kc P * softPower P.α P.k n * (markSet Wc l).card ∧
      (∀ a, a < Wc.card → l.getD a 0 = 0 ∨ l.getD a 0 = 1) ∧ l.length = Wc.card := by
  obtain ⟨S', hD, hI, hbig⟩ := hl
  have hcard := markSet_card hD
  have hn' := copies_n A Wc
  have hsp : softPower P.α P.k (copiesGraph A Wc 1).n = softPower P.α P.k Wc.card := by rw [hn']
  have hnr : ((copiesGraph A Wc 1).n : ℝ) = Wc.card := by exact_mod_cast hn'
  rw [hsp, hnr] at hbig
  have hC := hP.hC
  have hf0 := sp_nonneg P.α P.k Wc.card
  have hfle := sp_mono hP.hα0 P.k (card_le_n Wc)
  have hfn := sp_nonneg P.α P.k n
  have hSpos : 0 < S'.card := by
    by_contra h0
    push_neg at h0
    have : S'.card = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hbig
    have : (1 : ℝ) ≤ Wc.card := by exact_mod_cast hW1
    linarith
  obtain ⟨h1, h2', h3⟩ := decode_mark hD
  refine ⟨Finset.card_pos.1 (by omega), fun x hx => hWV (markSet_sub Wc l hx),
    markSet_indep hs hi hD hI, ?_, h2', h3⟩
  rw [hcard]
  have hKc : 2 * P.C ≤ Kc P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hV : (V.card : ℝ) ≤ 2 * Wc.card := by exact_mod_cast h2
  have hS0 : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
  calc (V.card : ℝ) ≤ 2 * Wc.card := hV
    _ ≤ 2 * (P.C * softPower P.α P.k Wc.card * S'.card) := by linarith
    _ ≤ 2 * (P.C * softPower P.α P.k n * S'.card) := by
        have : P.C * softPower P.α P.k Wc.card ≤ P.C * softPower P.α P.k n :=
          mul_le_mul_of_nonneg_left hfle hC.le
        nlinarith
    _ ≤ Kc P * softPower P.α P.k n * S'.card := by nlinarith [mul_nonneg hfn hS0]
theorem tag2_math (P : Prm) (hP : Ok P) {A : Fin n → Fin n → Prop} (hs : ∀ i j, A i j → A j i)
    (hi : ∀ i, ¬ A i i) {Wc : Finset (Fin n)} (l : List ℤ)
    (S' : Finset (Fin (copiesGraph A Wc 1).n)) (hD : DecodesSet (copiesGraph A Wc 1) l S')
    (hI : Independent (copiesGraph A Wc 1) S') (hne : S'.Nonempty)
    (hN : ((neighbors (copiesGraph A Wc 1) S').card : ℝ) ≤
      P.C * softPower P.α P.k (copiesGraph A Wc 1).n * S'.card) :
    markSet Wc l ⊆ Wc ∧ (markSet Wc l).Nonempty ∧
      (∀ x ∈ markSet Wc l, ∀ y ∈ markSet Wc l, ¬ A x y) ∧
      ((remSet A Wc (markSet Wc l)).card : ℝ) ≤
        (1 + P.C * softPower P.α P.k n) * (markSet Wc l).card ∧
      (∀ a, a < Wc.card → l.getD a 0 = 0 ∨ l.getD a 0 = 1) ∧ l.length = Wc.card := by
  have hcard := markSet_card hD
  have hrem := remSet_card_le hs hi hD
  obtain ⟨_, h2', h3⟩ := decode_mark hD
  have hsp : softPower P.α P.k (copiesGraph A Wc 1).n = softPower P.α P.k Wc.card := by
    rw [copies_n]
  rw [hsp] at hN
  have hC := hP.hC
  have hfle := sp_mono hP.hα0 P.k (card_le_n Wc)
  refine ⟨markSet_sub Wc l, Finset.card_pos.1 (by rw [hcard]; exact Finset.card_pos.2 hne),
    markSet_indep hs hi hD hI, ?_, h2', h3⟩
  rw [hcard] at hrem ⊢
  have hrem' : ((remSet A Wc (markSet Wc l)).card : ℝ) ≤
      S'.card + (neighbors (copiesGraph A Wc 1) S').card := by exact_mod_cast hrem
  have hS0 : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
  have : P.C * softPower P.α P.k Wc.card * S'.card ≤ P.C * softPower P.α P.k n * S'.card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfle hC.le) hS0
  nlinarith
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
theorem grg_eq (P : Prm) (n k : ℕ) : rg P n k = rg P n 0 + k * SZ P n := by unfold rg; ring
theorem grg0_ge (P : Prm) (n : ℕ) : 81 + 17 * (n * n) ≤ rg P n 0 := by unfold rg inBase; omega
theorem gSZ (P : Prm) (n : ℕ) : n * n + n + 4 ≤ SZ P n := by
  unfold SZ; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem grg_le (P : Prm) (n : ℕ) {k l : ℕ} (h : k ≤ l) : rg P n k ≤ rg P n l := by
  rw [grg_eq P n k, grg_eq P n l]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem grg_lt (P : Prm) (n : ℕ) {k l t : ℕ} (hkl : k < l) (ht : t < SZ P n) :
    rg P n k + t < rg P n l := by
  rw [grg_eq P n k, grg_eq P n l]
  have : (k + 1) * SZ P n ≤ l * SZ P n := Nat.mul_le_mul_right _ hkl
  have e : (k + 1) * SZ P n = k * SZ P n + SZ P n := by ring
  omega
theorem grg0_149 (P : Prm) {n : ℕ} (hn : 2 ≤ n) : 149 ≤ rg P n 0 := by
  have := grg0_ge P n; have : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn; omega
theorem grg16 (P : Prm) (n : ℕ) : 130 ≤ rg P n 16 := by
  rw [grg_eq]; have := gSZ P n; have := grg0_ge P n; omega
def gX (P : Prm) (n NB a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 130) ∨ a = 20 ∨ a = 24 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨
    (rg P n 5 ≤ a ∧ a < rg P n 20) ∨ NB ≤ a
def gWr (P : Prm) (n a : ℕ) : Prop :=
  (41 ≤ a ∧ a < 130) ∨ a = 20 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ (rg P n 5 ≤ a ∧ a < rg P n 16)
def gSc (P : Prm) (n a : ℕ) : Prop :=
  (43 ≤ a ∧ a < 130) ∨ a = 20 ∨ (rg P n 6 ≤ a ∧ a < rg P n 10) ∨ (rg P n 13 ≤ a ∧ a < rg P n 16)
theorem gX_FX {P : Prm} {n NB a : ℕ} (h : gX P n NB a) : FX P n NB a := by
  unfold gX at h; unfold FX; omega
theorem gWr_gX {P : Prm} {n NB a : ℕ} (h : gWr P n a) : gX P n NB a := by
  have := grg_le P n (show 16 ≤ 20 by norm_num)
  unfold gWr at h; unfold gX; omega
theorem gSc_gWr {P : Prm} {n a : ℕ} (h : gSc P n a) : gWr P n a := by
  have := grg_le P n (show 5 ≤ 6 by norm_num)
  have := grg_le P n (show 6 ≤ 10 by norm_num)
  have := grg_le P n (show 10 ≤ 13 by norm_num)
  have := grg_le P n (show 13 ≤ 16 by norm_num)
  unfold gSc at h; unfold gWr; omega
theorem gWr_ne {P : Prm} {n a : ℕ} (h : gWr P n a) : a ≠ 40 ∧ a ≠ 24 ∧ a < rg P n 16 := by
  have := grg0_ge P n
  have := grg_le P n (show 0 ≤ 5 by norm_num)
  have := grg16 P n
  unfold gWr at h; omega
theorem wr_num {P : Prm} {n a : ℕ} (h : (41 ≤ a ∧ a < 130) ∨ a = 20 ∨ a = 26 ∨ a = 27 ∨ a = 28) :
    gWr P n a := by
  unfold gWr; omega
theorem reg_wr (P : Prm) (n : ℕ) {k a : ℕ} (hk1 : 5 ≤ k) (hk2 : k ≤ 15)
    (h1 : rg P n 0 + k * SZ P n ≤ a) (h2 : a < rg P n 0 + k * SZ P n + n) : gWr P n a := by
  have e5 := grg_eq P n 5
  have e16 := grg_eq P n 16
  have : 5 * SZ P n ≤ k * SZ P n := Nat.mul_le_mul_right _ hk1
  have : (k + 1) * SZ P n ≤ 16 * SZ P n := Nat.mul_le_mul_right _ (by omega)
  have h3 : (k + 1) * SZ P n = k * SZ P n + SZ P n := by ring
  have := gSZ P n
  unfold gWr; omega
theorem sc_reg {P : Prm} {n a : ℕ}
    (ha : a = 24 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 40 ∨ a = 41 ∨ a = 42) : ¬ gSc P n a := by
  have := grg0_ge P n
  have := grg_le P n (show 0 ≤ 6 by norm_num)
  have := grg_le P n (show 6 ≤ 13 by norm_num)
  unfold gSc; omega
theorem sc_region {P : Prm} {n k t : ℕ} (hn : 2 ≤ n) (hk : k = 5 ∨ (10 ≤ k ∧ k ≤ 12))
    (ht : t < n) : ¬ gSc P n (rg P n k + t) := by
  have hSZ := gSZ P n
  have htS : t < SZ P n := by omega
  have h0 := grg0_149 P hn
  rcases hk with rfl | ⟨hk1, hk2⟩
  · have := grg_lt P n (show 5 < 6 by norm_num) htS
    have := grg_le P n (show 0 ≤ 5 by norm_num)
    have := grg_le P n (show 6 ≤ 13 by norm_num)
    unfold gSc; omega
  · have := grg_lt P n (show k < 13 by omega) htS
    have := grg_le P n hk1
    have := grg_le P n (show 0 ≤ 10 by norm_num)
    unfold gSc; omega
theorem isSet_sc {P : Prm} {n : ℕ} (hn : 2 ≤ n) {σ σ' : ℕ → ℤ} {Y : ℕ → Prop} (hf : Fr Y σ σ')
    (hY : ∀ a, Y a → gSc P n a) {k : ℕ} (hk : k = 5 ∨ (10 ≤ k ∧ k ≤ 12)) {S : Finset (Fin n)}
    (h : IsSet σ (rg P n k) n S) : IsSet σ' (rg P n k) n S :=
  isSet_fr h (fun t ht => hf _ (fun hy => sc_region hn hk ht (hY _ hy)))
theorem reg_sc {P : Prm} {n : ℕ} {σ σ' : ℕ → ℤ} {Y : ℕ → Prop} (hf : Fr Y σ σ')
    (hY : ∀ a, Y a → gSc P n a) {a : ℕ}
    (ha : a = 24 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 40 ∨ a = 41 ∨ a = 42) : σ' a = σ a :=
  hf a (fun hy => sc_reg ha (hY a hy))
theorem isSet_low {P : Prm} {n : ℕ} (hn : 2 ≤ n) {σ σ' : ℕ → ℤ} {Y : ℕ → Prop} (hf : Fr Y σ σ')
    (hY : ∀ a, Y a → a < 130) {k : ℕ} {S : Finset (Fin n)} (h : IsSet σ (rg P n k) n S) :
    IsSet σ' (rg P n k) n S :=
  isSet_fr h (fun t _ => hf _ (fun hy => by
    have := hY _ hy; have := grg0_149 P hn; have := grg_le P n (Nat.zero_le k); omega))
structure gC (P : Prm) (n STEP NB : ℕ) (V : Finset (Fin n)) (σ0 : ℕ → ℤ) (j : ℕ)
    (σ : ℕ → ℤ) : Prop where
  fr : ∀ a, 16 ≤ a → ¬ gX P n NB a → σ a = σ0 a
  m : σ 40 = V.card
  nb : ∃ NB' : ℕ, σ 24 = NB' ∧ NB ≤ NB' ∧ NB' ≤ NB + j * STEP ∧ ∀ a, NB' ≤ a → σ a = 0
theorem gC.step {P : Prm} {n STEP NB : ℕ} {V : Finset (Fin n)} {σ0 : ℕ → ℤ} {j j' : ℕ}
    {σ σ' : ℕ → ℤ} {Y : ℕ → Prop} (h : gC P n STEP NB V σ0 j σ) (hNB : rg P n 16 ≤ NB)
    (hj : j ≤ j') (hf : Fr Y σ σ') (hY : ∀ a, Y a → gWr P n a) : gC P n STEP NB V σ0 j' σ' := by
  obtain ⟨NB', h24, h1, h2, hfr⟩ := h.nb
  have hjS := Nat.mul_le_mul_right STEP hj
  refine ⟨fun a ha hx => ?_, ?_, ⟨NB', ?_, h1, by omega, fun a ha => ?_⟩⟩
  · by_cases hy : Y a
    · exact absurd (gWr_gX (hY a hy)) hx
    · rw [hf a hy]; exact h.fr a ha hx
  · rw [hf 40 (fun hy => (gWr_ne (hY _ hy)).1 rfl)]; exact h.m
  · rw [hf 24 (fun hy => (gWr_ne (hY _ hy)).2.1 rfl)]; exact h24
  · rw [hf a (fun hy => by have := (gWr_ne (hY _ hy)).2.2; omega)]; exact hfr a ha
theorem gC.mono_j {P : Prm} {n STEP NB : ℕ} {V : Finset (Fin n)} {σ0 : ℕ → ℤ} {j j' : ℕ}
    {σ : ℕ → ℤ} (h : gC P n STEP NB V σ0 j σ) (hj : j ≤ j') : gC P n STEP NB V σ0 j' σ := by
  obtain ⟨NB', h24, h1, h2, hfr⟩ := h.nb
  have hjS := Nat.mul_le_mul_right STEP hj
  exact ⟨h.fr, h.m, NB', h24, h1, by omega, hfr⟩
def gZ (P : Prm) (n : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (j : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  σ 42 = 0 ∧ ∃ (Wc Vs U : Finset (Fin n)) (R2 : ℕ) (ord : Fin n → ℕ),
    IsSet σ (rg P n 10) n Wc ∧ IsSet σ (rg P n 11) n Vs ∧ IsSet σ (rg P n 12) n U ∧
    σ 41 = R2 ∧ G0 P A V j Wc Vs U R2 ord
def gS2 (P : Prm) (n : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (σ : ℕ → ℤ) : Prop :=
  σ 42 = 2 ∧ FRes P n A V σ ∧ Big P n V σ
def gS1 (P : Prm) (n : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (σ : ℕ → ℤ) : Prop :=
  σ 42 = 1 ∧ ∃ (Wf Vs U : Finset (Fin n)) (R2 : ℕ), IsSet σ (rg P n 10) n Wf ∧
      IsSet σ (rg P n 11) n Vs ∧ IsSet σ (rg P n 12) n U ∧ σ 41 = R2 ∧ Vs ⊆ V ∧ U ⊆ V ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬ A x y) ∧
      (R2 : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * U.card ∧ (0 < R2 → U.Nonempty) ∧
      V.card ≤ Vs.card + R2 + Wf.card ∧ 2 * Wf.card < V.card ∧
      Degen A Vs ((V.card : ℝ) ^ P.β)
def gI (P : Prm) (n STEP NB : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (σ0 : ℕ → ℤ)
    (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  gC P n STEP NB V σ0 j σ ∧ (gZ P n A V j σ ∨ gS2 P n A V σ ∨ gS1 P n A V σ)
def gQ (P : Prm) (n STEP NB : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (σ0 : ℕ → ℤ)
    (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  gI P n STEP NB A V σ0 (j + 1) σ ∧ σ 43 = j
theorem gI.sc {P : Prm} {n STEP NB : ℕ} {A : Fin n → Fin n → Prop} {V : Finset (Fin n)}
    {σ0 : ℕ → ℤ} {j : ℕ} {σ σ' : ℕ → ℤ} {Y : ℕ → Prop} (hn : 2 ≤ n) (hNB : rg P n 16 ≤ NB)
    (h : gI P n STEP NB A V σ0 j σ) (hf : Fr Y σ σ') (hY : ∀ a, Y a → gSc P n a) :
    gI P n STEP NB A V σ0 j σ' := by
  obtain ⟨hC, hst⟩ := h
  refine ⟨hC.step hNB le_rfl hf (fun a ha => gSc_gWr (hY a ha)), ?_⟩
  have k26 := reg_sc hf hY (a := 26) (by omega)
  have k27 := reg_sc hf hY (a := 27) (by omega)
  have k28 := reg_sc hf hY (a := 28) (by omega)
  have k41 := reg_sc hf hY (a := 41) (by omega)
  have k42 := reg_sc hf hY (a := 42) (by omega)
  rcases hst with ⟨h42, Wc, Vs, U, R2, ord, hW, hVs, hU, h41, hG⟩ | ⟨h42, hF, hB⟩ |
      ⟨h42, Wf, Vs, U, R2, hW, hVs, hU, h41, rest⟩
  · exact Or.inl ⟨by rw [k42, h42], Wc, Vs, U, R2, ord, isSet_sc hn hf hY (by omega) hW,
      isSet_sc hn hf hY (by omega) hVs, isSet_sc hn hf hY (by omega) hU, by rw [k41, h41], hG⟩
  · refine Or.inr (Or.inl ⟨by rw [k42, h42], ?_, ?_⟩)
    · rcases hF with ⟨h26, S, hS, hne, hsub, hind⟩ | ⟨h26, u, v, h27, h28, rest⟩
      · exact Or.inl ⟨by rw [k26, h26], S, isSet_sc hn hf hY (Or.inl rfl) hS, hne, hsub, hind⟩
      · exact Or.inr ⟨by rw [k26, h26], u, v, by rw [k27, h27], by rw [k28, h28], rest⟩
    · rcases hB with h26 | ⟨S, hS, hb⟩
      · exact Or.inl (by rw [k26, h26])
      · exact Or.inr ⟨S, isSet_sc hn hf hY (Or.inl rfl) hS, hb⟩
  · exact Or.inr (Or.inr ⟨by rw [k42, h42], Wf, Vs, U, R2, isSet_sc hn hf hY (by omega) hW,
      isSet_sc hn hf hY (by omega) hVs, isSet_sc hn hf hY (by omega) hU, by rw [k41, h41], rest⟩)
theorem wok_facts {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) :
    4 * (rg P n 0 + 22 * SZ P n) < 2 ^ W ∧ n + 3 < 2 ^ W ∧
      (∀ e ≤ P.p + P.q, (n + 1) ^ e < 2 ^ W) ∧ P.p + P.q + 2 < 2 ^ W := by
  unfold WOK at h
  have hX4 : 4 ≤ 4 * (tP P + 1) * (n + 1) := by
    have : 1 ≤ (tP P + 1) * (n + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 = 4 * 1 := by ring
      _ ≤ 4 * ((tP P + 1) * (n + 1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hn1 : n + 1 ≤ 4 * (tP P + 1) * (n + 1) := by
    calc n + 1 = 1 * (n + 1) := by ring
      _ ≤ (4 * (tP P + 1)) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hXk1 : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by omega)
  have hbig : (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) ≤
      2 ^ 64 * (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
    have : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
    calc (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)
        = 1 * ((NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)) := by ring
      _ ≤ 2 ^ 64 * ((NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)) :=
          Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have hN1 : NBmax P n STEP + 1 ≤
      (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hrg21 : rg P n 21 ≤ NBmax P n STEP := by unfold NBmax; omega
  have hrg0 := grg0_ge P n
  have h021 := grg_le P n (show 0 ≤ 21 by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSZ : SZ P n ≤ (4 * (tP P + 1) * (n + 1)) ^ 2 := by
      unfold SZ
      have h1 : n * n + n + 4 ≤ 16 * ((n + 1) * (n + 1)) := by nlinarith
      have ht : tP P + 1 ≤ (tP P + 1) * (tP P + 1) := Nat.le_mul_of_pos_left _ (by omega)
      calc (tP P + 1) * (n * n + n + 4) ≤ ((tP P + 1) * (tP P + 1)) * (16 * ((n + 1) * (n + 1))) :=
            Nat.mul_le_mul ht h1
        _ = (4 * (tP P + 1) * (n + 1)) ^ 2 := by ring
    have hX2 : (4 * (tP P + 1) * (n + 1)) ^ 2 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h22 : rg P n 0 + 22 * SZ P n = rg P n 21 + SZ P n := by rw [grg_eq P n 21]; ring
    have hSZ1 : 1 ≤ SZ P n := by have := gSZ P n; omega
    rw [h22]
    have hA : rg P n 21 + SZ P n ≤ (NBmax P n STEP + 1) * SZ P n := by
      have : NBmax P n STEP ≤ NBmax P n STEP * SZ P n := Nat.le_mul_of_pos_right _ hSZ1
      have e : (NBmax P n STEP + 1) * SZ P n = NBmax P n STEP * SZ P n + SZ P n := by ring
      omega
    have hB : (NBmax P n STEP + 1) * SZ P n ≤
        (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.mul_le_mul_left _ (le_trans hSZ hX2)
    have hC : 4 * ((NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)) ≤
        2 ^ 64 * (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
      have : 4 ≤ 2 ^ 64 := by norm_num
      calc 4 * ((NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4))
          ≤ 2 ^ 64 * ((NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)) :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring
    omega
  · have : n ≤ n * n := Nat.le_mul_self n
    omega
  · intro e he
    have h1 : (n + 1) ^ e ≤ (4 * (tP P + 1) * (n + 1)) ^ e := Nat.pow_le_pow_left hn1 e
    have h2 : (4 * (tP P + 1) * (n + 1)) ^ e ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) ≤
        (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h1 : P.p + P.q + 4 < 2 ^ (P.p + P.q + 4) := Nat.lt_two_pow_self
    have h2 : 2 ^ (P.p + P.q + 4) ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) ≤
        (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
theorem gC.lay {P : Prm} {n STEP NB : ℕ} {V : Finset (Fin n)} {σ0 σ : ℕ → ℤ} {j : ℕ}
    (hC : gC P n STEP NB V σ0 j σ) (hL : Lay P n STEP σ0) (hNB : rg P n 21 ≤ NB) :
    Lay P n STEP σ := by
  have h5 := grg_le P n (show 0 ≤ 5 by norm_num)
  have h0 := grg0_ge P n
  have h21 := grg_le P n (show 0 ≤ 21 by norm_num)
  have k : ∀ a, 16 ≤ a → a < 20 ∨ a = 21 ∨ a = 25 ∨ a = 29 ∨ a = 30 → σ a = σ0 a :=
    fun a h1 h2 => hC.fr a h1 (by unfold gX; omega)
  unfold Lay at hL ⊢
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := hL
  exact ⟨by rw [k 16 (by norm_num) (by norm_num)]; exact l16,
    by rw [k 17 (by norm_num) (by norm_num)]; exact l17,
    by rw [k 18 (by norm_num) (by norm_num)]; exact l18,
    by rw [k 21 (by norm_num) (by norm_num)]; exact l21,
    by rw [k 25 (by norm_num) (by norm_num)]; exact l25,
    by rw [k 29 (by norm_num) (by norm_num)]; exact l29,
    by rw [k 30 (by norm_num) (by norm_num)]; exact l30⟩
theorem gC.ctx {P : Prm} {W n STEP NB : ℕ} {V : Finset (Fin n)} {σ0 σ : ℕ → ℤ} {j : ℕ}
    (hC : gC P n STEP NB V σ0 j σ) (hL : Lay P n STEP σ0) (hNB : rg P n 21 ≤ NB) (hn : 2 ≤ n)
    (hw : WOK P n STEP W) : Ctx W n (rg P n 0) (SZ P n) σ := by
  have hL' := hC.lay hL hNB
  unfold Lay at hL'
  obtain ⟨_, _, _, l21, _, l29, l30⟩ := hL'
  exact ⟨l21, l30, l29, gSZ P n, by have := grg0_149 P hn; omega, (wok_facts hw).1⟩
theorem gC.mat {P : Prm} {n STEP NB : ℕ} {V : Finset (Fin n)} {σ0 σ : ℕ → ℤ} {j : ℕ}
    {A : Fin n → Fin n → Prop} (hC : gC P n STEP NB V σ0 j σ) (hM : IsMat σ0 (rg P n 0) n A)
    (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB) : IsMat σ (rg P n 0) n A := by
  intro i j
  have hlt := idx_lt i.isLt j.isLt
  have h149 := grg0_149 P hn
  have hS := gSZ P n
  have h5 : rg P n 0 + SZ P n ≤ rg P n 5 := by rw [grg_eq P n 5]; omega
  have := grg_le P n (show 5 ≤ 21 by norm_num)
  rw [hC.fr _ (by omega) (by unfold gX; omega)]; exact hM i j
theorem cx_low {P : Prm} {n NB' a : ℕ} (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB') (h1 : a < 100)
    (h2 : a ≠ 20) (h3 : a ≠ 24) : ¬ CX P n NB' a := by
  have := grg0_149 P hn
  have := grg_le P n (show 0 ≤ 6 by norm_num)
  have := grg_le P n (show 0 ≤ 21 by norm_num)
  unfold CX; omega
theorem cx_reg {P : Prm} {n NB' a : ℕ} (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB')
    (h1 : rg P n 10 ≤ a) (h2 : a < rg P n 21) : ¬ CX P n NB' a := by
  have := grg0_149 P hn
  have := grg_le P n (show 0 ≤ 10 by norm_num)
  unfold CX; omega
theorem isSet_cx {P : Prm} {n NB' : ℕ} (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB') {σ σ' : ℕ → ℤ}
    {k : ℕ} (hk1 : 10 ≤ k) (hk2 : k ≤ 20)
    (hfr : ∀ a, 16 ≤ a → ¬ CX P n NB' a → σ' a = σ a) {S : Finset (Fin n)}
    (h : IsSet σ (rg P n k) n S) : IsSet σ' (rg P n k) n S :=
  isSet_fr h (fun t ht => hfr _ (by
      have := grg0_149 P hn; have := grg_le P n (Nat.zero_le k); omega)
    (cx_reg hn hNB (by have := grg_le P n hk1; omega)
      (grg_lt P n (by omega) (by have := gSZ P n; omega))))
theorem gC.call {P : Prm} {n STEP NB NB' B : ℕ} {Pg : Program} {A : Fin n → Fin n → Prop}
    {V X : Finset (Fin n)} {tt : ℕ} {σ0 σ3 σ4 : ℕ → ℤ} {j : ℕ}
    (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB) (hC : gC P n STEP NB V σ0 j σ3) (h1 : NB ≤ NB')
    (h2 : NB' ≤ NB + j * STEP) (hp : CPost P Pg n STEP B A X tt NB' σ3 σ4) :
    gC P n STEP NB V σ0 (j + 1) σ4 := by
  have := grg0_149 P hn
  have := grg_le P n (show 0 ≤ 5 by norm_num)
  have := grg_le P n (show 5 ≤ 6 by norm_num)
  have := grg_le P n (show 10 ≤ 20 by norm_num)
  have := grg_le P n (show 0 ≤ 21 by norm_num)
  have e : (j + 1) * STEP = j * STEP + STEP := by ring
  refine ⟨fun a ha hx => ?_, ?_, ⟨NB' + STEP, hp.nb, by omega, by omega, hp.fresh⟩⟩
  · rw [hp.frame a ha (fun hc => hx (by unfold CX at hc; unfold gX; omega))]; exact hC.fr a ha hx
  · rw [hp.frame 40 (by norm_num) (by unfold CX; omega)]; exact hC.m
theorem pmono {W : ℕ} {s : PS} {P P' Q Q' : (ℕ → ℤ) → Prop} {a : ℝ} {K K' T T' : ℕ}
    (h : PSHT W s P Q (fun _ => a) (fun _ => a) K T) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ, Q σ → Q' σ) (hK : K ≤ K') (hT : T ≤ T') :
    PSHT W s P' Q' (fun _ => a) (fun _ => a) K' T' :=
  h.mono hP hQ (Inv16.const a) (Inv16.const a) (Inv16.const a) (Inv16.const a)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hK hT
theorem pfa {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  intro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩
theorem pst {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (a : ℝ) (h : SHT W s P Q T) :
    PSHT W (.st s) P Q (fun _ => a) (fun _ => a) 0 T :=
  PSHT.st (fun σ0 h0 => h.mono (fun τ e => by rw [e]; exact h0) (fun τ hq => ⟨hq, le_rfl⟩) le_rfl)
    (Inv16.const a) (Inv16.const a)
theorem SHT_false {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ σ, ¬ P σ) :
    SHT W s P Q T :=
  fun σ hσ => absurd hσ (h σ)
def DECODE : St := .seq (.asg 54 (.rd (.add (eR 7) (.c 1))))
  (.ite (.v 54) (.c 1) TAG1 (.ite (.v 54) (.c 2) TAG2 TAG3))
def TDEC (n : ℕ) : ℕ := 9 + (2 + (TT1 n + (2 + (TT2 n + TT3 + 2)) + 2))
theorem decode_ht (P : Prm) (hP : Ok P) {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop}
    {V : Finset (Fin n)} {σ0 : ℕ → ℤ} (hn : 2 ≤ n) (hNB : rg P n 21 ≤ NB)
    (hs : ∀ i j, A i j → A j i) (hi : ∀ i, ¬ A i i)
    (j : ℕ) (σ : ℕ → ℤ) (hc : Ctx W n (rg P n 0) (SZ P n) σ)
    (hC : gC P n STEP NB V σ0 (j + 1) σ)
    (Wc Vs U : Finset (Fin n)) (R2 : ℕ) (ord : Fin n → ℕ) (hG : G0 P A V j Wc Vs U R2 ord)
    (h42 : σ 42 = 0) (h43 : σ 43 = j) (h44 : σ 44 = Wc.card) (h41 : σ 41 = R2)
    (hW : IsSet σ (rg P n 10) n Wc) (hVs : IsSet σ (rg P n 11) n Vs)
    (hU : IsSet σ (rg P n 12) n U) (hM : IsMat σ (rg P n 0) n A)
    (h2 : V.card ≤ 2 * Wc.card) (hM0 : M0 P ≤ V.card)
    (hpos : ∀ a : Fin Wc.card, σ (rg P n 6 + a.val) = ((Wc.orderEmbOfFin rfl a : Fin n) : ℕ))
    (out : List ℤ) (hans : ansOf (rg P n 7) σ = capL (1 * Wc.card + 3) out)
    (hprog : IsProgress P.C (softPower P.α P.k (copiesGraph A Wc 1).n) (copiesGraph A Wc 1) out) :
    SHT W DECODE (· = σ) (gQ P n STEP NB A V σ0 j) (TDEC n) := by
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hWW := hc.hW
  have hcard := card_le_n Wc
  have hW1 : 1 ≤ Wc.card := by unfold M0 at hM0; omega
  have hNB16 : rg P n 16 ≤ NB := le_trans (grg_le P n (by norm_num)) hNB
  have e5 := grg_eq P n 5
  have e6 := grg_eq P n 6
  have e7 := grg_eq P n 7
  have e10 := grg_eq P n 10
  have e11 := grg_eq P n 11
  have e12 := grg_eq P n 12
  rw [e7] at hans
  have hpos' : ∀ a : Fin Wc.card,
      σ (rg P n 0 + 6 * SZ P n + a.val) = ((emb Wc a : Fin n) : ℕ) := fun a => by
    rw [← e6]; exact hpos a
  have hc1ok : ∀ τ : ℕ → ℤ, Ex.ok W τ (Ex.c 1) := fun τ => c_ok' 1 (by rw [Int.natAbs_one]; omega)
  have hc2ok : ∀ τ : ℕ → ℤ, Ex.ok W τ (Ex.c 2) := fun τ =>
    c_ok' 2 (by rw [show (2 : ℤ).natAbs = 2 from rfl]; omega)
  obtain ⟨hrdok, hrdev⟩ := rd_eR_ok hc 7 (by norm_num) (.c 1) 1 (hc1ok σ) (by simp [Ex.eval])
    (by omega)
  have hasg := asg_ht σ 54 (by norm_num) _ _ (by simp [Ex.depth, eR]) hrdok hrdev
  set σ5 := Function.update σ 54 (σ (rg P n 0 + 7 * SZ P n + 1)) with hσ5
  have hf5 : Fr (fun a => a = 54) σ σ5 := fun a ha => Function.update_of_ne ha _ _
  have hc5 : Ctx W n (rg P n 0) (SZ P n) σ5 := hc.fr hf5 (by norm_num) (by norm_num) (by norm_num)
  have k5 : ∀ a, a ≠ 54 → σ5 a = σ a := fun a ha => Function.update_of_ne ha _ _
  have h54 : σ5 54 = σ (rg P n 0 + 7 * SZ P n + 1) := Function.update_self _ _ _
  have h44' : σ5 44 = Wc.card := by rw [k5 44 (by norm_num)]; exact h44
  have hM5 : IsMat σ5 (rg P n 0) n A := fun x y => by
    rw [k5 _ (by omega)]; exact hM x y
  have hW5 : IsSet σ5 (rg P n 0 + 10 * SZ P n) n Wc :=
    isSet_fr (by rw [← e10]; exact hW) (fun t ht => k5 _ (by omega))
  have hU5 : IsSet σ5 (rg P n 0 + 12 * SZ P n) n U :=
    isSet_fr (by rw [← e12]; exact hU) (fun t ht => k5 _ (by omega))
  have hpos5 : ∀ a : Fin Wc.card,
      σ5 (rg P n 0 + 6 * SZ P n + a.val) = ((emb Wc a : Fin n) : ℕ) := fun a => by
    rw [k5 _ (by omega)]; exact hpos' a
  have assemble : ∀ (Q : (ℕ → ℤ) → Prop),
      SHT W TAG1 (fun τ => τ = σ5 ∧ Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 1)) Q (TT1 n) →
      SHT W TAG2 (fun τ => (τ = σ5 ∧ ¬ Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 1)) ∧
        Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 2)) Q (TT2 n) →
      SHT W TAG3 (fun τ => (τ = σ5 ∧ ¬ Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 1)) ∧
        ¬ Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 2)) Q TT3 →
      SHT W DECODE (· = σ) Q (TDEC n) := by
    intro Q h1 h2' h3
    have hin := SHT.ite (W := W) (a := .v 54) (b := .c 2)
      (P := fun τ => τ = σ5 ∧ ¬ Ex.eval τ (.v 54) ≤ Ex.eval τ (.c 1))
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun τ _ => ⟨v_ok 54 (by norm_num), hc2ok τ⟩) h2' h3
    have hout := SHT.ite (W := W) (a := .v 54) (b := .c 1) (P := (· = σ5))
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun τ _ => ⟨v_ok 54 (by norm_num), hc1ok τ⟩) h1 hin
    exact (SHT.seq hasg hout).mono (fun _ h => h) (fun _ h => h)
      (by simp only [TDEC, Ex.size, eR]; omega)
  have hrW : ∀ a, (41 ≤ a ∧ a < 130) ∨ a = 20 ∨ a = 26 ∨ a = 27 ∨ a = 28 → gWr P n a :=
    fun a h => wr_num h
  rcases hprog with ⟨payload, hout, hP1⟩ | ⟨payload, S', hout, hD, hI, hne, hN⟩ |
      ⟨u, v, hout, hne, hid⟩
  · 
    obtain ⟨hne', hsub, hind, hbig, hbin, hlen⟩ := tag1_math P hP hs hi hG.wV h2 hW1 payload hP1
    rw [capL_eq (by rw [hout, List.length_cons, hlen]; omega)] at hans
    have hget := fun i hi => ansOf_get hans i hi
    have ht : σ5 54 = 1 := by
      rw [h54]
      have := hget 0 (by rw [hout]; simp)
      rw [hout, List.getD_cons_zero, add_zero] at this; exact this
    have hA : AnsArea n (rg P n 0) (SZ P n) Wc payload σ5 := by
      refine ⟨fun a ha => ?_, hbin, fun a => hpos5 a⟩
      rw [k5 _ (by omega)]
      have := hget (a + 1) (by rw [hout, List.length_cons, hlen]; omega)
      rw [hout, List.getD_cons_succ] at this
      rw [show rg P n 0 + 7 * SZ P n + (2 + a) = rg P n 0 + 7 * SZ P n + 1 + (a + 1) by ring]
      exact this
    refine assemble _ ?_ (SHT_false ?_) (SHT_false ?_)
    · refine (tag1_ht σ5 hc5 Wc payload h44' hA).mono (fun τ h => h.1) ?_ le_rfl
      rintro σ' ⟨hf, hS5, h26, h42'⟩
      have hfr := hf5.trans hf
      have hS5' : IsSet σ' (rg P n 5) n (markSet Wc payload) := by rw [e5]; exact hS5
      refine ⟨⟨hC.step hNB16 le_rfl hfr ?_, Or.inr (Or.inl ⟨h42',
        Or.inl ⟨h26, _, hS5', hne', hsub, hind⟩, Or.inr ⟨_, hS5', hbig⟩⟩)⟩, ?_⟩
      · intro a ha
        (try dsimp only at ha)
        rcases ha with ha | ha | ha | ha | ⟨ha1, ha2⟩
        · exact hrW a (by omega)
        · exact hrW a (by omega)
        · exact hrW a (by omega)
        · exact hrW a (by omega)
        · exact reg_wr P n (by norm_num) (by norm_num) ha1 ha2
      · rw [hfr 43 (by first | omega | (dsimp only; omega) | simp)]; exact h43
    · rintro τ ⟨⟨rfl, hn1⟩, -⟩; exact hn1 (by simp [Ex.eval, ht])
    · rintro τ ⟨⟨rfl, hn1⟩, -⟩; exact hn1 (by simp [Ex.eval, ht])
  · 
    obtain ⟨hsubW, hne', hind, hrem, hbin, hlen⟩ := tag2_math P hP hs hi payload S' hD hI hne hN
    rw [capL_eq (by rw [hout, List.length_cons, hlen]; omega)] at hans
    have hget := fun i hi => ansOf_get hans i hi
    have ht : σ5 54 = 2 := by
      rw [h54]
      have := hget 0 (by rw [hout]; simp)
      rw [hout, List.getD_cons_zero, add_zero] at this; exact this
    have hA : AnsArea n (rg P n 0) (SZ P n) Wc payload σ5 := by
      refine ⟨fun a ha => ?_, hbin, fun a => hpos5 a⟩
      rw [k5 _ (by omega)]
      have := hget (a + 1) (by rw [hout, List.length_cons, hlen]; omega)
      rw [hout, List.getD_cons_succ] at this
      rw [show rg P n 0 + 7 * SZ P n + (2 + a) = rg P n 0 + 7 * SZ P n + 1 + (a + 1) by ring]
      exact this
    have hR2 : R2 + Wc.card ≤ n := by have := hG.cnt; have := card_le_n V; omega
    refine assemble _ (SHT_false ?_) ?_ (SHT_false ?_)
    · rintro τ ⟨rfl, hle⟩; simp [Ex.eval, ht] at hle
    · refine (tag2_ht σ5 hc5 Wc U A payload R2 h44' hA hW5 hU5 hM5
        (by rw [k5 41 (by norm_num)]; exact h41) hR2).mono (fun τ h => h.1.1) ?_ le_rfl
      rintro σ' ⟨hf, hW', hU', h41'⟩
      have hfr := hf5.trans hf
      have hVs' : IsSet σ' (rg P n 11) n Vs := by
        rw [e11]
        exact isSet_fr (by rw [← e11]; exact hVs) (fun t ht => hfr _ (by first | omega | (dsimp only; omega) | simp))
      refine ⟨⟨hC.step hNB16 le_rfl hfr ?_, Or.inl ⟨?_, _, Vs, _,
        R2 + (remSet A Wc (markSet Wc payload)).card, ord, by rw [e10]; exact hW',
        hVs', by rw [e12]; exact hU', by rw [h41', Nat.cast_add],
        hG.tag2 hs _ hsubW hne' hind hrem⟩⟩, ?_⟩
      · intro a ha
        (try dsimp only at ha)
        rcases ha with ha | ha | ha | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · exact hrW a (by omega)
        · exact hrW a (by omega)
        · exact hrW a (by omega)
        · exact reg_wr P n (by norm_num) (by norm_num) ha1 ha2
        · exact reg_wr P n (by norm_num) (by norm_num) ha1 ha2
        · exact reg_wr P n (by norm_num) (by norm_num) ha1 ha2
      · rw [hfr 42 (by first | omega | (dsimp only; omega) | simp)]; exact h42
      · rw [hfr 43 (by first | omega | (dsimp only; omega) | simp)]; exact h43
    · rintro τ ⟨⟨rfl, -⟩, hn2⟩; exact hn2 (by simp [Ex.eval, ht])
  · 
    have hu := pos_lt A Wc u
    have hv := pos_lt A Wc v
    rw [capL_eq (by rw [hout]; simp only [List.length_cons, List.length_nil]; omega)] at hans
    have hget := fun i hi => ansOf_get hans i hi
    have g0 := hget 0 (by rw [hout]; simp)
    have g1 := hget 1 (by rw [hout]; simp)
    have g2 := hget 2 (by rw [hout]; simp)
    have e0 : ([3, ((u : ℕ) : ℤ), ((v : ℕ) : ℤ)] : List ℤ).getD 0 0 = 3 := rfl
    have e1 : ([3, ((u : ℕ) : ℤ), ((v : ℕ) : ℤ)] : List ℤ).getD 1 0 = ((u : ℕ) : ℤ) := rfl
    have e2 : ([3, ((u : ℕ) : ℤ), ((v : ℕ) : ℤ)] : List ℤ).getD 2 0 = ((v : ℕ) : ℤ) := rfl
    rw [hout, e0, add_zero] at g0
    rw [hout, e1] at g1
    rw [hout, e2] at g2
    have ht : σ5 54 = 3 := by rw [h54]; exact g0
    have hu5 : σ5 (rg P n 0 + 7 * SZ P n + 2) = ((u : ℕ) : ℤ) := by
      rw [k5 _ (by omega), show rg P n 0 + 7 * SZ P n + 2 = rg P n 0 + 7 * SZ P n + 1 + 1 by ring]
      exact g1
    have hv5 : σ5 (rg P n 0 + 7 * SZ P n + 3) = ((v : ℕ) : ℤ) := by
      rw [k5 _ (by omega), show rg P n 0 + 7 * SZ P n + 3 = rg P n 0 + 7 * SZ P n + 1 + 2 by ring]
      exact g2
    obtain ⟨hne'', huV, hvV, hident⟩ := tag3_pair hs hi hG.wV u v hne hid
    refine assemble _ (SHT_false ?_) (SHT_false ?_) ?_
    · rintro τ ⟨rfl, hle⟩; simp [Ex.eval, ht] at hle
    · rintro τ ⟨⟨rfl, -⟩, hle⟩; simp [Ex.eval, ht] at hle
    · refine (tag3_ht σ5 hc5 Wc u.val v.val hu hv hu5 hv5 hpos5).mono (fun τ h => h.1.1) ?_ le_rfl
      rintro σ' ⟨hf, h26, h27, h28, h42'⟩
      have hfr := hf5.trans hf
      refine ⟨⟨hC.step hNB16 le_rfl hfr ?_, Or.inr (Or.inl ⟨h42',
        Or.inr ⟨h26, pE A Wc u, pE A Wc v, h27, h28, hne'', huV, hvV, hident⟩, Or.inl h26⟩)⟩, ?_⟩
      · intro a ha
        (try dsimp only at ha)
        exact hrW a (by omega)
      · rw [hfr 43 (by first | omega | (dsimp only; omega) | simp)]; exact h43
end GM
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace GM
def GCALL (P : Prm) : PS := .seq (.st DSETUP) (.seq (CALLG P P.Pd) (.st DECODE))
def GINNER (P : Prm) : PS := .ite (.v 45) (.sub (.v 21) (.c 1)) (.st PEEL) (GCALL P)
def GSTEP (P : Prm) : PS := .seq (.st COUNTW)
  (.ite (.v 40) (.mul (.c 2) (.v 44)) (.seq (.st (FINDLOW P.p P.q)) (GINNER P))
    (.st (.asg 42 (.c 1))))
def GBODY (P : Prm) : PS := .ite (.v 42) (.c 0) (GSTEP P) (.st .skip)
def TCm (P : Prm) (n : ℕ) : ℕ := (Finset.range (P.pd.eval n + 1)).sup fun B => TC P P.Pd n B
def TGC (P : Prm) (n : ℕ) : ℕ := 8 + (TCm P n + TDEC n)
def TIN (P : Prm) (n : ℕ) : ℕ := 1 + 3 + (18 + TGC P n + 2)
def TGS (P : Prm) (n : ℕ) : ℕ := TCW n + (1 + 3 + ((TFL n P.p P.q + TIN P n) + 2 + 2))
def TB (P : Prm) (n : ℕ) : ℕ := 1 + 1 + (TGS P n + 0 + 2)
theorem gpeval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
theorem TC_le_TCm (P : Prm) {n B : ℕ} (hB : B ≤ P.pd.eval n) : TC P P.Pd n B ≤ TCm P n :=
  Finset.le_sup (f := fun B => TC P P.Pd n B) (Finset.mem_range.2 (by omega))
theorem gcall_ht (P : Prm) (hP : Ok P) {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop}
    {V : Finset (Fin n)} {σ0 : ℕ → ℤ} (h : GPre P W n STEP A V NB σ0) (a : ℝ) (hn : 2 ≤ n)
    (j : ℕ) (hj : j < n + 1) (σ : ℕ → ℤ) (hc : Ctx W n (rg P n 0) (SZ P n) σ)
    (hC : gC P n STEP NB V σ0 j σ)
    (Wc Vs U : Finset (Fin n)) (R2 : ℕ) (ord : Fin n → ℕ) (hG : G0 P A V j Wc Vs U R2 ord)
    (h42 : σ 42 = 0) (h43 : σ 43 = j) (h44 : σ 44 = Wc.card) (h41 : σ 41 = R2)
    (hW : IsSet σ (rg P n 10) n Wc) (hVs : IsSet σ (rg P n 11) n Vs)
    (hU : IsSet σ (rg P n 12) n U) (h2 : V.card ≤ 2 * Wc.card)
    (hdeg : ∀ w ∈ Wc, Wc.card ^ P.p ≤ degW A Wc w ^ P.q) :
    PSHT W (GCALL P) (· = σ) (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a)
      (P.pd.eval n) (TGC P n) := by
  have hfp := h.fpre
  have hNB := hfp.nb0
  have hNB16 : rg P n 16 ≤ NB := le_trans (grg_le P n (by norm_num)) hNB
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hWW := hc.hW
  have h21 := grg_le P n (show 16 ≤ 21 by norm_num)
  have h16 := grg16 P n
  obtain ⟨NB', h24, hNB1, hNB2, hfresh⟩ := hC.nb
  have hds := dsetup_ht σ hc
  set σ3 := Function.update (Function.update σ 100 ((rg P n 0 + 10 * SZ P n : ℕ) : ℤ)) 101 1
    with hσ3
  have hf3 : Fr (fun a => a = 100 ∨ a = 101) σ σ3 := fun a ha => by
    push_neg at ha; rw [hσ3, Function.update_of_ne ha.2, Function.update_of_ne ha.1]
  have k3 : ∀ a, a ≠ 100 → a ≠ 101 → σ3 a = σ a := fun a h1 h2 => hf3 a (by omega)
  have hC3 : gC P n STEP NB V σ0 j σ3 := hC.step hNB16 le_rfl hf3 (fun a ha => wr_num (by
    first | omega | (dsimp only at ha; omega)))
  have hcard := card_le_n Wc
  have hn0 : P.n0 + 1 ≤ Wc.card := by have := h.big; unfold M0 at this; omega
  have hDD := dense_domain P hP A hfp.symm hfp.irr V Wc hG.wV hfp.col3 hn0 hdeg
  obtain ⟨hR, hprog⟩ := hP.hPd _ hDD
  have hW3 : IsSet σ3 (rg P n 10) n Wc := isSet_low hn hf3 (fun a ha => by
    first | omega | (dsimp only at ha; omega)) hW
  have hCP : CPre P W n STEP A Wc 1 (rg P n 10) NB' σ3 :=
    { lay := hC3.lay hfp.lay hNB
      stepok := hfp.stepok
      wok := hfp.wok
      symm := hfp.symm
      irr := hfp.irr
      mat := hC3.mat hfp.mat hn hNB
      xb := by rw [hσ3, Function.update_of_ne (by norm_num), Function.update_self, grg_eq P n 10]
      xbr := ⟨le_rfl, by
        have := grg_lt P n (show 10 < 20 by norm_num) (t := n) (by have := gSZ P n; omega)
        omega⟩
      xset := hW3
      tt1 := by rw [hσ3, Function.update_self]; norm_num
      tt2 := ⟨le_rfl, by unfold tP; have := Nat.one_le_pow P.q 4 (by norm_num); omega⟩
      nb := by rw [k3 24 (by norm_num) (by norm_num)]; exact h24
      nb0 := le_trans hNB hNB1
      nbmax := by
        have := hfp.nbmax
        have : (j + 1) * STEP ≤ (2 * n + 3) * STEP := Nat.mul_le_mul_right _ (by omega)
        have : (j + 1) * STEP = j * STEP + STEP := by ring
        omega
      fresh := fun a ha => by rw [k3 a (by omega) (by omega)]; exact hfresh a ha }
  set B := P.pd.eval (copiesGraph A Wc 1).n with hB
  have hcall : PSHT W (CALLG P P.Pd) (· = σ3) (CPost P P.Pd n STEP B A Wc 1 NB' σ3)
      (fun _ => a) (fun _ => a) B (TC P P.Pd n B) :=
    (call_spec P hP P.Pd (Or.inr rfl) W n STEP B A Wc 1 (rg P n 10) NB' σ3 hCP hR
      (fun _ => a)).mono (fun _ h => h) (fun _ h => h) (Inv16.const a) (Inv16.const a)
      (Inv16.const _) (Inv16.const a) (fun _ _ => le_rfl)
      (fun _ _ => le_of_eq (ex_const _ a).symm) le_rfl le_rfl
  have hdec : PSHT W (.st DECODE) (CPost P P.Pd n STEP B A Wc 1 NB' σ3)
      (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) 0 (TDEC n) := by
    apply pfa
    intro σ4 hp
    apply pst
    have hNB' : rg P n 21 ≤ NB' := le_trans hNB hNB1
    have hC4 := gC.call hn hNB hC3 hNB1 hNB2 hp
    have kk : ∀ a, 16 ≤ a → a < 100 → a ≠ 20 → a ≠ 24 → σ4 a = σ a := fun a ha1 ha2 ha3 ha4 => by
      rw [hp.frame a ha1 (cx_low hn hNB' ha2 ha3 ha4), k3 a (by omega) (by omega)]
    obtain ⟨d, hans⟩ := hp.ans
    exact decode_ht P hP hn hNB hfp.symm hfp.irr j σ4 (hC4.ctx hfp.lay hNB hn hfp.wok) hC4
      Wc Vs U R2 ord hG (by rw [kk 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h42)
      (by rw [kk 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h43)
      (by rw [kk 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h44)
      (by rw [kk 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h41)
      (isSet_cx hn hNB' (by norm_num) (by norm_num) hp.frame hW3)
      (isSet_cx hn hNB' (by norm_num) (by norm_num) hp.frame
        (isSet_low hn hf3 (fun a ha => by first | omega | (dsimp only at ha; omega)) hVs))
      (isSet_cx hn hNB' (by norm_num) (by norm_num) hp.frame
        (isSet_low hn hf3 (fun a ha => by first | omega | (dsimp only at ha; omega)) hU))
      (hC4.mat hfp.mat hn hNB) h2 h.big hp.pos _ hans (hprog d)
  have hall := PSHT.seq (pst a hds) (PSHT.seq hcall hdec)
  have hBn : B ≤ P.pd.eval n := gpeval_mono P.pd (by rw [copies_n]; exact hcard)
  have hTC := TC_le_TCm P hBn
  exact pmono hall (fun _ h => h) (fun _ h => h) (by omega) (by simp only [TGC]; omega)
theorem gstep_ht (P : Prm) (hP : Ok P) {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop}
    {V : Finset (Fin n)} {σ0 : ℕ → ℤ} (h : GPre P W n STEP A V NB σ0) (a : ℝ)
    (j : ℕ) (hj : j < n + 1) (σ : ℕ → ℤ) (hI : gI P n STEP NB A V σ0 j σ) (h43 : σ 43 = j)
    (h42 : σ 42 = 0) :
    PSHT W (GSTEP P) (· = σ) (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a)
      (P.pd.eval n) (TGS P n) := by
  have hfp := h.fpre
  have hNB := hfp.nb0
  have hn : 2 ≤ n := by have := h.big; have := card_le_n V; unfold M0 at *; omega
  have hNB16 : rg P n 16 ≤ NB := le_trans (grg_le P n (by norm_num)) hNB
  obtain ⟨hC, hst⟩ := hI
  obtain ⟨-, Wc, Vs, U, R2, ord, hW, hVs, hU, h41, hG⟩ : gZ P n A V j σ := by
    rcases hst with hz | ⟨h2', -⟩ | ⟨h1', -⟩
    · exact hz
    · rw [h42] at h2'; norm_num at h2'
    · rw [h42] at h1'; norm_num at h1'
  have hc := hC.ctx hfp.lay hNB hn hfp.wok
  have hM := hC.mat hfp.mat hn hNB
  have hZ := hc.hZ
  have hR0 := hc.hR0
  have hWW := hc.hW
  obtain ⟨hw4, hn3, hpw, hpq⟩ := wok_facts hfp.wok
  have hcard := card_le_n Wc
  have e10 := grg_eq P n 10
  have e11 := grg_eq P n 11
  have e12 := grg_eq P n 12
  have hW' : IsSet σ (rg P n 0 + 10 * SZ P n) n Wc := by rw [← e10]; exact hW
  have hcw := countw_ht σ hc Wc hW'
  have hin : ∀ σ1, Fr (fun a => a = 44 ∨ a = 46 ∨ a = 47) σ σ1 ∧ σ1 44 = Wc.card →
      PSHT W (.ite (.v 40) (.mul (.c 2) (.v 44)) (.seq (.st (FINDLOW P.p P.q)) (GINNER P))
        (.st (.asg 42 (.c 1)))) (· = σ1) (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a)
        (P.pd.eval n) (1 + 3 + ((TFL n P.p P.q + TIN P n) + 2 + 2)) := by
    rintro σ1 ⟨hf1, h44⟩
    have hc1 := hc.fr hf1 (by norm_num) (by norm_num) (by norm_num)
    have k1 : ∀ a, a < 44 ∨ 47 < a → σ1 a = σ a := fun a ha => hf1 a (by
      first | omega | (dsimp only; omega))
    have h40 : σ1 40 = V.card := by rw [k1 40 (by omega)]; exact hC.m
    have hok : Ex.ok W σ1 (.mul (.c 2) (.v 44)) := by
      refine ⟨c_ok' 2 (by rw [show (2 : ℤ).natAbs = 2 from rfl]; omega), v_ok 44 (by norm_num), ?_⟩
      simp only [Ex.eval, h44]
      rw [show (2 : ℤ) * (Wc.card : ℤ) = ((2 * Wc.card : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      have := hpw 2 (by have := hP.hp; have := hP.hq; omega)
      nlinarith
    have hS2 : PSHT W (.st (.asg 42 (.c 1)))
        (fun τ => τ = σ1 ∧ ¬ Ex.eval τ (.v 40) ≤ Ex.eval τ (.mul (.c 2) (.v 44)))
        (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n) 2 := by
      apply pfa
      rintro τ ⟨rfl, hlt⟩
      have hlt' : 2 * Wc.card < V.card := by
        simp only [Ex.eval, h40, h44] at hlt; push_neg at hlt; exact_mod_cast hlt
      have hasg := asg_ht (W := W) τ 42 (by norm_num) (.c 1) 1 (by simp [Ex.depth])
        (c_ok' 1 (by rw [Int.natAbs_one]; omega)) (by simp [Ex.eval])
      refine pmono (pst a hasg) (fun _ h => h) ?_ (Nat.zero_le _) (by simp [Ex.size])
      rintro σ' rfl
      have hfr := hf1.trans (fun x hx => Function.update_of_ne hx (1 : ℤ) τ :
        Fr (fun x => x = 42) τ (Function.update τ 42 1))
      have hlow : ∀ x, (fun j => (fun a => a = 44 ∨ a = 46 ∨ a = 47) j ∨ (fun x => x = 42) j) x →
          x < 130 := fun x hx => by first | omega | (dsimp only at hx; omega)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hG.stop
      refine ⟨⟨hC.step hNB16 (Nat.le_succ j) hfr (fun x hx => wr_num (by
          first | omega | (dsimp only at hx; omega))),
        Or.inr (Or.inr ⟨by simp, Wc, Vs, U, R2, isSet_low hn hfr hlow hW, isSet_low hn hfr hlow hVs,
          isSet_low hn hfr hlow hU, (by rw [hfr 41 (by first | omega | (dsimp only; omega) | simp)];
                                         exact h41), a1, a2, a3, a4, a5, a6, hlt', a7⟩)⟩, ?_⟩
      rw [hfr 43 (by first | omega | (dsimp only; omega) | simp)]; exact h43
    have hS1 : PSHT W (.seq (.st (FINDLOW P.p P.q)) (GINNER P))
        (fun τ => τ = σ1 ∧ Ex.eval τ (.v 40) ≤ Ex.eval τ (.mul (.c 2) (.v 44)))
        (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n)
        (TFL n P.p P.q + TIN P n) := by
      apply pfa
      rintro τ ⟨rfl, hle⟩
      have h2 : V.card ≤ 2 * Wc.card := by
        simp only [Ex.eval, h40, h44] at hle; exact_mod_cast hle
      have hlow1 : ∀ x, (fun a => a = 44 ∨ a = 46 ∨ a = 47) x → x < 130 := fun x hx => by
        first | omega | (dsimp only at hx; omega)
      have hW1 : IsSet τ (rg P n 0 + 10 * SZ P n) n Wc := by
        rw [← e10]; exact isSet_low hn hf1 hlow1 hW
      have hM1 : IsMat τ (rg P n 0) n A := fun x y => by
        have := idx_lt x.isLt y.isLt
        rw [hf1 _ (by first | omega | (dsimp only; omega))]; exact hM x y
      have hfl := findlow_ht P.p P.q τ hc1 Wc A hW1 hM1 h44 hpw hpq
      have hinner : ∀ σ2, Fr (fun a => 45 ≤ a ∧ a ≤ 53) τ σ2 ∧ FLres A Wc P.p P.q n σ2 →
          PSHT W (GINNER P) (· = σ2) (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a)
            (P.pd.eval n) (TIN P n) := by
        rintro σ2 ⟨hf2, hFL⟩
        have hf12 := hf1.trans hf2
        have hlow : ∀ x, (fun j => (fun a => a = 44 ∨ a = 46 ∨ a = 47) j ∨
            (fun a => 45 ≤ a ∧ a ≤ 53) j) x → x < 130 := fun x hx => by
          first | omega | (dsimp only at hx; omega)
        have hc2 := hc1.fr hf2 (by norm_num) (by norm_num) (by norm_num)
        have hC2 : gC P n STEP NB V σ0 j σ2 := hC.step hNB16 le_rfl hf12 (fun x hx => wr_num (by
          first | omega | (dsimp only at hx; omega)))
        have hW2 := isSet_low hn hf12 hlow hW
        have hVs2 := isSet_low hn hf12 hlow hVs
        have hU2 := isSet_low hn hf12 hlow hU
        have k2 : ∀ x, x < 44 ∨ 53 < x → σ2 x = σ x := fun x hx => hf12 x (by
          first | omega | (dsimp only; omega))
        have h42' : σ2 42 = 0 := by rw [k2 42 (by omega)]; exact h42
        have h43' : σ2 43 = j := by rw [k2 43 (by omega)]; exact h43
        have h41' : σ2 41 = R2 := by rw [k2 41 (by omega)]; exact h41
        have h44' : σ2 44 = Wc.card := by rw [hf2 44 (by first | omega | (dsimp only; omega) | simp)]; exact h44
        have hok2 : Ex.ok W σ2 (.sub (.v 21) (.c 1)) := by
          refine ⟨v_ok 21 (by norm_num), c_ok' 1 (by rw [Int.natAbs_one]; omega), ?_⟩
          simp only [Ex.eval, hc2.h21]
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, Int.natAbs_natCast]; omega
        have hpeel : PSHT W (.st PEEL)
            (fun τ' => τ' = σ2 ∧ Ex.eval τ' (.v 45) ≤ Ex.eval τ' (.sub (.v 21) (.c 1)))
            (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n) 18 := by
          apply pfa
          rintro τ' ⟨rfl, hle'⟩
          simp only [Ex.eval, hc2.h21] at hle'
          rcases hFL with ⟨h45, -⟩ | ⟨w, hw, h45, hdeg⟩
          · exfalso; rw [h45] at hle'; omega
          · have hwn := w.isLt
            have hpe := peel_ht τ' hc2 w.val hwn h45
            refine pmono (pst a hpe) (fun _ h => h) ?_ (Nat.zero_le _) le_rfl
            rintro σ3 rfl
            have hfp3 : Fr (fun x => x = rg P n 0 + 10 * SZ P n + w.val ∨
                x = rg P n 0 + 11 * SZ P n + w.val) τ'
                (Function.update (Function.update τ' (rg P n 0 + 10 * SZ P n + w.val) 0)
                  (rg P n 0 + 11 * SZ P n + w.val) 1) := fun x hx => by
              push_neg at hx; rw [Function.update_of_ne hx.2, Function.update_of_ne hx.1]
            have hfr := hf12.trans hfp3
            have hW2' : IsSet τ' (rg P n 0 + 10 * SZ P n) n Wc := by rw [← e10]; exact hW2
            have hVs2' : IsSet τ' (rg P n 0 + 11 * SZ P n) n Vs := by rw [← e11]; exact hVs2
            have hU2' : IsSet τ' (rg P n 0 + 12 * SZ P n) n U := by rw [← e12]; exact hU2
            refine ⟨⟨hC.step hNB16 (Nat.le_succ j) hfr ?_, Or.inl ⟨?_, Wc.erase w, insert w Vs, U,
              R2, Function.update ord w j, ?_, ?_, ?_, ?_, hG.peel hP w hw hdeg⟩⟩, ?_⟩
            · intro x hx
              (try dsimp only at hx)
              rcases hx with (hx | hx) | (hx | hx)
              · exact wr_num (by omega)
              · exact wr_num (by omega)
              · exact reg_wr P n (k := 10) (by norm_num) (by norm_num) (by omega) (by omega)
              · exact reg_wr P n (k := 11) (by norm_num) (by norm_num) (by omega) (by omega)
            · rw [hfr 42 (by first | omega | (dsimp only; omega) | simp)]; exact h42
            · rw [e10]
              have := isSet_upd (S' := Wc.erase w) hW2' w (fun x hx => by simp [Finset.mem_erase, hx]) 0 (by simp)
              exact isSet_fr this (fun t ht => Function.update_of_ne (by omega) _ _)
            · rw [e11]
              have h11 : IsSet (Function.update τ' (rg P n 0 + 10 * SZ P n + w.val) 0)
                  (rg P n 0 + 11 * SZ P n) n Vs :=
                isSet_fr hVs2' (fun t ht => Function.update_of_ne (by omega) _ _)
              exact isSet_upd (S' := insert w Vs) h11 w (fun x hx => by simp [hx]) 1 (by simp)
            · rw [e12]
              exact isSet_fr hU2' (fun t ht => by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
            · rw [hfr 41 (by first | omega | (dsimp only; omega) | simp)]; exact h41
            · rw [hfr 43 (by first | omega | (dsimp only; omega) | simp)]; exact h43
        have hcallb : PSHT W (GCALL P)
            (fun τ' => τ' = σ2 ∧ ¬ Ex.eval τ' (.v 45) ≤ Ex.eval τ' (.sub (.v 21) (.c 1)))
            (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n) (TGC P n) := by
          apply pfa
          rintro τ' ⟨rfl, hnle⟩
          simp only [Ex.eval, hc2.h21] at hnle
          rcases hFL with ⟨h45, hall⟩ | ⟨w, hw, h45, -⟩
          · exact gcall_ht P hP h a hn j hj τ' hc2 hC2 Wc Vs U R2 ord hG h42' h43' h44' h41'
              hW2 hVs2 hU2 h2 (fun w hw => hall w hw w.isLt)
          · exfalso; rw [h45] at hnle; have := w.isLt; omega
        have hite := PSHT.ite (W := W) (a := .v 45) (b := .sub (.v 21) (.c 1)) (P := (· = σ2))
          (Inv16.const a) (by simp [Ex.depth]) (by simp [Ex.depth])
          (fun τ' e => by subst e; exact ⟨v_ok 45 (by norm_num), hok2⟩) hpeel hcallb
        exact pmono hite (fun _ h => h) (fun _ h => h) le_rfl (by simp only [TIN, Ex.size]; omega)
      exact pmono (PSHT.seq (pst a hfl) (pfa hinner)) (fun _ h => h) (fun _ h => h) (by omega)
        le_rfl
    have hite := PSHT.ite (W := W) (a := .v 40) (b := .mul (.c 2) (.v 44)) (P := (· = σ1))
      (Inv16.const a) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun τ e => by subst e; exact ⟨v_ok 40 (by norm_num), hok⟩) hS1 hS2
    exact pmono hite (fun _ h => h) (fun _ h => h) le_rfl (by simp only [Ex.size]; omega)
  exact pmono (PSHT.seq (pst a hcw) (pfa hin)) (fun _ h => h) (fun _ h => h) (by omega) le_rfl
theorem body_ht (P : Prm) (hP : Ok P) {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop}
    {V : Finset (Fin n)} {σ0 : ℕ → ℤ} (h : GPre P W n STEP A V NB σ0) (a : ℝ)
    (j : ℕ) (hj : j < n + 1) :
    PSHT W (GBODY P) (fun σ => gI P n STEP NB A V σ0 j σ ∧ σ 43 = j) (gQ P n STEP NB A V σ0 j)
      (fun _ => a) (fun _ => a) (P.pd.eval n) (TB P n) := by
  obtain ⟨hw4, hn3, hpw, hpq⟩ := wok_facts h.fpre.wok
  apply pfa
  rintro σ ⟨hI, h43⟩
  have h1 : PSHT W (GSTEP P) (fun τ => τ = σ ∧ Ex.eval τ (.v 42) ≤ Ex.eval τ (.c 0))
      (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n) (TGS P n) := by
    apply pfa
    rintro τ ⟨rfl, hle⟩
    have h42 : τ 42 = 0 := by
      simp only [Ex.eval] at hle
      rcases hI.2 with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact h'
      · rw [h'] at hle; norm_num at hle
      · rw [h'] at hle; norm_num at hle
    exact gstep_ht P hP h a j hj τ hI h43 h42
  have h2 : PSHT W (.st .skip) (fun τ => τ = σ ∧ ¬ Ex.eval τ (.v 42) ≤ Ex.eval τ (.c 0))
      (gQ P n STEP NB A V σ0 j) (fun _ => a) (fun _ => a) (P.pd.eval n) 0 := by
    apply pfa
    rintro τ ⟨rfl, hnle⟩
    refine pmono (pst a (SHT.skip (W := W) (· = τ))) (fun _ h => h) ?_ (Nat.zero_le _) le_rfl
    rintro σ' rfl
    refine ⟨⟨hI.1.mono_j (Nat.le_succ j), ?_⟩, h43⟩
    rcases hI.2 with ⟨h', -⟩ | hs | hs
    · exfalso; simp only [Ex.eval, h'] at hnle; norm_num at hnle
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs)
  have hite := PSHT.ite (W := W) (a := .v 42) (b := .c 0) (P := (· = σ))
    (Inv16.const a) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun τ _ => ⟨v_ok 42 (by norm_num), c_ok' 0 (by rw [Int.natAbs_zero]; omega)⟩) h1 h2
  exact pmono hite (fun _ h => h) (fun _ h => h) le_rfl (by simp only [TB, Ex.size]; omega)
def PB (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n
theorem PB.const (c : ℕ) : PB fun _ => c := ⟨Polynomial.C c, fun n => by simp⟩
theorem PB.idn : PB fun n => n := ⟨Polynomial.X, fun n => by simp⟩
theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n + g n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by simp only [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩
theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n * g n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by simp only [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩
theorem PB.le {f g : ℕ → ℕ} (hg : PB g) (h : ∀ n, f n ≤ g n) : PB f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => le_trans (h n) (hp n)⟩
theorem PB.fc {N S T : ℕ → ℕ} (hN : PB N) (hS : PB S) (hT : PB T) :
    PB fun n => forCost (N n) (S n) (T n) :=
  PB.le ((hN.mul ((hT.add hS).add (PB.const 9))).add (hS.add (PB.const 7)))
    (fun n => le_of_eq (by (try dsimp only); unfold forCost; ring))
end GM
def GAME (P : Prm) : PS := PS.forL 43 (.add (.v 21) (.c 1)) (GM.GBODY P)
def TG (P : Prm) (n : ℕ) : ℕ := forCost (n + 1) 3 (GM.TB P n)
open GM in
theorem game_spec (P : Prm) (hP : Ok P) (W n STEP NB : ℕ) (A : Fin n → Fin n → Prop)
    (V : Finset (Fin n)) (σ0 : ℕ → ℤ) (h : GPre P W n STEP A V NB σ0) (a : ℝ) :
    PSHT W (GAME P) (· = σ0) (GPost P n STEP A V NB σ0) (fun _ => a) (fun _ => a)
      (KG P n) (TG P n) := by
  have hfp := h.fpre
  have hNB := hfp.nb0
  have hn : 2 ≤ n := by have := h.big; have := card_le_n V; unfold M0 at *; omega
  have hNB16 : rg P n 16 ≤ NB := le_trans (grg_le P n (by norm_num)) hNB
  obtain ⟨hw4, hn3, hpw, hpq⟩ := wok_facts hfp.wok
  have hP0 : ∀ σ, (· = σ0) σ → gI P n STEP NB A V σ0 0 (Function.update σ 43 0) := by
    rintro σ rfl
    have hf : Fr (fun x => x = 43) σ (Function.update σ 43 0) := fun x hx =>
      Function.update_of_ne hx _ _
    have hC0 : gC P n STEP NB V σ 0 σ := ⟨fun _ _ _ => rfl, h.m, ⟨NB, hfp.nb, le_rfl, by simp,
      hfp.fresh⟩⟩
    have hI0 : gI P n STEP NB A V σ 0 σ := ⟨hC0, Or.inl ⟨h.gd, V, ∅, ∅, 0, fun _ => 0, h.w, h.vs,
      h.u, by rw [h.r2]; norm_num, G0.init P hP A V⟩⟩
    exact hI0.sc hn hNB16 hf (fun x hx => by
      have hx' : x = 43 := hx
      subst hx'; unfold gSc; omega)
  have hInv : ∀ j σ, j ≤ n + 1 → gI P n STEP NB A V σ0 j σ →
      Ex.ok W σ (.add (.v 21) (.c 1)) ∧ Ex.eval σ (.add (.v 21) (.c 1)) = ((n + 1 : ℕ) : ℤ) := by
    intro j σ _ hI
    have hc := hI.1.ctx hfp.lay hNB hn hfp.wok
    refine ⟨⟨v_ok 21 (by norm_num), c_ok' 1 (by rw [Int.natAbs_one]; omega), ?_⟩, ?_⟩
    · simp only [Ex.eval, hc.h21]
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    · simp only [Ex.eval, hc.h21]; push_cast; ring
  have hupd : ∀ j σ (z : ℤ), gI P n STEP NB A V σ0 j σ →
      gI P n STEP NB A V σ0 j (Function.update σ 43 z) := fun j σ z hI =>
    hI.sc hn hNB16 (fun x hx => Function.update_of_ne hx z σ) (fun x hx => by
      have hx' : x = 43 := hx
      subst hx'; unfold gSc; omega)
  have hfor := PSHT.forL (W := W) (i := 43) (hi := .add (.v 21) (.c 1)) (body := GBODY P)
    (P := (· = σ0)) (n + 1) (fun j σ => gI P n STEP NB A V σ0 j σ) (fun _ _ => a)
    (Kb := P.pd.eval n) (Tb := TB P n) (by norm_num) (by simp [Ex.depth]) (by omega) hP0 hInv hupd
    (fun _ => Inv16.const a) (fun _ _ _ => rfl) (fun j hj => body_ht P hP h a j hj)
  refine pmono hfor (fun _ h => h) ?_ le_rfl le_rfl
  rintro σ ⟨⟨hC, hst⟩, -⟩
  obtain ⟨NB', h24, h1, h2, hfr⟩ := hC.nb
  refine ⟨fun k hk hx => hC.fr k hk (fun hg => hx (gX_FX hg)), hC.m, ⟨NB', h24, h1, h2, hfr⟩, ?_⟩
  rcases hst with ⟨-, Wc, Vs, U, R2, ord, -, -, -, -, hG⟩ | hs | hs
  · exfalso; have := hG.it; have := card_le_n V; omega
  · exact Or.inl hs
  · exact Or.inr hs
open GM in
theorem TG_poly (P : Prm) : ∃ pT : Polynomial ℕ, ∀ n, TG P n ≤ pT.eval n := by
  obtain ⟨c, pT, hTC⟩ := TC_poly P P.Pd
  have hpd : PB fun n => P.pd.eval n := ⟨P.pd, fun _ => le_rfl⟩
  have hfc1 : ∀ k : ℕ, PB fun n => forCost n 1 k := fun k => PB.fc PB.idn (PB.const 1) (PB.const k)
  have hTDG : PB fun n => TDG n :=
    PB.le ((PB.const 2).add (hfc1 40)) (fun n => by unfold TDG; (try dsimp only); omega)
  have hTCW : PB fun n => TCW n :=
    PB.le ((PB.const 2).add (hfc1 (12 + 4))) (fun n => by unfold TCW; (try dsimp only); omega)
  have hTFB : PB fun n => TFB n P.p P.q :=
    PB.le (((PB.const 17).add hTDG).add (PB.const (TPW P.q + TPW P.p)))
      (fun n => by unfold TFB; (try dsimp only); omega)
  have hTFL : PB fun n => TFL n P.p P.q :=
    PB.le ((PB.const 2).add (PB.fc PB.idn (PB.const 1) hTFB))
      (fun n => by unfold TFL; (try dsimp only); omega)
  have hTCL : PB fun n => TCL n := PB.le (hfc1 9) (fun n => by unfold TCL; (try dsimp only); omega)
  have hTMK : PB fun n => TMK n := PB.le (hfc1 29) (fun n => by unfold TMK; (try dsimp only); omega)
  have hTRB : PB fun n => TRB n :=
    PB.le (hTDG.add (PB.const 39)) (fun n => by unfold TRB THT; (try dsimp only); omega)
  have hTRM : PB fun n => TRM n :=
    PB.le (PB.fc PB.idn (PB.const 1) hTRB) (fun n => by unfold TRM; (try dsimp only); omega)
  have hTT1 : PB fun n => TT1 n :=
    PB.le ((hTCL.add hTMK).add (PB.const 4)) (fun n => by unfold TT1; (try dsimp only); omega)
  have hTT2 : PB fun n => TT2 n :=
    PB.le (((hTCL.add hTMK).add hTMK).add hTRM) (fun n => by unfold TT2; (try dsimp only); omega)
  have hTDEC : PB fun n => TDEC n :=
    PB.le ((hTT1.add hTT2).add (PB.const (TT3 + 17))) (fun n => by unfold TDEC; (try dsimp only); omega)
  have hTCm : PB fun n => TCm P n := by
    have hpT : PB fun n => pT.eval n := ⟨pT, fun _ => le_rfl⟩
    refine PB.le (PB.add hpT (PB.mul (PB.const c) (PB.add hpd (PB.const 1)))) (fun n => ?_)
    (try dsimp only)
    unfold TCm
    apply Finset.sup_le
    intro B hB
    have := Finset.mem_range.1 hB
    have h1 := hTC n B
    have h2 : c * (B + 1) ≤ c * (P.pd.eval n + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hTGC : PB fun n => TGC P n :=
    PB.le ((hTCm.add hTDEC).add (PB.const 8)) (fun n => by unfold TGC; (try dsimp only); omega)
  have hTIN : PB fun n => TIN P n :=
    PB.le (hTGC.add (PB.const 24)) (fun n => by unfold TIN; (try dsimp only); omega)
  have hTGS : PB fun n => TGS P n :=
    PB.le (((hTCW.add hTFL).add hTIN).add (PB.const 8)) (fun n => by unfold TGS; (try dsimp only); omega)
  have hTB : PB fun n => TB P n :=
    PB.le (hTGS.add (PB.const 4)) (fun n => by unfold TB; (try dsimp only); omega)
  have hTG : PB fun n => TG P n :=
    PB.le (PB.fc (PB.idn.add (PB.const 1)) (PB.const 3) hTB)
      (fun n => by unfold TG; (try dsimp only); omega)
  exact hTG
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace Sp
def degIn {n : ℕ} (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (v : Fin n) : ℕ :=
  (Vs.filter fun x => A v x).card
def Xs (P : Prm) {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) (Vs : Finset (Fin n)) : Finset (Fin n) :=
  Vs.filter fun v => degIn A Vs v ^ P.q < 4 ^ P.q * m ^ P.p
theorem Xs_sub (P : Prm) {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) (Vs : Finset (Fin n)) :
    Xs P A m Vs ⊆ Vs := Finset.filter_subset _ _
theorem deg_split {n : ℕ} (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (ord : Fin n → ℕ)
    (hinj : ∀ v ∈ Vs, ∀ x ∈ Vs, ord v = ord x → v = x) (irr : ∀ i, ¬ A i i) (v : Fin n)
    (hv : v ∈ Vs) :
    degIn A Vs v = (Vs.filter fun x => ord v < ord x ∧ A v x).card +
      (Vs.filter fun x => ord x < ord v ∧ A v x).card := by
  unfold degIn
  rw [← Finset.card_filter_add_card_filter_not (s := Vs.filter fun x => A v x)
    (fun x => ord v < ord x)]
  congr 1
  · rw [Finset.filter_filter]; apply congrArg; apply Finset.filter_congr
    intro x _; tauto
  · rw [Finset.filter_filter]; apply congrArg; apply Finset.filter_congr
    intro x hx
    constructor
    · rintro ⟨h1, h2⟩
      have hne : ord x ≠ ord v := fun e => by
        have := hinj x hx v hv e; subst this; exact irr _ h1
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h3⟩; exact ⟨h3, by omega⟩
theorem sum_earlier {n : ℕ} (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (ord : Fin n → ℕ)
    (symm : ∀ i j, A i j → A j i) :
    ∑ v ∈ Vs, (Vs.filter fun x => ord x < ord v ∧ A v x).card =
      ∑ v ∈ Vs, (Vs.filter fun x => ord v < ord x ∧ A v x).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro v _
  have : (ord x < ord v ∧ A v x) ↔ (ord x < ord v ∧ A x v) :=
    ⟨fun ⟨a, b⟩ => ⟨a, symm _ _ b⟩, fun ⟨a, b⟩ => ⟨a, symm _ _ b⟩⟩
  simp only [this]
theorem degen_count {n : ℕ} (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (D : ℝ)
    (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i) (hD : Degen A Vs D) (hne : Vs.Nonempty) :
    2 * (Vs.filter fun v => 4 * D ≤ (degIn A Vs v : ℝ)).card < Vs.card := by
  obtain ⟨ord, hinj, hlt⟩ := hD
  set H := Vs.filter fun v => 4 * D ≤ (degIn A Vs v : ℝ)
  have hsum : (∑ v ∈ Vs, (degIn A Vs v : ℝ)) =
      2 * ∑ v ∈ Vs, ((Vs.filter fun x => ord v < ord x ∧ A v x).card : ℝ) := by
    have e1 : ∀ v ∈ Vs, (degIn A Vs v : ℝ) = ((Vs.filter fun x => ord v < ord x ∧ A v x).card : ℝ)
        + ((Vs.filter fun x => ord x < ord v ∧ A v x).card : ℝ) := fun v hv => by
      rw [deg_split A Vs ord hinj irr v hv]; push_cast; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    have := sum_earlier A Vs ord symm
    have h2 : (∑ v ∈ Vs, ((Vs.filter fun x => ord x < ord v ∧ A v x).card : ℝ)) =
        ∑ v ∈ Vs, ((Vs.filter fun x => ord v < ord x ∧ A v x).card : ℝ) := by
      exact_mod_cast this
    rw [h2]; ring
  have hL : (∑ v ∈ Vs, ((Vs.filter fun x => ord v < ord x ∧ A v x).card : ℝ)) <
      ∑ v ∈ Vs, D := Finset.sum_lt_sum_of_nonempty hne (fun v hv => hlt v hv)
  have hD0 : 0 < D := by
    obtain ⟨v, hv⟩ := hne
    exact lt_of_le_of_lt (by positivity) (hlt v hv)
  have hH : (∑ v ∈ H, 4 * D) ≤ ∑ v ∈ Vs, (degIn A Vs v : ℝ) := by
    calc (∑ v ∈ H, 4 * D) ≤ ∑ v ∈ H, (degIn A Vs v : ℝ) :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ Vs, (degIn A Vs v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hH hL
  have : (H.card : ℝ) * (4 * D) < 2 * (Vs.card * D) := by linarith
  have h2 : (2 * H.card : ℝ) < Vs.card := by nlinarith
  exact_mod_cast h2
theorem rpow_q (P : Prm) (hP : Ok P) (m : ℕ) : ((m : ℝ) ^ P.β) ^ P.q = (m : ℝ) ^ P.p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hP.hβ,
    div_mul_cancel₀ _ (by exact_mod_cast hP.hq.ne'), Real.rpow_natCast]
theorem lt_of_powq (P : Prm) (hP : Ok P) (m d : ℕ) (h : d ^ P.q < 4 ^ P.q * m ^ P.p) :
    (d : ℝ) < 4 * (m : ℝ) ^ P.β := by
  have h' : (d : ℝ) ^ P.q < (4 * (m : ℝ) ^ P.β) ^ P.q := by
    rw [mul_pow, rpow_q P hP]; exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ P.q (by positivity) h'
theorem powq_of_lt (P : Prm) (hP : Ok P) (m d : ℕ) (h : (d : ℝ) < 4 * (m : ℝ) ^ P.β) :
    d ^ P.q < 4 ^ P.q * m ^ P.p := by
  have h' : (d : ℝ) ^ P.q < (4 * (m : ℝ) ^ P.β) ^ P.q :=
    pow_lt_pow_left₀ h (by positivity) hP.hq.ne'
  rw [mul_pow, rpow_q P hP] at h'
  exact_mod_cast h'
theorem Xs_big (P : Prm) (hP : Ok P) {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ)
    (Vs : Finset (Fin n)) (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i)
    (hD : Degen A Vs ((m : ℝ) ^ P.β)) (hne : Vs.Nonempty) :
    Vs.card < 2 * (Xs P A m Vs).card := by
  have h1 := degen_count A Vs _ symm irr hD hne
  have h2 : (Vs.filter fun v => 4 * (m : ℝ) ^ P.β ≤ (degIn A Vs v : ℝ)).card +
      (Xs P A m Vs).card = Vs.card := by
    unfold Xs
    rw [← Finset.card_filter_add_card_filter_not
      (s := Vs) (fun v => 4 * (m : ℝ) ^ P.β ≤ (degIn A Vs v : ℝ))]
    congr 1
    apply congrArg; apply Finset.filter_congr
    intro v _
    constructor
    · intro h; exact not_le.mpr (lt_of_powq P hP m _ h)
    · intro h; exact powq_of_lt P hP m _ (not_le.mp h)
  omega
theorem cEmb_mem {n : ℕ} (X : Finset (Fin n)) {tt : ℕ} (a : Fin (tt * X.card)) : cEmb X a ∈ X := by
  unfold cEmb; exact Finset.orderEmbOfFin_mem _ _ _
theorem cEmb_eq {n : ℕ} (X : Finset (Fin n)) {tt : ℕ} (a : Fin (tt * X.card)) (i : Fin X.card)
    (h : a.val % X.card = i.val) : cEmb X a = X.orderEmbOfFin rfl i := by
  unfold cEmb; congr 1; exact Fin.ext h
theorem copies_adj {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (a b : Fin (copiesGraph A X tt).n) :
    (copiesGraph A X tt).G.Adj a b ↔
      a ≠ b ∧ a.val / X.card = b.val / X.card ∧ A (cEmb X a) (cEmb X b) :=
  (SimpleGraph.fromRel_adj (V := Fin (tt * X.card))
    (fun a b => a.val / X.card = b.val / X.card ∧ A (cEmb X a) (cEmb X b)) a b).trans (by
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, h.1.symm, symm _ _ h.2⟩
    · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩)
theorem copies_colorable {n : ℕ} (A : Fin n → Fin n → Prop) (X V : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (hXV : X ⊆ V)
    (col3 : ∃ κ : Fin n → Fin 3, ∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y) :
    ThreeColorable (copiesGraph A X tt) := by
  obtain ⟨κ, hκ⟩ := col3
  refine ⟨SimpleGraph.Coloring.mk (fun a => κ (cEmb X a)) ?_⟩
  intro a b hab
  rw [copies_adj A X tt symm] at hab
  exact hκ _ (hXV (cEmb_mem X a)) _ (hXV (cEmb_mem X b)) hab.2.2
theorem copies_degree {n : ℕ} (A : Fin n → Fin n → Prop) (X Vs : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (hXV : X ⊆ Vs) (a : Fin (copiesGraph A X tt).n) :
    (copiesGraph A X tt).G.degree a ≤ degIn A Vs (cEmb X a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degIn
  apply Finset.card_le_card_of_injOn (fun b => cEmb X b)
  · intro b hb
    have hb1 : b ∈ (copiesGraph A X tt).G.neighborFinset a := hb
    have hb' := (copies_adj A X tt symm a b).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb1)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hXV (cEmb_mem X b), hb'.2.2⟩)
  · intro b hb c hc hbc
    have hb1 : b ∈ (copiesGraph A X tt).G.neighborFinset a := hb
    have hc1 : c ∈ (copiesGraph A X tt).G.neighborFinset a := hc
    have hb' := (copies_adj A X tt symm a b).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb1)
    have hc' := (copies_adj A X tt symm a c).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hc1)
    have hm : b.val % X.card = c.val % X.card := by
      have hbc' : cEmb X b = cEmb X c := hbc
      unfold cEmb at hbc'
      have := (X.orderEmbOfFin rfl).injective hbc'
      simpa using congrArg Fin.val this
    apply Fin.ext
    rw [← Nat.div_add_mod b.val X.card, ← Nat.div_add_mod c.val X.card, hm, ← hb'.2.1, hc'.2.1]
theorem copies_sparse (P : Prm) (hP : Ok P) {n : ℕ} (A : Fin n → Fin n → Prop)
    (V Vs : Finset (Fin n)) (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i)
    (hsub : Vs ⊆ V) (hq4 : V.card < 4 * Vs.card) (hbig : M0 P ≤ V.card)
    (hD : Degen A Vs ((V.card : ℝ) ^ P.β))
    (col3 : ∃ κ : Fin n → Fin 3, ∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y) :
    SparseDomain P.β P.n0 (copiesGraph A (Xs P A V.card Vs) (tP P)) ∧
      V.card < 8 * (Xs P A V.card Vs).card := by
  set X := Xs P A V.card Vs with hXdef
  have hne : Vs.Nonempty := Finset.card_pos.mp (by unfold M0 at hbig; omega)
  have hX2 := Xs_big P hP A V.card Vs symm irr hD hne
  rw [← hXdef] at hX2
  have h8 : V.card < 8 * X.card := by omega
  refine ⟨⟨copies_colorable A X V _ symm ((Xs_sub P A _ Vs).trans hsub) col3, ?_, ?_⟩, h8⟩
  · 
    have hN : (copiesGraph A X (tP P)).n = tP P * X.card := rfl
    have hm4 : 4 * (V.card : ℝ) ^ P.β ≤ ((copiesGraph A X (tP P)).n : ℝ) ^ P.β := by
      rw [hN]
      have hb0 : 0 ≤ P.β := by rw [hP.hβ]; positivity
      have h1 : ((4 : ℝ) ^ P.q * V.card) ≤ ((tP P * X.card : ℕ) : ℝ) := by
        unfold tP; push_cast
        have : (V.card : ℝ) ≤ 8 * X.card := by exact_mod_cast h8.le
        have h4 : (0 : ℝ) ≤ 4 ^ P.q := by positivity
        nlinarith
      calc 4 * (V.card : ℝ) ^ P.β ≤ ((4 : ℝ) ^ P.q) ^ P.β * (V.card : ℝ) ^ P.β := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hP.hβ,
              mul_div_cancel₀ _ (by exact_mod_cast hP.hq.ne'), Real.rpow_natCast]
            have := hP.hp
            calc (4 : ℝ) = 4 ^ 1 := by norm_num
              _ ≤ 4 ^ P.p := pow_le_pow_right₀ (by norm_num) hP.hp
        _ = ((4 : ℝ) ^ P.q * V.card) ^ P.β := by rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hb0
    have hdeg : ∀ a, (((copiesGraph A X (tP P)).G.degree a : ℕ) : ℝ) ≤
        ((copiesGraph A X (tP P)).n : ℝ) ^ P.β := by
      intro a
      have h1 := copies_degree A X Vs (tP P) symm (Xs_sub P A _ Vs) a
      have hx := cEmb_mem X a
      have hlt := lt_of_powq P hP V.card _ (Finset.mem_filter.mp hx).2
      have : (((copiesGraph A X (tP P)).G.degree a : ℕ) : ℝ) ≤ (degIn A Vs (cEmb X a) : ℝ) := by
        exact_mod_cast h1
      linarith
    unfold maxDeg
    have hmax := SimpleGraph.maxDegree_le_of_forall_degree_le (copiesGraph A X (tP P)).G
      ⌊((copiesGraph A X (tP P)).n : ℝ) ^ P.β⌋₊ (fun v => Nat.le_floor (hdeg v))
    calc ((copiesGraph A X (tP P)).G.maxDegree : ℝ) ≤ (⌊((copiesGraph A X (tP P)).n : ℝ) ^ P.β⌋₊ : ℝ) := by
          exact_mod_cast hmax
      _ ≤ _ := Nat.floor_le (by positivity)
  · show P.n0 ≤ tP P * X.card
    unfold M0 at hbig; unfold tP
    have : 1 ≤ 4 ^ P.q := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
theorem softPower_pos (α : ℝ) (k N : ℕ) (hN : 1 ≤ N) : 0 < softPower α k N := by
  unfold softPower
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  positivity
theorem softPower_nonneg (α : ℝ) (k N : ℕ) : 0 ≤ softPower α k N := by
  unfold softPower
  have h2 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by norm_cast; omega)
  positivity
theorem softPower_mono (α : ℝ) (hα : 0 ≤ α) (k : ℕ) {N M : ℕ} (h : N ≤ M) :
    softPower α k N ≤ softPower α k M := by
  unfold softPower
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h
  have h2 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by norm_cast; omega)
  have h3 : Real.log ((N : ℝ) + 2) ≤ Real.log ((M : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) hNM hα) (pow_le_pow_left₀ h2 h3 k)
    (by positivity) (by positivity)
theorem softPower_mul (P : Prm) (hP : Ok P) (N n : ℕ) (hN : N ≤ tP P * n) :
    softPower P.α P.k N ≤ ct P * softPower P.α P.k n := by
  refine (softPower_mono P.α hP.hα0.le P.k hN).trans ?_
  unfold softPower ct
  have ht : (1 : ℝ) ≤ tP P := by unfold tP; norm_cast; have := Nat.one_le_pow P.q 4 (by norm_num); omega
  have hlt : 0 ≤ Real.log (tP P : ℝ) := Real.log_nonneg ht
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hlog : Real.log (((tP P * n : ℕ) : ℝ) + 2) ≤
      (1 + Real.log (tP P) / Real.log 2) * Real.log ((n : ℝ) + 2) := by
    have e1 : Real.log (((tP P * n : ℕ) : ℝ) + 2) ≤ Real.log ((tP P : ℝ) * ((n : ℝ) + 2)) := by
      apply Real.log_le_log (by positivity)
      push_cast; nlinarith
    rw [Real.log_mul (by positivity) (by positivity)] at e1
    have e2 : Real.log (tP P : ℝ) ≤ Real.log (tP P) / Real.log 2 * Real.log ((n : ℝ) + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hln hlt
    linarith
  have hl0 : 0 ≤ Real.log (((tP P * n : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_cast; omega)
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have hp := pow_le_pow_left₀ hl0 (by push_cast at hlog ⊢; exact hlog) P.k
  rw [mul_pow] at hp
  have ha : 0 ≤ (tP P : ℝ) ^ P.α := by positivity
  have hb : 0 ≤ (n : ℝ) ^ P.α := by positivity
  calc (tP P : ℝ) ^ P.α * (n : ℝ) ^ P.α * Real.log ((tP P : ℝ) * (n : ℝ) + 2) ^ P.k
      ≤ (tP P : ℝ) ^ P.α * (n : ℝ) ^ P.α * ((1 + Real.log (tP P) / Real.log 2) ^ P.k *
          Real.log ((n : ℝ) + 2) ^ P.k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast at hp; exact hp
    _ = _ := by ring
theorem big_of_card (P : Prm) (hP : Ok P) {n : ℕ} (m xc N s : ℕ) (hm : m < 8 * xc) (hN : N ≤ tP P * n)
    (hN1 : 1 ≤ N) (hs : (xc : ℝ) / (P.C * softPower P.α P.k N) ≤ s) :
    (m : ℝ) ≤ Kc P * softPower P.α P.k n * s := by
  have hf := softPower_pos P.α P.k N hN1
  have hC := hP.hC
  have hg := softPower_mul P hP N n hN
  have hfn := softPower_nonneg P.α P.k n
  have hct : 0 ≤ ct P := by
    unfold ct
    have h0 : (0:ℝ) ≤ tP P := by positivity
    have h2 : 0 ≤ Real.log (tP P : ℝ) / Real.log 2 := by
      apply div_nonneg _ (Real.log_nonneg (by norm_num))
      apply Real.log_nonneg; unfold tP; norm_cast
      have := Nat.one_le_pow P.q 4 (by norm_num); omega
    positivity
  have hK : 8 * P.C * ct P ≤ Kc P := by unfold Kc; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hs0 : 0 ≤ (s : ℝ) := by positivity
  have h1 : (xc : ℝ) ≤ P.C * softPower P.α P.k N * s := by
    rw [div_le_iff₀ (by positivity)] at hs; linarith
  have hm' : (m : ℝ) ≤ 8 * xc := by exact_mod_cast hm.le
  calc (m : ℝ) ≤ 8 * (P.C * softPower P.α P.k N * s) := by linarith
    _ ≤ 8 * (P.C * (ct P * softPower P.α P.k n) * s) := by gcongr
    _ = (8 * P.C * ct P) * softPower P.α P.k n * s := by ring
    _ ≤ Kc P * softPower P.α P.k n * s := by gcongr
def cntC {n : ℕ} (X : Finset (Fin n)) (e : ℕ → ℤ) (jc : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin X.card => e (jc * X.card + i.val) = 1).card
def validC {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (e : ℕ → ℤ) (jc : ℕ) : Prop :=
  (∀ i : Fin X.card, e (jc * X.card + i.val) = 0 ∨ e (jc * X.card + i.val) = 1) ∧
  ∀ i i' : Fin X.card, e (jc * X.card + i.val) = 1 → e (jc * X.card + i'.val) = 1 →
    ¬ A (X.orderEmbOfFin rfl i) (X.orderEmbOfFin rfl i')
theorem copy_idx_lt {n : ℕ} (X : Finset (Fin n)) (tt jc : ℕ) (i : Fin X.card) (hjc : jc < tt) :
    jc * X.card + i.val < tt * X.card := by
  have := i.isLt
  calc jc * X.card + i.val < jc * X.card + X.card := by omega
    _ = (jc + 1) * X.card := by ring
    _ ≤ tt * X.card := Nat.mul_le_mul_right _ hjc
theorem copy_good {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i) (C f : ℝ) (hCf : 0 ≤ C * f)
    (l : List ℤ) (e : ℕ → ℤ) (h : IsProgressP1 C f (copiesGraph A X tt) l)
    (he : ∀ a, a < l.length → l.getD a 0 = e a) (htt : 1 ≤ tt) :
    (∀ jc, jc < tt → validC A X e jc) ∧
      ∃ jc, jc < tt ∧ ((copiesGraph A X tt).n : ℝ) ≤ C * f * tt * cntC X e jc := by
  obtain ⟨Sq, ⟨hlen, hget⟩, hind, hcard⟩ := h
  have hN : (copiesGraph A X tt).n = tt * X.card := rfl
  have hev : ∀ a : Fin (copiesGraph A X tt).n, e a.val = if a ∈ Sq then 1 else 0 := by
    intro a
    rw [← he a.val (by rw [hlen]; exact a.isLt)]; exact hget a
  have hX0 : ∀ i : Fin X.card, 0 < X.card := fun i => lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have mk : ∀ jc, jc < tt → ∀ i : Fin X.card, ∃ a : Fin (copiesGraph A X tt).n,
      a.val = jc * X.card + i.val ∧ a.val / X.card = jc ∧ cEmb X a = X.orderEmbOfFin rfl i := by
    intro jc hjc i
    refine ⟨⟨jc * X.card + i.val, by rw [hN]; exact copy_idx_lt X tt jc i hjc⟩, rfl, ?_, ?_⟩
    · show (jc * X.card + i.val) / X.card = jc
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hX0 i), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    · apply cEmb_eq
      show (jc * X.card + i.val) % X.card = i.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  refine ⟨fun jc hjc => ⟨fun i => ?_, fun i i' h1 h2 hA => ?_⟩, ?_⟩
  · obtain ⟨a, ha, -, -⟩ := mk jc hjc i
    rw [← ha, hev a]; split_ifs <;> simp
  · obtain ⟨a, ha, hda, hca⟩ := mk jc hjc i
    obtain ⟨b, hb, hdb, hcb⟩ := mk jc hjc i'
    rw [← ha, hev a] at h1; rw [← hb, hev b] at h2
    have haS : a ∈ Sq := by by_contra hh; simp [hh] at h1
    have hbS : b ∈ Sq := by by_contra hh; simp [hh] at h2
    have hne : a ≠ b := by
      intro hab; subst hab
      rw [hca] at hcb
      have := (X.orderEmbOfFin rfl).injective hcb
      subst this; exact irr _ hA
    exact hind a haS b hbS ((copies_adj A X tt symm a b).mpr ⟨hne, by rw [hda, hdb], by rw [hca, hcb]; exact hA⟩)
  · 
    have hfib : ∀ jc, jc < tt → cntC X e jc = (Sq.filter fun a => a.val / X.card = jc).card := by
      intro jc hjc
      unfold cntC
      refine Finset.card_bij (fun i _ => (⟨jc * X.card + i.val, by rw [hN]; exact copy_idx_lt X tt jc i hjc⟩ :
        Fin (copiesGraph A X tt).n)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha, hda, -⟩ := mk jc hjc i
        have ha' : a = ⟨jc * X.card + i.val, by rw [hN]; exact copy_idx_lt X tt jc i hjc⟩ := Fin.ext ha
        rw [← ha']
        rw [← ha, hev a] at hi
        rw [Finset.mem_filter]
        exact ⟨by by_contra hh; simp [hh] at hi, hda⟩
      · intro i _ i' _ hii
        have := congrArg Fin.val hii
        simp only at this
        exact Fin.ext (by omega)
      · intro a ha
        rw [Finset.mem_filter] at ha
        have hX : 0 < X.card := Nat.pos_of_ne_zero fun h0 => by
          have : a.val < tt * X.card := a.isLt
          rw [h0] at this; simp at this
        refine ⟨⟨a.val % X.card, Nat.mod_lt _ hX⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have e1 : jc * X.card + a.val % X.card = a.val := by
            rw [← ha.2, Nat.mul_comm]; exact Nat.div_add_mod a.val X.card
          rw [e1, hev a, if_pos ha.1]
        · apply Fin.ext
          show jc * X.card + a.val % X.card = a.val
          rw [← ha.2, Nat.mul_comm]; exact Nat.div_add_mod a.val X.card
    have hsum : Sq.card = ∑ jc ∈ Finset.range tt, (Sq.filter fun a => a.val / X.card = jc).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro a _
      simp only [Finset.coe_range, Set.mem_Iio]
      have hX : 0 < X.card := Nat.pos_of_ne_zero fun h0 => by
        have : a.val < tt * X.card := a.isLt
        rw [h0] at this; simp at this
      exact (Nat.div_lt_iff_lt_mul hX).mpr (by have : a.val < tt * X.card := a.isLt; exact this)
    have hex : ∃ jc ∈ Finset.range tt, Sq.card ≤ tt * (Sq.filter fun a => a.val / X.card = jc).card := by
      apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega))
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, ← hsum]
    obtain ⟨jc, hjc, hle⟩ := hex
    rw [Finset.mem_range] at hjc
    refine ⟨jc, hjc, ?_⟩
    rw [hfib jc hjc]
    have hle' : (Sq.card : ℝ) ≤ tt * ((Sq.filter fun a => a.val / X.card = jc).card : ℝ) := by
      exact_mod_cast hle
    calc ((copiesGraph A X tt).n : ℝ) ≤ C * f * Sq.card := hcard
      _ ≤ C * f * (tt * ((Sq.filter fun a => a.val / X.card = jc).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hle' hCf
      _ = _ := by ring
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
def RB (k : ℕ) : Ex := .add (.v 30) (.mul (.c k) (.v 29))
def FL (k r : ℕ) : Ex := .rd (.add (RB k) (.v r))
def AMe (a b : Ex) : Ex := .rd (.add (RB 0) (.add (.mul a (.v 21)) b))
def POSr (r : ℕ) : Ex := .rd (.add (RB 6) (.v r))
def ANSe (r : ℕ) : Ex := .rd (.add (.add (RB 7) (.c 1)) (.add (.v 86) (.v r)))
def THR (P : Prm) : St :=
  .seq (.asg 74 (.c ((4 : ℤ) ^ P.q))) (St.forL 75 (.c P.p) (.asg 74 (.mul (.v 74) (.v 40))))
def DEGB : St := .asg 72 (.add (.v 72) (.mul (FL 11 71) (AMe (.v 70) (.v 71))))
def PWR (P : Prm) : St :=
  .seq (.asg 73 (.c 1)) (St.forL 75 (.c P.q) (.asg 73 (.mul (.v 73) (.v 72))))
def SETX : St := .seq (.wr (.add (RB 16) (.v 70)) (.c 1)) (.asg 77 (.v 70))
def CLRX : St := .wr (.add (RB 16) (.v 70)) (.c 0)
def XTEST : St := .ite (.c 1) (FL 11 70) (.ite (.add (.v 73) (.c 1)) (.v 74) SETX CLRX) CLRX
def XB (P : Prm) : St := .seq (.wr (.add (RB 5) (.v 70)) (.c 0)) (.seq (.asg 72 (.c 0))
  (.seq (St.forL 71 (.v 21) DEGB) (.seq (PWR P) XTEST)))
def PRE (P : Prm) : St := .seq (THR P) (.seq (.asg 77 (.c 0)) (.seq (St.forL 70 (.v 21) (XB P))
  (.seq (.wr (.add (RB 5) (.v 77)) (.c 1)) (.asg 79 (.c 0)))))
def Agr (D : ℕ → Prop) (a b : ℕ → ℤ) : Prop := ∀ j, ¬ D j → b j = a j
theorem Agr.rfl' (D : ℕ → Prop) (a : ℕ → ℤ) : Agr D a a := fun _ _ => rfl
theorem Agr.upd {D : ℕ → Prop} {a b : ℕ → ℤ} (h : Agr D a b) (j : ℕ) (z : ℤ) (hj : D j) :
    Agr D a (Function.update b j z) := fun i hi => by
  rw [Function.update_of_ne (by rintro rfl; exact hi hj)]; exact h i hi
theorem Agr.trans {D D' : ℕ → Prop} {a b c : ℕ → ℤ} (h1 : Agr D a b) (h2 : Agr D' b c)
    (hD : ∀ j, D' j → D j) : Agr D a c := fun i hi => by
  rw [h2 i (fun h => hi (hD i h)), h1 i hi]
theorem Agr.mono {D D' : ℕ → Prop} {a b : ℕ → ℤ} (h : Agr D a b) (hD : ∀ j, D j → D' j) :
    Agr D' a b := fun i hi => h i (fun h => hi (hD i h))
theorem rg_k (P : Prm) (n k : ℕ) : rg P n k = rg P n 0 + k * SZ P n := by unfold rg; ring
theorem SZ_ge (P : Prm) (n : ℕ) : tP P * n + n * n + n + 4 ≤ SZ P n := by
  unfold SZ
  have : tP P * n ≤ tP P * (n * n + n + 4) := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith
theorem tP_ge (P : Prm) : 8 ≤ tP P := by
  unfold tP; have := Nat.one_le_pow P.q 4 (by norm_num); omega
theorem SZ_ge36 (P : Prm) (n : ℕ) : 36 ≤ SZ P n := by
  unfold SZ; have := tP_ge P
  have : 9 * 4 ≤ (tP P + 1) * (n * n + n + 4) := Nat.mul_le_mul (by omega) (by omega)
  omega
theorem rg0_ge81 (P : Prm) (n : ℕ) : 81 ≤ rg P n 0 := by unfold rg inBase; omega
theorem rg0_ge (P : Prm) (n : ℕ) (hn : 2 ≤ n) : 149 ≤ rg P n 0 := by
  unfold rg inBase; have : 4 ≤ n * n := by nlinarith
  omega
def BIG (P : Prm) (n STEP : ℕ) : ℕ :=
  (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4)
theorem big_lt (P : Prm) (n STEP W : ℕ) (h : WOK P n STEP W) : 2 ^ 64 * BIG P n STEP < 2 ^ W := by
  unfold WOK at h; unfold BIG; rw [← Nat.mul_assoc]; exact h
theorem big_pos (P : Prm) (n STEP : ℕ) : 1 ≤ BIG P n STEP := by
  unfold BIG; have : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by positivity)
  nlinarith
theorem wok_facts {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) :
    1 ≤ BIG P n STEP ∧ 2 ^ 64 * BIG P n STEP < 2 ^ W ∧ W ≠ 0 := by
  have h1 := big_pos P n STEP
  have h2 := big_lt P n STEP W h
  refine ⟨h1, h2, ?_⟩
  rintro rfl; simp at h2; omega
theorem natAbs_lt {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) (x : ℤ) (h0 : 0 ≤ x)
    (h1 : x ≤ 2 ^ 63 * (BIG P n STEP : ℤ)) : x.natAbs < 2 ^ W := by
  have := big_lt P n STEP W h
  have h2 : x.natAbs ≤ 2 ^ 63 * BIG P n STEP := by omega
  have : 2 ^ 63 * BIG P n STEP < 2 ^ 64 * BIG P n STEP ∨ BIG P n STEP = 0 := by
    rcases Nat.eq_zero_or_pos (BIG P n STEP) with h | h
    · right; exact h
    · left; have : (2:ℕ) ^ 63 < 2 ^ 64 := by norm_num
      exact Nat.mul_lt_mul_of_pos_right this h
  rcases this with h3 | h3
  · omega
  · rw [h3] at h2; have : 0 < 2 ^ W := Nat.two_pow_pos W; omega
theorem base_le_big (P : Prm) (n STEP : ℕ) : 4 * (tP P + 1) * (n + 1) ≤
    (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
  apply Nat.le_self_pow (by omega)
theorem pow_le_big (P : Prm) (n STEP e : ℕ) (he : e ≤ P.p + P.q + 4) :
    (4 * (tP P + 1) * (n + 1)) ^ e ≤ BIG P n STEP := by
  unfold BIG
  calc (4 * (tP P + 1) * (n + 1)) ^ e ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
        Nat.pow_le_pow_right (by positivity) he
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
theorem nbmax_le_big (P : Prm) (n STEP : ℕ) : NBmax P n STEP ≤ BIG P n STEP := by
  unfold BIG
  have : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by positivity)
  nlinarith
theorem rg_le_nbmax (P : Prm) (n STEP k : ℕ) (hk : k ≤ 21) : rg P n k ≤ NBmax P n STEP := by
  unfold NBmax; rw [rg_k P n 21, rg_k P n k]
  have := Nat.mul_le_mul_right (SZ P n) hk; omega
theorem n_le_big (P : Prm) (n STEP : ℕ) : n * n + n + 1 ≤ BIG P n STEP := by
  have := pow_le_big P n STEP 2 (by omega)
  have h4 : (n + 1) * (n + 1) ≤ (4 * (tP P + 1) * (n + 1)) ^ 2 := by
    rw [sq]; apply Nat.mul_le_mul <;> nlinarith
  nlinarith
structure Ctx0 (P : Prm) (n m : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (σ : ℕ → ℤ) :
    Prop where
  h21 : σ 21 = n
  h29 : σ 29 = SZ P n
  h30 : σ 30 = rg P n 0
  h40 : σ 40 = m
  mat : IsMat σ (rg P n 0) n A
  vs : IsSet σ (rg P n 11) n Vs
def Scr (P : Prm) (n j : ℕ) : Prop :=
  (70 ≤ j ∧ j < 102) ∨ (rg P n 5 ≤ j ∧ j < rg P n 5 + n) ∨ (rg P n 16 ≤ j ∧ j < rg P n 16 + n)
theorem Ctx0.agr {P : Prm} {n m : ℕ} {A : Fin n → Fin n → Prop} {Vs : Finset (Fin n)}
    {σs σ : ℕ → ℤ} (h : Ctx0 P n m A Vs σs) {D : ℕ → Prop} (hA : Agr D σs σ)
    (hD : ∀ j, D j → Scr P n j) (hn : 2 ≤ n) : Ctx0 P n m A Vs σ := by
  have r0 := rg0_ge P n hn
  have hS := SZ_ge P n
  have h36 := SZ_ge36 P n
  have e5 := rg_k P n 5; have e11 := rg_k P n 11; have e16 := rg_k P n 16
  have nd : ∀ j, (j < 70 ∨ (102 ≤ j ∧ j < rg P n 5) ∨ (rg P n 5 + n ≤ j ∧ j < rg P n 16)) →
      σ j = σs j := by
    intro j hj; apply hA; intro hd
    rcases hD j hd with h1 | h1 | h1 <;> omega
  have hnn : n ≤ n * n + n := by omega
  refine ⟨?_, ?_, ?_, ?_, fun i j => ?_, fun i => ?_⟩
  · rw [nd 21 (by omega)]; exact h.h21
  · rw [nd 29 (by omega)]; exact h.h29
  · rw [nd 30 (by omega)]; exact h.h30
  · rw [nd 40 (by omega)]; exact h.h40
  · have hi := i.isLt; have hj := j.isLt
    have : i.val * n + j.val < n * n := by nlinarith
    rw [nd _ (by omega)]; exact h.mat i j
  · have hi := i.isLt
    rw [nd _ (by omega)]; exact h.vs i
theorem okv {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) (x : ℕ) (hx : x ≤ BIG P n STEP) :
    ((x : ℤ)).natAbs < 2 ^ W := by
  apply natAbs_lt h _ (by positivity)
  have : (x : ℤ) ≤ BIG P n STEP := by exact_mod_cast hx
  have : (BIG P n STEP : ℤ) ≤ 2 ^ 63 * BIG P n STEP := by
    have : (0 : ℤ) ≤ BIG P n STEP := by positivity
    nlinarith
  omega
theorem thr_bd (P : Prm) (n STEP m k : ℕ) (hm : m ≤ n) (hk : k ≤ P.p + 1) :
    4 ^ P.q * m ^ k ≤ BIG P n STEP := by
  set X := 4 * (tP P + 1) * (n + 1)
  have h4 : 4 ≤ X := by have := Nat.mul_le_mul (Nat.le_refl 4) (Nat.succ_le_succ (Nat.zero_le (tP P)))
                        have : 4 * (tP P + 1) ≤ X := Nat.le_mul_of_pos_right _ (by omega)
                        omega
  have hmX : m ≤ X := by
    have : n + 1 ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  calc 4 ^ P.q * m ^ k ≤ X ^ P.q * X ^ k :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.pow_le_pow_left hmX _)
    _ = X ^ (P.q + k) := by rw [pow_add]
    _ ≤ BIG P n STEP := pow_le_big P n STEP _ (by omega)
def DTHR (j : ℕ) : Prop := j = 74 ∨ j = 75
def cTHR (P : Prm) : ℕ := 2 + forCost P.p 1 4
theorem thr_ht (P : Prm) {n m W STEP : ℕ} {A : Fin n → Fin n → Prop} {Vs : Finset (Fin n)}
    (σs : ℕ → ℤ) (hc : Ctx0 P n m A Vs σs) (hm : m ≤ n) (hw : WOK P n STEP W) :
    SHT W (THR P) (· = σs)
      (fun σ => Agr DTHR σs σ ∧ σ 74 = ((4 ^ P.q * m ^ P.p : ℕ) : ℤ)) (cTHR P) := by
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have hpb : P.p + 2 < 2 ^ W := by
    have := thr_bd P n STEP m 0 hm (by omega)
    have h2 : P.p + 2 ≤ BIG P n STEP := by
      unfold BIG
      have : P.p + 2 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
        calc P.p + 2 ≤ 2 ^ (P.p + P.q + 4) := by
              have := Nat.lt_two_pow_self (n := P.p + P.q + 4); omega
          _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _
      nlinarith
    omega
  apply SHT.seq (R := fun σ => Agr DTHR σs σ ∧ σ 74 = ((4 ^ P.q * m ^ 0 : ℕ) : ℤ))
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨by norm_num, ?_, (Agr.rfl' _ _).upd _ _ (Or.inl rfl), by simp [Ex.eval]⟩
    simp only [Ex.ok]
    have := okv hw (4 ^ P.q * m ^ 0) (thr_bd P n STEP m 0 hm (by omega))
    simpa using this
  · refine SHT.mono (SHT.forL (i := 75) (hi := .c P.p) (body := .asg 74 (.mul (.v 74) (.v 40)))
      P.p (fun k σ => Agr DTHR σs σ ∧ σ 74 = ((4 ^ P.q * m ^ k : ℕ) : ℤ))
      (by norm_num) (by simp [Ex.depth]) hpb ?_ ?_ ?_ ?_) (fun σ h => h) (fun σ h => h.1) le_rfl
    · rintro σ ⟨h1, h2⟩
      exact ⟨h1.upd _ _ (Or.inr rfl), by rw [Function.update_of_ne (by norm_num)]; exact h2⟩
    · intro j σ _ _
      refine ⟨?_, by simp [Ex.eval]⟩
      simp only [Ex.ok]; simp; omega
    · rintro j σ z ⟨h1, h2⟩
      exact ⟨h1.upd _ _ (Or.inr rfl), by rw [Function.update_of_ne (by norm_num)]; exact h2⟩
    · intro j hj
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨h1, h2⟩, h3⟩
      have h40 : σ 40 = m := by rw [h1 40 (by unfold DTHR; omega)]; exact hc.h40
      refine ⟨by norm_num, ?_, ⟨h1.upd _ _ (Or.inl rfl), ?_⟩, ?_⟩
      · simp only [Ex.ok, Ex.eval, h2, h40]
        refine ⟨by norm_num, by norm_num, ?_⟩
        have := okv hw (4 ^ P.q * m ^ (j + 1)) (thr_bd P n STEP m (j + 1) hm (by omega))
        rw [pow_succ] at this; push_cast at this ⊢; rwa [← mul_assoc] at this
      · simp only [Function.update_self, Ex.eval, h2, h40]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num)]; exact h3
section ExL
variable {P : Prm} {n STEP W : ℕ} {σ : ℕ → ℤ}
theorem eval_RB (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (k : ℕ) :
    Ex.eval σ (RB k) = ((rg P n k : ℕ) : ℤ) := by
  simp only [RB, Ex.eval, h29, h30]; rw [rg_k P n k]; push_cast; ring
theorem ok_RB (hw : WOK P n STEP W) (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (k : ℕ)
    (hk : k ≤ 21) : Ex.ok W σ (RB k) := by
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h1 := rg_le_nbmax P n STEP k hk
  have h2 := nbmax_le_big P n STEP
  have e := rg_k P n k
  have e' : ((k * SZ P n : ℕ) : ℤ) = (k : ℤ) * (SZ P n : ℤ) := by push_cast; ring
  simp only [RB, Ex.ok, Ex.eval, h29, h30]
  and_intros <;> omega
theorem eval_FL (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (k r x : ℕ) (hr : σ r = x) :
    Ex.eval σ (FL k r) = σ (rg P n k + x) := by
  simp only [FL, Ex.eval, eval_RB h29 h30, hr]; congr 1
theorem ok_FL (hw : WOK P n STEP W) (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (k r x : ℕ)
    (hk : k ≤ 21) (hr : σ r = x) (hr16 : 16 ≤ r) (hx : rg P n k + x ≤ BIG P n STEP) :
    Ex.ok W σ (FL k r) := by
  have ek := rg_k P n k
  have h81 := rg0_ge81 P n
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  simp only [FL, Ex.ok, Ex.eval, eval_RB h29 h30, hr]
  refine ⟨⟨ok_RB hw h29 h30 k hk, hr16, by omega⟩, by omega⟩
theorem eval_AMe (h21 : σ 21 = n) (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (a b : Ex)
    (x y : ℕ) (ha : Ex.eval σ a = x) (hb : Ex.eval σ b = y) :
    Ex.eval σ (AMe a b) = σ (rg P n 0 + x * n + y) := by
  simp only [AMe, Ex.eval, eval_RB h29 h30, ha, hb, h21]
  congr 1; push_cast; omega
theorem ok_AMe (hw : WOK P n STEP W) (h21 : σ 21 = n) (h29 : σ 29 = SZ P n)
    (h30 : σ 30 = rg P n 0) (a b : Ex) (x y : ℕ) (ha : Ex.eval σ a = x) (hb : Ex.eval σ b = y)
    (hoa : Ex.ok W σ a) (hob : Ex.ok W σ b) (hx : x < n) (hy : y < n) :
    Ex.ok W σ (AMe a b) := by
  have h81 := rg0_ge81 P n
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h1 := rg_le_nbmax P n STEP 1 (by omega)
  have h2 := nbmax_le_big P n STEP
  have e := rg_k P n 1
  have hS := SZ_ge P n
  have hxy : x * n + y < n * n := by nlinarith
  have hxy' : (x : ℤ) * n + y < n * n := by exact_mod_cast hxy
  simp only [AMe, Ex.ok, Ex.eval, eval_RB h29 h30, ha, hb, h21]
  refine ⟨⟨ok_RB hw h29 h30 0 (by omega), ⟨⟨hoa, by norm_num, ?_⟩, hob, ?_⟩, ?_⟩, ?_⟩
  · have : x * n ≤ n * n := Nat.mul_le_mul_right _ hx.le
    have : ((x * n : ℕ) : ℤ) = (x : ℤ) * n := by push_cast; ring
    omega
  · have : x * n ≤ n * n := Nat.mul_le_mul_right _ hx.le
    have : ((x * n : ℕ) : ℤ) = (x : ℤ) * n := by push_cast; ring
    omega
  · have : x * n ≤ n * n := Nat.mul_le_mul_right _ hx.le
    have : ((x * n : ℕ) : ℤ) = (x : ℤ) * n := by push_cast; ring
    omega
  · have : 0 ≤ (x : ℤ) * n := by positivity
    omega
theorem eval_POSr (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (r x : ℕ) (hr : σ r = x) :
    Ex.eval σ (POSr r) = σ (rg P n 6 + x) := by
  simp only [POSr, Ex.eval, eval_RB h29 h30, hr]; congr 1
theorem ok_POSr (hw : WOK P n STEP W) (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (r x : ℕ)
    (hr : σ r = x) (hr16 : 16 ≤ r) (hx : x ≤ n) : Ex.ok W σ (POSr r) := by
  have h81 := rg0_ge81 P n
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h1 := rg_le_nbmax P n STEP 7 (by omega)
  have h2 := nbmax_le_big P n STEP
  have e6 := rg_k P n 6; have e7 := rg_k P n 7
  have hS := SZ_ge P n
  simp only [POSr, Ex.ok, Ex.eval, eval_RB h29 h30, hr]
  refine ⟨⟨ok_RB hw h29 h30 6 (by omega), hr16, by omega⟩, by omega⟩
theorem eval_ANSe (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (r b x : ℕ) (h86 : σ 86 = b)
    (hr : σ r = x) :
    Ex.eval σ (ANSe r) = σ (rg P n 7 + 1 + (b + x)) := by
  simp only [ANSe, Ex.eval, eval_RB h29 h30, hr, h86]; congr 1
theorem ok_ANSe (hw : WOK P n STEP W) (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (r b x : ℕ)
    (h86 : σ 86 = b) (hr : σ r = x) (hr16 : 16 ≤ r) (hx : b + x ≤ tP P * n + n) :
    Ex.ok W σ (ANSe r) := by
  have h81 := rg0_ge81 P n
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h1 := rg_le_nbmax P n STEP 8 (by omega)
  have h2 := nbmax_le_big P n STEP
  have e7 := rg_k P n 7; have e8 := rg_k P n 8
  have hS := SZ_ge P n
  simp only [ANSe, Ex.ok, Ex.eval, eval_RB h29 h30, hr, h86]
  refine ⟨⟨⟨ok_RB hw h29 h30 7 (by omega), by simpa using hW0, by omega⟩, ⟨by norm_num, hr16, by omega⟩,
    by omega⟩, by omega⟩
end ExL
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
structure XC (P : Prm) (n m STEP W : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n))
    (σs : ℕ → ℤ) : Prop where
  c0 : Ctx0 P n m A Vs σs
  hm : m ≤ n
  hn : 2 ≤ n
  hw : WOK P n STEP W
  h74 : σs 74 = ((4 ^ P.q * m ^ P.p : ℕ) : ℤ)
def DX (P : Prm) (n j : ℕ) : Prop :=
  j = 70 ∨ j = 71 ∨ j = 72 ∨ j = 73 ∨ j = 75 ∨ j = 77 ∨
    (rg P n 5 ≤ j ∧ j < rg P n 5 + n) ∨ (rg P n 16 ≤ j ∧ j < rg P n 16 + n)
theorem DX_scr (P : Prm) (n j : ℕ) (h : DX P n j) : Scr P n j := by
  unfold DX at h; unfold Scr; omega
section XS
variable {P : Prm} {n m STEP W : ℕ} {A : Fin n → Fin n → Prop} {Vs : Finset (Fin n)}
  {σs : ℕ → ℤ}
theorem XC.ctx (hx : XC P n m STEP W A Vs σs) {σ : ℕ → ℤ} (hA : Agr (DX P n) σs σ) :
    Ctx0 P n m A Vs σ ∧ σ 74 = ((4 ^ P.q * m ^ P.p : ℕ) : ℤ) := by
  refine ⟨hx.c0.agr hA (DX_scr P n) hx.hn, ?_⟩
  rw [hA 74 (by unfold DX; have := rg0_ge81 P n; have := rg_k P n 5; have := rg_k P n 16; omega)]
  exact hx.h74
def cntD (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (i : Fin n) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun y => ∃ h : y < n, (⟨y, h⟩ : Fin n) ∈ Vs ∧ A i ⟨y, h⟩).card
theorem tn0 (a : ℕ) : ((a : ℤ)).toNat = a := Int.toNat_natCast a
theorem cntD_zero (i : Fin n) : cntD A Vs i 0 = 0 := by simp [cntD]
theorem cntD_succ (i : Fin n) (j : ℕ) (hj : j < n) :
    cntD A Vs i (j + 1) = cntD A Vs i j + if ((⟨j, hj⟩ : Fin n) ∈ Vs ∧ A i ⟨j, hj⟩) then 1 else 0 := by
  unfold cntD
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem (by simp)]
  · exact absurd (by obtain ⟨_, h⟩ := h1; exact h) h2
  · exact absurd ⟨hj, h2⟩ h1
  · rfl
theorem cntD_le (i : Fin n) (j : ℕ) : cntD A Vs i j ≤ j := by
  unfold cntD
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem cntD_n (i : Fin n) : cntD A Vs i n = degIn A Vs i := by
  unfold cntD degIn
  symm
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨y.isLt, y.isLt, hy.1, hy.2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨_, h, h1, h2⟩ := hy
    exact ⟨⟨y, h⟩, Finset.mem_filter.mpr ⟨h1, h2⟩, rfl⟩
theorem degIn_le (i : Fin n) : degIn A Vs i ≤ n := by
  rw [← cntD_n]; exact cntD_le i n
def XP (P : Prm) (n m : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (i : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  (∀ x : Fin n, x.val < i → σ (rg P n 16 + x.val) = if x ∈ Xs P A m Vs then 1 else 0) ∧
  (∀ x : Fin n, x.val < i → σ (rg P n 5 + x.val) = 0) ∧
  ((∃ x ∈ Xs P A m Vs, σ 77 = (x.val : ℤ)) ∨ ∀ x ∈ Xs P A m Vs, i ≤ x.val)
theorem XP_reg {i j : ℕ} {σ : ℕ → ℤ} (h : XP P n m A Vs i σ) (hj : j < 77) (z : ℤ) :
    XP P n m A Vs i (Function.update σ j z) := by
  have h81 := rg0_ge81 P n; have e5 := rg_k P n 5; have e16 := rg_k P n 16
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1 x hx
  · rw [Function.update_of_ne (by omega)]; exact h2 x hx
  · rw [Function.update_of_ne (by omega)]; exact h3
def Mid (P : Prm) (n m : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (σs : ℕ → ℤ)
    (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  Agr (DX P n) σs σ ∧ σ 70 = i ∧ XP P n m A Vs i σ ∧ σ (rg P n 5 + i) = 0
theorem Mid_reg {i j : ℕ} {σ : ℕ → ℤ} (h : Mid P n m A Vs σs i σ)
    (hj : j = 71 ∨ j = 72 ∨ j = 73 ∨ j = 75) (z : ℤ) :
    Mid P n m A Vs σs i (Function.update σ j z) := by
  have h81 := rg0_ge81 P n; have e5 := rg_k P n 5
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.upd _ _ (by unfold DX; omega), ?_, XP_reg h3 (by omega) z, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h2
  · rw [Function.update_of_ne (by omega)]; exact h4
theorem dok_DEGB : DEGB.dok = true := by
  simp [DEGB, St.dok, Ex.depth, FL, AMe, RB]
theorem degb_ht (hx : XC P n m STEP W A Vs σs) (i : Fin n) (j : ℕ) (hj : j < n) :
    SHT W DEGB (fun σ => (Mid P n m A Vs σs i σ ∧ σ 72 = cntD A Vs i j) ∧ σ 71 = j)
      (fun σ => (Mid P n m A Vs σs i σ ∧ σ 72 = cntD A Vs i (j + 1)) ∧ σ 71 = j) DEGB.cost := by
  apply SHT.of_wp dok_DEGB _ le_rfl
  rintro σ ⟨⟨hM, h72⟩, h71⟩
  obtain ⟨c, -⟩ := hx.ctx hM.1
  have hw := hx.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h70 := hM.2.1
  have hfl := eval_FL c.h29 c.h30 11 71 j h71
  have ham := eval_AMe c.h21 c.h29 c.h30 (.v 70) (.v 71) i j (by simp [Ex.eval, h70])
    (by simp [Ex.eval, h71])
  have hv : σ (rg P n 11 + j) = if ((⟨j, hj⟩ : Fin n) ∈ Vs) then 1 else 0 := c.vs ⟨j, hj⟩
  have ha : σ (rg P n 0 + i.val * n + j) = if A i ⟨j, hj⟩ then 1 else 0 := c.mat i ⟨j, hj⟩
  have hok1 : Ex.ok W σ (FL 11 71) := by
    apply ok_FL hw c.h29 c.h30 11 71 j (by omega) h71 (by omega)
    have := rg_le_nbmax P n STEP 12 (by omega); have := nbmax_le_big P n STEP
    have := rg_k P n 11; have := rg_k P n 12; have := SZ_ge P n; omega
  have hok2 : Ex.ok W σ (AMe (.v 70) (.v 71)) :=
    ok_AMe hw c.h21 c.h29 c.h30 _ _ i j (by simp [Ex.eval, h70]) (by simp [Ex.eval, h71])
      (by simp [Ex.ok]) (by simp [Ex.ok]) i.isLt hj
  have hcl := cntD_le (A := A) (Vs := Vs) i j
  have hnb := n_le_big P n STEP
  simp only [DEGB, wp]
  refine ⟨by norm_num, ⟨by simp [Ex.ok], ⟨hok1, hok2, ?_⟩, ?_⟩, ?_⟩
  · rw [hfl, ham, hv, ha]; split_ifs <;> simp <;> omega
  · simp only [Ex.eval, hfl, ham, hv, ha, h72]; split_ifs <;> simp <;> omega
  · refine ⟨⟨Mid_reg hM (by omega) _, ?_⟩, by rw [Function.update_of_ne (by norm_num)]; exact h71⟩
    rw [Function.update_self, cntD_succ i j hj]
    simp only [Ex.eval, hfl, ham, hv, ha, h72]
    split_ifs <;> simp_all
theorem pq_lt (hw : WOK P n STEP W) : P.p + P.q + 6 < 2 ^ W := by
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h1 := pow_le_big P n STEP (P.p + P.q + 4) le_rfl
  have h2 : P.p + P.q + 6 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
    calc P.p + P.q + 6 ≤ 2 ^ (P.p + P.q + 4) := by
          have := Nat.lt_two_pow_self (n := P.p + P.q + 4)
          have : 4 ≤ 2 ^ (P.p + P.q + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (P.p + P.q + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have e : 2 ^ (P.p + P.q + 4) = 4 * 2 ^ (P.p + P.q + 2) := by
            rw [show P.p + P.q + 4 = 2 + (P.p + P.q + 2) by omega, pow_add]; norm_num
          have := Nat.lt_two_pow_self (n := P.p + P.q + 2)
          omega
      _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _
  omega
theorem n2_lt (hw : WOK P n STEP W) : n + 2 < 2 ^ W := by
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have := n_le_big P n STEP
  have : n ≤ n * n := Nat.le_mul_self n
  omega
theorem pw_bd (P : Prm) (n STEP d k : ℕ) (hd : d ≤ n) (hk : k ≤ P.q + 1) :
    d ^ k ≤ BIG P n STEP := by
  have hdX : d ≤ 4 * (tP P + 1) * (n + 1) := by
    have : n + 1 ≤ 4 * (tP P + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  exact (Nat.pow_le_pow_left hdX k).trans (pow_le_big P n STEP k (by omega))
theorem deg_loop (hx : XC P n m STEP W A Vs σs) (i : Fin n) :
    SHT W (St.forL 71 (.v 21) DEGB) (fun σ => Mid P n m A Vs σs i σ ∧ σ 72 = 0)
      (fun σ => Mid P n m A Vs σs i σ ∧ σ 72 = (degIn A Vs i : ℤ)) (forCost n 1 DEGB.cost) := by
  refine SHT.mono (SHT.forL (i := 71) (hi := .v 21) (body := DEGB) n
    (fun j σ => Mid P n m A Vs σs i σ ∧ σ 72 = cntD A Vs i j) (by norm_num) (by simp [Ex.depth])
    (n2_lt hx.hw) ?_ ?_ ?_ ?_) (fun σ h => h) ?_ le_rfl
  · rintro σ ⟨hM, h72⟩
    exact ⟨Mid_reg hM (by omega) _, by rw [Function.update_of_ne (by norm_num), h72, cntD_zero]; rfl⟩
  · rintro j σ _ ⟨hM, _⟩
    have c := (hx.ctx hM.1).1
    exact ⟨by simp [Ex.ok], by simp [Ex.eval, c.h21]⟩
  · rintro j σ z ⟨hM, h72⟩
    exact ⟨Mid_reg hM (by omega) z, by rw [Function.update_of_ne (by norm_num)]; exact h72⟩
  · intro j hj; exact degb_ht hx i j hj
  · rintro σ ⟨⟨hM, h72⟩, _⟩; exact ⟨hM, by rw [h72, cntD_n]⟩
def cPWR (P : Prm) : ℕ := 2 + forCost P.q 1 4
theorem pwr_ht (hx : XC P n m STEP W A Vs σs) (i : ℕ) (d : ℕ) (hd : d ≤ n) :
    SHT W (PWR P) (fun σ => Mid P n m A Vs σs i σ ∧ σ 72 = d)
      (fun σ => (Mid P n m A Vs σs i σ ∧ σ 72 = d) ∧ σ 73 = ((d ^ P.q : ℕ) : ℤ)) (cPWR P) := by
  have hw := hx.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have hq := pq_lt hw
  apply SHT.seq (R := fun σ => (Mid P n m A Vs σs i σ ∧ σ 72 = d) ∧ σ 73 = ((d ^ 0 : ℕ) : ℤ))
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hM, h72⟩
    refine ⟨by norm_num, by simp [Ex.ok]; omega, ⟨Mid_reg hM (by omega) _, ?_⟩, by simp [Ex.eval]⟩
    rw [Function.update_of_ne (by norm_num)]; exact h72
  · refine SHT.mono (SHT.forL (i := 75) (hi := .c P.q) (body := .asg 73 (.mul (.v 73) (.v 72)))
      P.q (fun k σ => (Mid P n m A Vs σs i σ ∧ σ 72 = d) ∧ σ 73 = ((d ^ k : ℕ) : ℤ))
      (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_) (fun σ h => h) (fun σ h => h.1) le_rfl
    · rintro σ ⟨⟨hM, h72⟩, h73⟩
      refine ⟨⟨Mid_reg hM (by omega) _, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h72
      · rw [Function.update_of_ne (by norm_num)]; exact h73
    · intro j σ _ _
      exact ⟨by simp [Ex.ok]; omega, by simp [Ex.eval]⟩
    · rintro j σ z ⟨⟨hM, h72⟩, h73⟩
      refine ⟨⟨Mid_reg hM (by omega) _, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h72
      · rw [Function.update_of_ne (by norm_num)]; exact h73
    · intro j hj
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hM, h72⟩, h73⟩, h75⟩
      have hb := pw_bd P n STEP d (j + 1) hd (by omega)
      refine ⟨by norm_num, ?_, ⟨⟨Mid_reg hM (by omega) _, ?_⟩, ?_⟩, ?_⟩
      · simp only [Ex.ok, Ex.eval, h72, h73]
        refine ⟨by norm_num, by norm_num, ?_⟩
        have : ((d ^ j : ℕ) : ℤ) * (d : ℤ) = ((d ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [this]; omega
      · rw [Function.update_of_ne (by norm_num)]; exact h72
      · simp only [Function.update_self, Ex.eval, h72, h73]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num)]; exact h75
def XI (P : Prm) (n m : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n)) (σs : ℕ → ℤ)
    (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  Agr (DX P n) σs σ ∧ XP P n m A Vs i σ
theorem dok_SETX : SETX.dok = true := by simp [SETX, St.dok, Ex.depth, RB]
theorem dok_CLRX : CLRX.dok = true := by simp [CLRX, St.dok, Ex.depth, RB]
theorem dok_XTEST : XTEST.dok = true := by
  simp [XTEST, SETX, CLRX, St.dok, Ex.depth, RB, FL]
theorem dok_W1 : (St.wr (.add (RB 5) (.v 70)) (.c 0)).dok = true := by simp [St.dok, Ex.depth, RB]
theorem xtest_ht (hx : XC P n m STEP W A Vs σs) (i : Fin n) :
    SHT W XTEST (fun σ => (Mid P n m A Vs σs i σ ∧ σ 72 = (degIn A Vs i : ℤ)) ∧
        σ 73 = ((degIn A Vs i ^ P.q : ℕ) : ℤ))
      (fun σ => XI P n m A Vs σs (i + 1) σ ∧ σ 70 = i) XTEST.cost := by
  apply SHT.of_wp dok_XTEST _ le_rfl
  rintro σ ⟨⟨⟨hA, h70, ⟨hp1, hp2, hp3⟩, h5⟩, h72⟩, h73⟩
  obtain ⟨c, h74⟩ := hx.ctx hA
  have hw := hx.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5; have e11 := rg_k P n 11; have e16 := rg_k P n 16; have e17 := rg_k P n 17
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hnb := rg_le_nbmax P n STEP 17 (by omega); have hbb := nbmax_le_big P n STEP
  have hi := i.isLt
  have hfl := eval_FL c.h29 c.h30 11 70 i h70
  have hv : σ (rg P n 11 + i) = if i ∈ Vs then 1 else 0 := c.vs i
  have hdq := pw_bd P n STEP (degIn A Vs i) P.q (degIn_le i) (by omega)
  have hthr := thr_bd P n STEP m P.p hx.hm (by omega)
  have ea : Ex.eval σ (.add (RB 16) (.v 70)) = ((rg P n 16 + i : ℕ) : ℤ) := by
    simp only [Ex.eval, eval_RB c.h29 c.h30, h70]; push_cast; ring
  have oka : Ex.ok W σ (.add (RB 16) (.v 70)) := by
    simp only [Ex.ok, Ex.eval, eval_RB c.h29 c.h30, h70]
    exact ⟨ok_RB hw c.h29 c.h30 16 (by omega), by norm_num, by omega⟩
  have hDX : DX P n (rg P n 16 + i) := by unfold DX; omega
  have xp_clr : i ∉ Xs P A m Vs → XI P n m A Vs σs (i + 1)
      (Function.update σ (rg P n 16 + i) 0) ∧ Function.update σ (rg P n 16 + i) 0 70 = i := by
    intro hX
    refine ⟨⟨hA.upd _ _ hDX, fun x hx' => ?_, fun x hx' => ?_, ?_⟩, ?_⟩
    · by_cases hxi : x.val = i.val
      · have : x = i := Fin.ext hxi
        subst this; rw [Function.update_self, if_neg hX]
      · rw [Function.update_of_ne (by omega)]; exact hp1 x (by omega)
    · rw [Function.update_of_ne (by omega)]
      by_cases hxi : x.val = i.val
      · rw [hxi]; exact h5
      · exact hp2 x (by omega)
    · rw [Function.update_of_ne (by omega)]
      rcases hp3 with h | h
      · exact Or.inl h
      · refine Or.inr fun x hx' => ?_
        have := h x hx'
        have : x.val ≠ i.val := fun e => hX (by rw [show i = x from Fin.ext e.symm]; exact hx')
        omega
    · rw [Function.update_of_ne (by omega)]; exact h70
  have xp_set : i ∈ Xs P A m Vs → XI P n m A Vs σs (i + 1)
      (Function.update (Function.update σ (rg P n 16 + i) 1) 77 i) ∧
      Function.update (Function.update σ (rg P n 16 + i) 1) 77 i 70 = i := by
    intro hX
    refine ⟨⟨(hA.upd _ _ hDX).upd _ _ (by unfold DX; omega), fun x hx' => ?_, fun x hx' => ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]
      by_cases hxi : x.val = i.val
      · have : x = i := Fin.ext hxi
        subst this; rw [Function.update_self, if_pos hX]
      · rw [Function.update_of_ne (by omega)]; exact hp1 x (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hxi : x.val = i.val
      · rw [hxi]; exact h5
      · exact hp2 x (by omega)
    · exact Or.inl ⟨i, hX, by rw [Function.update_self]⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h70
  simp only [XTEST, SETX, CLRX, wp]
  refine ⟨by simp [Ex.ok, hW0], ok_FL hw c.h29 c.h30 11 70 i (by omega) h70 (by omega) (by omega),
    fun hle => ?_, fun hle => ?_⟩
  · 
    rw [hfl, hv] at hle
    have hiV : i ∈ Vs := by by_contra hh; simp [hh, Ex.eval] at hle
    have ok73 : Ex.ok W σ (.add (.v 73) (.c 1)) := by
      simp only [Ex.ok, Ex.eval, h73]
      refine ⟨by norm_num, by simp [hW0], ?_⟩
      omega
    refine ⟨ok73, by simp [Ex.ok], fun hle2 => ?_, fun hle2 => ?_⟩
    · simp only [Ex.eval, h73, h74] at hle2
      have hX : i ∈ Xs P A m Vs := Finset.mem_filter.mpr ⟨hiV, by omega⟩
      refine ⟨oka, by simp [Ex.ok, hW0], by rw [ea]; omega, by norm_num, by simp [Ex.ok], ?_⟩
      rw [ea, tn0]; have := xp_set hX; simp only [Ex.eval]
      rw [Function.update_of_ne (show (70:ℕ) ≠ rg P n 16 + i by omega), h70]; exact this
    · simp only [Ex.eval, h73, h74] at hle2
      have hX : i ∉ Xs P A m Vs := fun h => by
        have := (Finset.mem_filter.mp h).2; omega
      refine ⟨oka, by simp [Ex.ok, hW0], by rw [ea]; omega, ?_⟩
      rw [ea, tn0]; exact xp_clr hX
  · have hX : i ∉ Xs P A m Vs := fun h => by
      have hiV := (Finset.mem_filter.mp h).1
      rw [hfl, hv, if_pos hiV] at hle; exact hle (by simp [Ex.eval])
    refine ⟨oka, by simp [Ex.ok, hW0], by rw [ea]; omega, ?_⟩
    rw [ea, tn0]; exact xp_clr hX
def cXB (P : Prm) (n : ℕ) : ℕ :=
  (St.wr (.add (RB 5) (.v 70)) (.c 0)).cost + (((Ex.c 0).size + 1) +
    (forCost n 1 DEGB.cost + (cPWR P + XTEST.cost)))
theorem xb_ht (hx : XC P n m STEP W A Vs σs) (i : ℕ) (hi : i < n) :
    SHT W (XB P) (fun σ => XI P n m A Vs σs i σ ∧ σ 70 = i)
      (fun σ => XI P n m A Vs σs (i + 1) σ ∧ σ 70 = i) (cXB P n) := by
  have hw := hx.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5; have e6 := rg_k P n 6; have e16 := rg_k P n 16
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hnb := rg_le_nbmax P n STEP 6 (by omega); have hbb := nbmax_le_big P n STEP
  apply SHT.seq (R := fun σ => Mid P n m A Vs σs i σ)
  · apply SHT.of_wp dok_W1 _ le_rfl
    rintro σ ⟨⟨hA, hp1, hp2, hp3⟩, h70⟩
    obtain ⟨c, -⟩ := hx.ctx hA
    have ea : Ex.eval σ (.add (RB 5) (.v 70)) = ((rg P n 5 + i : ℕ) : ℤ) := by
      simp only [Ex.eval, eval_RB c.h29 c.h30, h70]; push_cast; ring
    simp only [wp]
    refine ⟨?_, by simp [Ex.ok], by rw [ea]; omega, ?_⟩
    · simp only [Ex.ok, Ex.eval, eval_RB c.h29 c.h30, h70]
      exact ⟨ok_RB hw c.h29 c.h30 5 (by omega), by norm_num, by omega⟩
    · rw [ea, tn0]
      refine ⟨hA.upd _ _ (by unfold DX; omega), by rw [Function.update_of_ne (by omega)]; exact h70,
        ⟨fun x hx' => ?_, fun x hx' => ?_, ?_⟩, by rw [Function.update_self]; rfl⟩
      · rw [Function.update_of_ne (by omega)]; exact hp1 x hx'
      · rw [Function.update_of_ne (by omega)]; exact hp2 x hx'
      · rw [Function.update_of_ne (by omega)]; exact hp3
  · apply SHT.seq (R := fun σ => Mid P n m A Vs σs i σ ∧ σ 72 = 0)
    · apply SHT.asg (by simp [Ex.depth])
      intro σ hM
      exact ⟨by norm_num, by simp [Ex.ok], Mid_reg hM (by omega) _, by simp [Ex.eval]⟩
    · apply SHT.seq (deg_loop hx ⟨i, hi⟩)
      apply SHT.seq (pwr_ht hx i _ (degIn_le (A := A) (Vs := Vs) ⟨i, hi⟩))
      exact xtest_ht hx ⟨i, hi⟩
theorem xloop_ht (hx : XC P n m STEP W A Vs σs) :
    SHT W (St.forL 70 (.v 21) (XB P)) (fun σ => Agr (DX P n) σs σ)
      (fun σ => XI P n m A Vs σs n σ ∧ σ 70 = n) (forCost n 1 (cXB P n)) := by
  apply SHT.forL n (XI P n m A Vs σs) (by norm_num) (by simp [Ex.depth]) (n2_lt hx.hw)
  · intro σ hA
    refine ⟨hA.upd _ _ (by unfold DX; omega), fun x hx' => absurd hx' (by omega),
      fun x hx' => absurd hx' (by omega), Or.inr fun x _ => Nat.zero_le _⟩
  · rintro j σ _ ⟨hA, _⟩
    have c := (hx.ctx hA).1
    exact ⟨by simp [Ex.ok], by simp [Ex.eval, c.h21]⟩
  · rintro j σ z ⟨hA, hp⟩
    exact ⟨hA.upd _ _ (by unfold DX; omega), XP_reg hp (by omega) z⟩
  · intro j hj; exact xb_ht hx j hj
def DPRE (P : Prm) (n j : ℕ) : Prop := DTHR j ∨ DX P n j ∨ j = 79
theorem DPRE_scr (P : Prm) (n j : ℕ) (h : DPRE P n j) : Scr P n j := by
  unfold DPRE DTHR at h; rcases h with h | h | h
  · unfold Scr; omega
  · exact DX_scr P n j h
  · unfold Scr; omega
def TAIL : St := .seq (.wr (.add (RB 5) (.v 77)) (.c 1)) (.asg 79 (.c 0))
theorem dok_TAIL : TAIL.dok = true := by simp [TAIL, St.dok, Ex.depth, RB]
def cPRE (P : Prm) (n : ℕ) : ℕ :=
  cTHR P + (((Ex.c 0).size + 1) + (forCost n 1 (cXB P n) + TAIL.cost))
theorem SHT_of_forall {s : St} {Pr Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σa, Pr σa → SHT W s (· = σa) Q T) : SHT W s Pr Q T :=
  fun σ hσ => h σ hσ σ rfl
def PREpost (P : Prm) (n m : ℕ) (A : Fin n → Fin n → Prop) (Vs : Finset (Fin n))
    (σ0 σ : ℕ → ℤ) : Prop :=
  Agr (DPRE P n) σ0 σ ∧ IsSet σ (rg P n 16) n (Xs P A m Vs) ∧
    (∃ x0 ∈ Xs P A m Vs, IsSet σ (rg P n 5) n {x0}) ∧ σ 79 = 0
theorem pre_ht (σ0 : ℕ → ℤ) (c : Ctx0 P n m A Vs σ0) (hm : m ≤ n) (hn : 2 ≤ n)
    (hw : WOK P n STEP W) (hXne : (Xs P A m Vs).Nonempty) :
    SHT W (PRE P) (· = σ0) (PREpost P n m A Vs σ0) (cPRE P n) := by
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5; have e6 := rg_k P n 6; have e16 := rg_k P n 16
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hnb := rg_le_nbmax P n STEP 6 (by omega); have hbb := nbmax_le_big P n STEP
  apply SHT.seq (thr_ht P σ0 c hm hw)
  apply SHT_of_forall
  rintro σa ⟨hAa, h74⟩
  set σ1 := Function.update σa 77 0 with hσ1
  have hA1 : Agr (fun j => DTHR j ∨ j = 77) σ0 σ1 :=
    (hAa.mono (fun j h => Or.inl h)).upd _ _ (Or.inr rfl)
  have c1 : Ctx0 P n m A Vs σ1 := c.agr hA1 (fun j h => by unfold DTHR at h; unfold Scr; omega) hn
  have hx : XC P n m STEP W A Vs σ1 :=
    ⟨c1, hm, hn, hw, by rw [hσ1, Function.update_of_ne (by norm_num)]; exact h74⟩
  apply SHT.seq (R := fun σ => σ = σ1)
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, by simp [Ex.ok], by simp [Ex.eval, hσ1]⟩
  apply SHT.seq (SHT.mono (xloop_ht hx) (fun σ h => by rw [h]; exact Agr.rfl' _ _)
    (fun σ h => h) le_rfl)
  apply SHT.of_wp dok_TAIL _ le_rfl
  rintro σ ⟨⟨hA, hp1, hp2, hp3⟩, h70⟩
  obtain ⟨cσ, -⟩ := hx.ctx hA
  obtain ⟨x0, hx0, h77⟩ : ∃ x0 ∈ Xs P A m Vs, σ 77 = (x0.val : ℤ) := by
    rcases hp3 with h | h
    · exact h
    · obtain ⟨x, hx'⟩ := hXne; exact absurd (h x hx') (by have := x.isLt; omega)
  have ea : Ex.eval σ (.add (RB 5) (.v 77)) = ((rg P n 5 + x0 : ℕ) : ℤ) := by
    simp only [Ex.eval, eval_RB cσ.h29 cσ.h30, h77]; push_cast; ring
  have hx0n := x0.isLt
  simp only [TAIL, wp]
  refine ⟨?_, by simp [Ex.ok, hW0], by rw [ea]; omega, by norm_num, by simp [Ex.ok], ?_⟩
  · simp only [Ex.ok, Ex.eval, eval_RB cσ.h29 cσ.h30, h77]
    exact ⟨ok_RB hw cσ.h29 cσ.h30 5 (by omega), by norm_num, by omega⟩
  rw [ea, tn0]
  refine ⟨?_, fun x => ?_, ⟨x0, hx0, fun x => ?_⟩, by simp [Ex.eval]⟩
  · have h1 : Agr (DPRE P n) σ0 σ := (hA1.mono (fun j h => by
        unfold DPRE; rcases h with h | h
        · exact Or.inl h
        · right; left; unfold DX; omega)).trans hA (fun j h => by unfold DPRE; exact Or.inr (Or.inl h))
    exact (h1.upd _ _ (by unfold DPRE; right; left; unfold DX; omega)).upd _ _ (by unfold DPRE; omega)
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hp1 x x.isLt
  · rw [Function.update_of_ne (by omega)]
    by_cases hxx : x = x0
    · subst hxx; rw [Function.update_self]; simp [Ex.eval]
    · rw [Function.update_of_ne (fun e => hxx (Fin.ext (by omega))), hp2 x x.isLt]
      simp [hxx]
end XS
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
def INV0 : St := .asg 78 (.c 0)
def JB : St := .ite (.c 1) (ANSe 83) (.ite (.c 1) (AMe (POSr 82) (POSr 83)) INV0 .skip) .skip
def IB : St := .seq (.asg 84 (ANSe 82))
  (.ite (.c 0) (.v 84)
    (.ite (.v 84) (.c 1)
      (.seq (.asg 81 (.add (.v 81) (.v 84))) (.ite (.c 1) (.v 84) (St.forL 83 (.v 85) JB) .skip))
      INV0)
    INV0)
def UB : St := .wr (.add (RB 5) (POSr 82)) (ANSe 82)
def UPD : St := .seq (.asg 79 (.v 81)) (St.forL 82 (.v 85) UB)
def CHK : St := .ite (.c 1) (.v 78) (.ite (.add (.v 79) (.c 1)) (.v 81) UPD .skip) .skip
def CB : St := .seq (.asg 78 (.c 1)) (.seq (.asg 81 (.c 0)) (.seq (.asg 86 (.mul (.v 80) (.v 85)))
  (.seq (St.forL 82 (.v 85) IB) CHK)))
def VALID (P : Prm) : St := .seq (.asg 85 (.v 103)) (St.forL 80 (.c (tP P)) CB)
structure VC (P : Prm) (n STEP W : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (σc : ℕ → ℤ) : Prop where
  hn : 2 ≤ n
  hw : WOK P n STEP W
  h21 : σc 21 = n
  h29 : σc 29 = SZ P n
  h30 : σc 30 = rg P n 0
  mat : IsMat σc (rg P n 0) n A
  irr : ∀ i, ¬ A i i
  h103 : σc 103 = X.card
  pos : ∀ a : Fin X.card, σc (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
def DV (P : Prm) (n j : ℕ) : Prop :=
  (78 ≤ j ∧ j ≤ 86) ∨ (rg P n 5 ≤ j ∧ j < rg P n 5 + n)
def eV (P : Prm) (n : ℕ) (σc : ℕ → ℤ) (a : ℕ) : ℤ := σc (rg P n 7 + 1 + a)
abbrev oe {n : ℕ} (X : Finset (Fin n)) (i : Fin X.card) : Fin n := X.orderEmbOfFin rfl i
section VS
variable {P : Prm} {n STEP W : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
  {σc : ℕ → ℤ}
theorem VC.ctx (hv : VC P n STEP W A X σc) {σ : ℕ → ℤ} (hA : Agr (DV P n) σc σ) :
    σ 21 = n ∧ σ 29 = SZ P n ∧ σ 30 = rg P n 0 ∧ IsMat σ (rg P n 0) n A ∧
      (∀ a : Fin X.card, σ (rg P n 6 + a.val) = ((oe X a : Fin n) : ℕ)) ∧
      (∀ a, a ≤ tP P * n + n → σ (rg P n 7 + 1 + a) = eV P n σc a) := by
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5; have e6 := rg_k P n 6; have e7 := rg_k P n 7
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have nd : ∀ j, (j < 78 ∨ (86 < j ∧ j < rg P n 5) ∨ rg P n 5 + n ≤ j) → σ j = σc j := by
    intro j hj; apply hA; unfold DV; omega
  refine ⟨by rw [nd 21 (by omega)]; exact hv.h21, by rw [nd 29 (by omega)]; exact hv.h29,
    by rw [nd 30 (by omega)]; exact hv.h30, fun i j => ?_, fun a => ?_, fun a ha => ?_⟩
  · have hi := i.isLt; have hj := j.isLt
    have : i.val * n + j.val < n * n := by nlinarith
    have := rg0_ge P n hv.hn
    rw [nd _ (by omega)]
    exact hv.mat i j
  · have := a.isLt; have := X.card_le_univ; simp at this
    rw [nd _ (by omega)]; exact hv.pos a
  · unfold eV; rw [nd _ (by omega)]
theorem DV_78 : DV P n 78 := by unfold DV; omega
theorem DV_83 : DV P n 83 := by unfold DV; omega
theorem jb_ht (hv : VC P n STEP W A X σc) (b : ℕ) (ii i' : Fin X.card) (hb : b + X.card ≤ tP P * n)
    (σ : ℕ → ℤ) (hA : Agr (DV P n) σc σ) (h86 : σ 86 = b) (h82 : σ 82 = ii) (h83 : σ 83 = i') :
    SHT W JB (· = σ) (fun σ' => σ' = if (1 ≤ eV P n σc (b + i') ∧ A (oe X ii) (oe X i'))
      then Function.update σ 78 0 else σ) JB.cost := by
  apply SHT.of_wp (by simp [JB, INV0, St.dok, Ex.depth, ANSe, AMe, POSr, RB]) _ le_rfl
  rintro σ' rfl
  obtain ⟨h21, h29, h30, hmat, hpos, he⟩ := hv.ctx hA
  have hw := hv.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hii := ii.isLt; have hi' := i'.isLt
  have hans := eval_ANSe h29 h30 83 b i' h86 h83
  have okans := ok_ANSe hw h29 h30 83 b i' h86 h83 (by norm_num) (by omega)
  have hp1 := eval_POSr h29 h30 82 ii h82
  have hp2 := eval_POSr h29 h30 83 i' h83
  rw [hpos] at hp1 hp2
  have hamv := eval_AMe h21 h29 h30 (POSr 82) (POSr 83) _ _ hp1 hp2
  have okam := ok_AMe hw h21 h29 h30 (POSr 82) (POSr 83) _ _ hp1 hp2
    (ok_POSr hw h29 h30 82 ii h82 (by norm_num) (by omega))
    (ok_POSr hw h29 h30 83 i' h83 (by norm_num) (by omega)) (oe X ii).isLt (oe X i').isLt
  rw [hmat] at hamv
  rw [he _ (by nlinarith)] at hans
  simp only [JB, INV0, wp]
  refine ⟨by simp [Ex.ok, hW0], okans, fun h1 => ⟨by simp [Ex.ok, hW0], okam, fun h2 => ?_, fun h2 => ?_⟩,
    fun h1 => ?_⟩
  · rw [hamv] at h2
    have hA' : A (oe X ii) (oe X i') := by by_contra hh; simp [hh] at h2; simp [Ex.eval] at h2
    rw [hans] at h1
    simp only [Ex.eval] at h1
    refine ⟨by norm_num, by simp [Ex.ok], ?_⟩
    rw [if_pos ⟨h1, hA'⟩]; simp [Ex.eval]
  · rw [hamv] at h2
    have hA' : ¬ A (oe X ii) (oe X i') := by intro hh; simp [hh, Ex.eval] at h2
    rw [if_neg (fun h => hA' h.2)]
  · rw [hans] at h1
    simp only [Ex.eval] at h1
    rw [if_neg (fun h => h1 h.1)]
def badJ (P : Prm) (n : ℕ) (σc : ℕ → ℤ) (X : Finset (Fin n)) (A : Fin n → Fin n → Prop) (b : ℕ)
    (ii i' : Fin X.card) : Prop :=
  1 ≤ eV P n σc (b + i') ∧ A (oe X ii) (oe X i')
theorem jloop_ht (hv : VC P n STEP W A X σc) (b : ℕ) (ii : Fin X.card) (hb : b + X.card ≤ tP P * n)
    (σs : ℕ → ℤ) (hA : Agr (DV P n) σc σs) (h86 : σs 86 = b) (h82 : σs 82 = ii)
    (h85 : σs 85 = X.card) (h78 : σs 78 = 0 ∨ σs 78 = 1) :
    SHT W (St.forL 83 (.v 85) JB) (· = σs)
      (fun σ => Agr (fun j => j = 78 ∨ j = 83) σs σ ∧
        (σ 78 = 1 ↔ (σs 78 = 1 ∧ ∀ i' : Fin X.card, ¬ badJ P n σc X A b ii i')) ∧
        (σ 78 = 0 ∨ σ 78 = 1)) (forCost X.card 1 JB.cost) := by
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hN : X.card + 2 < 2 ^ W := by have := n2_lt hv.hw; omega
  refine SHT.mono (SHT.forL (i := 83) (hi := .v 85) (body := JB) X.card
    (fun k σ => Agr (fun j => j = 78 ∨ j = 83) σs σ ∧
      (σ 78 = 1 ↔ (σs 78 = 1 ∧ ∀ i' : Fin X.card, i'.val < k → ¬ badJ P n σc X A b ii i')) ∧
      (σ 78 = 0 ∨ σ 78 = 1)) (by norm_num) (by simp [Ex.depth]) hN ?_ ?_ ?_ ?_)
    (fun σ h => h) ?_ le_rfl
  · rintro σ rfl
    refine ⟨(Agr.rfl' _ _).upd _ _ (Or.inr rfl), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]
      exact ⟨fun h => ⟨h, fun i' hi' => absurd hi' (by omega)⟩, fun h => h.1⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h78
  · rintro j σ _ ⟨hA', _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hA' 85 (by omega), h85]
  · rintro j σ z ⟨hA', h1, h2⟩
    refine ⟨hA'.upd _ _ (Or.inr rfl), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h1
    · rw [Function.update_of_ne (by norm_num)]; exact h2
  · intro k hk
    apply SHT_of_forall
    rintro σ ⟨⟨hA', h1, h2⟩, h83⟩
    have hAc : Agr (DV P n) σc σ := hA.trans hA' (fun j h => by unfold DV; omega)
    refine SHT.mono (jb_ht hv b ii ⟨k, hk⟩ hb σ hAc (by rw [hA' 86 (by omega)]; exact h86)
      (by rw [hA' 82 (by omega)]; exact h82) h83) (fun _ h => h) ?_ le_rfl
    intro σ' hσ'
    by_cases hc : 1 ≤ eV P n σc (b + k) ∧ A (oe X ii) (oe X ⟨k, hk⟩)
    · rw [if_pos hc] at hσ'; subst hσ'
      refine ⟨⟨hA'.upd _ _ (Or.inl rfl), ?_, ?_⟩, ?_⟩
      · rw [Function.update_self]
        refine ⟨fun h => absurd h (by norm_num), fun ⟨_, h⟩ => absurd hc (h ⟨k, hk⟩ (by simp))⟩
      · rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by norm_num)]; exact h83
    · rw [if_neg hc] at hσ'; subst hσ'
      refine ⟨⟨hA', ?_, h2⟩, h83⟩
      rw [h1]
      constructor
      · rintro ⟨h0, h⟩
        refine ⟨h0, fun i' hi' => ?_⟩
        by_cases e : i'.val = k
        · have : i' = ⟨k, hk⟩ := Fin.ext e
          subst this; exact hc
        · exact h i' (by omega)
      · rintro ⟨h0, h⟩; exact ⟨h0, fun i' hi' => h i' (by omega)⟩
  · rintro σ ⟨⟨hA', h1, h2⟩, _⟩
    refine ⟨hA', ?_, h2⟩
    rw [h1]
    exact ⟨fun ⟨h0, h⟩ => ⟨h0, fun i' => h i' i'.isLt⟩, fun ⟨h0, h⟩ => ⟨h0, fun i' _ => h i'⟩⟩
def okE (P : Prm) (n : ℕ) (σc : ℕ → ℤ) (X : Finset (Fin n)) (A : Fin n → Fin n → Prop) (b : ℕ)
    (ii : Fin X.card) : Prop :=
  (0 ≤ eV P n σc (b + ii) ∧ eV P n σc (b + ii) ≤ 1) ∧
    (1 ≤ eV P n σc (b + ii) → ∀ i' : Fin X.card, ¬ badJ P n σc X A b ii i')
def cIn (k : ℕ) : ℕ := (Ex.c 1).size + (Ex.v 84).size + (forCost k 1 JB.cost + 0 + 2)
def cS (k : ℕ) : ℕ := ((Ex.add (.v 81) (.v 84)).size + 1) + cIn k
def cM (k : ℕ) : ℕ := (Ex.v 84).size + (Ex.c 1).size + (cS k + ((Ex.c 0).size + 1) + 2)
def cIB (k : ℕ) : ℕ :=
  ((ANSe 82).size + 1) + ((Ex.c 0).size + (Ex.v 84).size + (cM k + ((Ex.c 0).size + 1) + 2))
theorem ib_ht (hv : VC P n STEP W A X σc) (b : ℕ) (ii : Fin X.card) (hb : b + X.card ≤ tP P * n)
    (σs : ℕ → ℤ) (hA : Agr (DV P n) σc σs) (h86 : σs 86 = b) (h82 : σs 82 = ii)
    (h85 : σs 85 = X.card) (h78 : σs 78 = 0 ∨ σs 78 = 1) (cnt : ℕ) (h81 : σs 81 = cnt)
    (hcnt : cnt ≤ n) :
    SHT W IB (· = σs)
      (fun σ => Agr (fun j => j = 78 ∨ j = 81 ∨ j = 83 ∨ j = 84) σs σ ∧
        σ 81 = ((cnt + if eV P n σc (b + ii) = 1 then 1 else 0 : ℕ) : ℤ) ∧
        (σ 78 = 1 ↔ (σs 78 = 1 ∧ okE P n σc X A b ii)) ∧ (σ 78 = 0 ∨ σ 78 = 1)) (cIB X.card) := by
  obtain ⟨h21, h29, h30, hmat, hpos, he⟩ := hv.ctx hA
  have hw := hv.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hii := ii.isLt
  have hnb := n_le_big P n STEP
  set v := eV P n σc (b + ii) with hvdef
  have hans := eval_ANSe h29 h30 82 b ii h86 h82
  rw [he _ (by nlinarith)] at hans
  have okans := ok_ANSe hw h29 h30 82 b ii h86 h82 (by norm_num) (by omega)
  set σ1 := Function.update σs 84 v with hσ1
  have h1_84 : σ1 84 = v := by rw [hσ1, Function.update_self]
  have hA1 : Agr (fun j => j = 78 ∨ j = 81 ∨ j = 83 ∨ j = 84) σs σ1 :=
    (Agr.rfl' _ _).upd _ _ (by omega)
  apply SHT.seq (T1 := (ANSe 82).size + 1) (R := fun σ => σ = σ1)
  · apply SHT.asg (by simp [ANSe, RB, Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, okans, by rw [hans]⟩
  apply SHT.ite (T1 := cM X.card) (T2 := (Ex.c 0).size + 1) (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ h => by subst h; simp [Ex.ok])
  · 
    apply SHT.ite (T1 := cS X.card) (T2 := (Ex.c 0).size + 1) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ h => by rcases h with ⟨h, _⟩; subst h; simp [Ex.ok, hW0])
    · 
      apply SHT_of_forall
      rintro σ ⟨⟨rfl, hv0⟩, hv1⟩
      simp only [Ex.eval, h1_84] at hv0 hv1
      set σ2 := Function.update σ1 81 ((cnt : ℤ) + v) with hσ2
      have hA2 : Agr (fun j => j = 78 ∨ j = 81 ∨ j = 83 ∨ j = 84) σs σ2 := hA1.upd _ _ (by omega)
      have h2_81 : σ2 81 = ((cnt + if v = 1 then 1 else 0 : ℕ) : ℤ) := by
        rw [hσ2, Function.update_self]
        rcases (show v = 0 ∨ v = 1 by omega) with e | e <;> simp [e]
      apply SHT.seq (T1 := (Ex.add (.v 81) (.v 84)).size + 1) (T2 := cIn X.card) (R := fun σ => σ = σ2)
      · apply SHT.asg (by simp [Ex.depth])
        rintro σ rfl
        refine ⟨by norm_num, ?_, by simp [Ex.eval, hσ2, h1_84, hσ1, Function.update_of_ne, h81]⟩
        simp only [Ex.ok, Ex.eval, h1_84]
        refine ⟨by norm_num, by norm_num, ?_⟩
        rw [hσ1, Function.update_of_ne (by norm_num), h81]; omega
      apply SHT.ite (T1 := forCost X.card 1 JB.cost) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
        (fun σ h => by subst h; simp [Ex.ok, hW0])
      · 
        apply SHT_of_forall
        rintro σ ⟨rfl, hv2⟩
        simp only [Ex.eval] at hv2
        rw [hσ2, Function.update_of_ne (by norm_num), h1_84] at hv2
        have hAc : Agr (DV P n) σc σ2 := hA.trans hA2 (fun j h => by beta_reduce at h; unfold DV; omega)
        have g78 : σ2 78 = σs 78 := by
          rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num)]
        have g : ∀ j, j = 86 ∨ j = 82 ∨ j = 85 → σ2 j = σs j := fun j hj =>
          hA2 j (by beta_reduce; omega)
        refine SHT.mono (jloop_ht hv b ii hb σ2 hAc (by rw [g 86 (by omega)]; exact h86)
          (by rw [g 82 (by omega)]; exact h82) (by rw [g 85 (by omega)]; exact h85)
          (by rw [g78]; exact h78)) (fun _ h => h) ?_ le_rfl
        rintro σ ⟨hA3, h3, h4⟩
        refine ⟨hA2.trans hA3 (fun j h => by beta_reduce at h ⊢; omega), ?_, ?_, h4⟩
        · rw [hA3 81 (by beta_reduce; omega), h2_81]
        · rw [h3, g78]
          constructor
          · rintro ⟨h0, h⟩; exact ⟨h0, ⟨hv0, hv1⟩, fun _ => h⟩
          · rintro ⟨h0, _, h⟩; exact ⟨h0, h (by omega)⟩
      · 
        apply SHT.mono (SHT.skip _) (fun σ h => h)
        · rintro σ ⟨rfl, hv2⟩
          simp only [Ex.eval] at hv2
          rw [hσ2, Function.update_of_ne (by norm_num), h1_84] at hv2
          refine ⟨hA2, h2_81, ?_, ?_⟩
          · rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num)]
            exact ⟨fun h => ⟨h, ⟨hv0, hv1⟩, fun h' => absurd h' (by omega)⟩, fun h => h.1⟩
          · rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num)]
            exact h78
        · omega
    · 
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨rfl, hv0⟩, hv1⟩
      simp only [Ex.eval, h1_84] at hv0 hv1
      refine ⟨by norm_num, by simp [Ex.ok], hA1.upd _ _ (by omega), ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num), h81,
          if_neg (by omega)]; simp
      · rw [Function.update_self]
        exact ⟨fun h => absurd h (by simp [Ex.eval]), fun ⟨_, ⟨_, h⟩, _⟩ => absurd h (by omega)⟩
      · rw [Function.update_self]; simp [Ex.eval]
  · 
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨rfl, hv0⟩
    simp only [Ex.eval, h1_84] at hv0
    refine ⟨by norm_num, by simp [Ex.ok], hA1.upd _ _ (by omega), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num), h81,
        if_neg (by omega)]; simp
    · rw [Function.update_self]
      exact ⟨fun h => absurd h (by simp [Ex.eval]), fun ⟨_, ⟨h, _⟩, _⟩ => absurd h (by omega)⟩
    · rw [Function.update_self]; simp [Ex.eval]
end VS
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
theorem forCost_mono' {N N' S S' T T' : ℕ} (h1 : N ≤ N') (h2 : S ≤ S') (h3 : T ≤ T') :
    forCost N S T ≤ forCost N' S' T' := by
  unfold forCost
  have : N * (T + 4 + (1 + (S + 2)) + 2) ≤ N' * (T' + 4 + (1 + (S' + 2)) + 2) :=
    Nat.mul_le_mul h1 (by omega)
  omega
def cntR (P : Prm) (n : ℕ) (σc : ℕ → ℤ) (b k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => eV P n σc (b + i) = 1).card
def Snew {n : ℕ} (X : Finset (Fin n)) (e : ℕ → ℤ) (b : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin X.card => e (b + i.val) = 1).map (X.orderEmbOfFin rfl).toEmbedding
def Best (P : Prm) (n : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (σ : ℕ → ℤ) : Prop :=
  ∃ S : Finset (Fin n), IsSet σ (rg P n 5) n S ∧ S ⊆ X ∧ S.Nonempty ∧
    (∀ x ∈ S, ∀ y ∈ S, ¬ A x y) ∧ 0 ≤ σ 79 ∧ σ 79 ≤ S.card
theorem Best.of_eq {P : Prm} {n : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {σ σ' : ℕ → ℤ} (h : Best P n A X σ) (h79 : σ' 79 = σ 79)
    (h5 : ∀ x : Fin n, σ' (rg P n 5 + x.val) = σ (rg P n 5 + x.val)) : Best P n A X σ' := by
  obtain ⟨S, hS, h1, h2, h3, h4, h6⟩ := h
  exact ⟨S, fun x => by rw [h5]; exact hS x, h1, h2, h3, by rw [h79]; exact h4, by rw [h79]; exact h6⟩
def cUB : ℕ := (Ex.add (RB 5) (POSr 82)).size + (ANSe 82).size + 1
def cIBL (k : ℕ) : ℕ := forCost k 1 (cIB k)
def cUPD (k : ℕ) : ℕ := ((Ex.v 81).size + 1) + forCost k 1 cUB
def cCHI (k : ℕ) : ℕ := (Ex.add (.v 79) (.c 1)).size + (Ex.v 81).size + (cUPD k + 0 + 2)
def cCHK (k : ℕ) : ℕ := (Ex.c 1).size + (Ex.v 78).size + (cCHI k + 0 + 2)
def cCB (k : ℕ) : ℕ := ((Ex.c 1).size + 1) + (((Ex.c 0).size + 1) +
  (((Ex.mul (.v 80) (.v 85)).size + 1) + (cIBL k + cCHK k)))
def cVALID (P : Prm) (k : ℕ) : ℕ := ((Ex.v 103).size + 1) + forCost (tP P) (Ex.c (tP P)).size (cCB k)
def DCB (P : Prm) (n j : ℕ) : Prop :=
  j = 78 ∨ j = 79 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84 ∨ j = 86 ∨
    (rg P n 5 ≤ j ∧ j < rg P n 5 + n)
section VE
variable {P : Prm} {n STEP W : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
  {σc : ℕ → ℤ}
theorem cntR_zero (b : ℕ) : cntR P n σc b 0 = 0 := by simp [cntR]
theorem cntR_succ (b k : ℕ) : cntR P n σc b (k + 1) =
    cntR P n σc b k + if eV P n σc (b + k) = 1 then 1 else 0 := by
  unfold cntR
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp
theorem cntR_le (b k : ℕ) : cntR P n σc b k ≤ k := by
  unfold cntR; exact (Finset.card_filter_le _ _).trans (by simp)
theorem cntR_eq (jc : ℕ) : cntR P n σc (jc * X.card) X.card = cntC X (eV P n σc) jc := by
  unfold cntR cntC
  refine Eq.trans ?_ (Finset.card_map Fin.valEmbedding)
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨ha, he⟩; exact ⟨⟨a, ha⟩, he, rfl⟩
  · rintro ⟨i, he, rfl⟩; exact ⟨i.isLt, he⟩
theorem okE_iff (jc : ℕ) :
    (∀ ii : Fin X.card, okE P n σc X A (jc * X.card) ii) ↔ validC A X (eV P n σc) jc := by
  constructor
  · intro h
    refine ⟨fun i => by have := (h i).1; omega, fun i i' h1 h2 hA => ?_⟩
    exact (h i).2 (by omega) i' ⟨by omega, hA⟩
  · rintro ⟨h01, hind⟩ ii
    have := h01 ii
    refine ⟨by omega, fun h1 i' ⟨h2, hA⟩ => ?_⟩
    have := h01 i'
    exact hind ii i' (by omega) (by omega) hA
theorem card_Snew (jc : ℕ) : (Snew X (eV P n σc) (jc * X.card)).card = cntC X (eV P n σc) jc := by
  unfold Snew cntC; rw [Finset.card_map]
theorem Snew_sub (e : ℕ → ℤ) (b : ℕ) : Snew X e b ⊆ X := by
  intro x hx
  unfold Snew at hx
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem X rfl i
theorem mem_Snew (e : ℕ → ℤ) (b : ℕ) (i : Fin X.card) :
    oe X i ∈ Snew X e b ↔ e (b + i.val) = 1 := by
  unfold Snew
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, e'⟩
    have : j = i := (X.orderEmbOfFin rfl).injective e'
    subst this; exact hj
  · intro h; exact ⟨i, h, rfl⟩
theorem exists_oe {x : Fin n} (hx : x ∈ X) : ∃ i : Fin X.card, oe X i = x := by
  have : x ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi⟩
theorem ibloop_ht (hv : VC P n STEP W A X σc) (b : ℕ) (hb : b + X.card ≤ tP P * n)
    (σs : ℕ → ℤ) (hA : Agr (DV P n) σc σs) (h86 : σs 86 = b) (h85 : σs 85 = X.card)
    (h78 : σs 78 = 1) (h81 : σs 81 = 0) :
    SHT W (St.forL 82 (.v 85) IB) (· = σs)
      (fun σ => Agr (fun j => j = 78 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84) σs σ ∧
        σ 81 = (cntR P n σc b X.card : ℤ) ∧
        (σ 78 = 1 ↔ ∀ ii : Fin X.card, okE P n σc X A b ii) ∧ (σ 78 = 0 ∨ σ 78 = 1))
      (cIBL X.card) := by
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hN : X.card + 2 < 2 ^ W := by have := n2_lt hv.hw; omega
  refine SHT.mono (SHT.forL (i := 82) (hi := .v 85) (body := IB) X.card
    (fun k σ => Agr (fun j => j = 78 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84) σs σ ∧
      σ 81 = (cntR P n σc b k : ℤ) ∧
      (σ 78 = 1 ↔ ∀ ii : Fin X.card, ii.val < k → okE P n σc X A b ii) ∧ (σ 78 = 0 ∨ σ 78 = 1))
    (by norm_num) (by simp [Ex.depth]) hN ?_ ?_ ?_ ?_) (fun σ h => h) ?_ le_rfl
  · rintro σ rfl
    refine ⟨(Agr.rfl' _ _).upd _ _ (by norm_num), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), h81, cntR_zero]; simp
    · rw [Function.update_of_ne (by norm_num), h78]
      exact ⟨fun _ ii h => absurd h (by omega), fun _ => rfl⟩
    · rw [Function.update_of_ne (by norm_num), h78]; simp
  · rintro j σ _ ⟨hA', _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hA' 85 (by norm_num), h85]
  · rintro j σ z ⟨hA', h1, h2, h3⟩
    refine ⟨hA'.upd _ _ (by norm_num), ?_, ?_, ?_⟩ <;>
      rw [Function.update_of_ne (by norm_num)] <;> assumption
  · intro k hk
    apply SHT_of_forall
    rintro σ ⟨⟨hA', h1, h2, h3⟩, h82⟩
    have hAc : Agr (DV P n) σc σ := hA.trans hA' (fun j h => by unfold DV; omega)
    have hck := cntR_le (P := P) (n := n) (σc := σc) b k
    refine SHT.mono (ib_ht hv b ⟨k, hk⟩ hb σ hAc (by rw [hA' 86 (by norm_num)]; exact h86)
      h82 (by rw [hA' 85 (by norm_num)]; exact h85) h3 (cntR P n σc b k) h1 (by omega))
      (fun _ h => h) ?_ le_rfl
    rintro σ' ⟨hA2, h81', h78', h4⟩
    refine ⟨⟨hA'.trans hA2 (fun j h => by omega), ?_, ?_, h4⟩, ?_⟩
    · rw [h81', cntR_succ]
    · rw [h78', h2]
      constructor
      · rintro ⟨h, hk'⟩ ii hii
        by_cases e : ii.val = k
        · have : ii = ⟨k, hk⟩ := Fin.ext e
          subst this; exact hk'
        · exact h ii (by omega)
      · intro h; exact ⟨fun ii hii => h ii (by omega), h ⟨k, hk⟩ (by simp)⟩
    · rw [hA2 82 (by norm_num)]; exact h82
  · rintro σ ⟨⟨hA', h1, h2, h4⟩, _⟩
    refine ⟨hA', h1, ?_, h4⟩
    rw [h2]; exact ⟨fun h ii => h ii ii.isLt, fun h ii _ => h ii⟩
theorem ub_ht (hv : VC P n STEP W A X σc) (b : ℕ) (hb : b + X.card ≤ tP P * n) (σ : ℕ → ℤ)
    (hA : Agr (DV P n) σc σ) (h86 : σ 86 = b) (k : Fin X.card) (h82 : σ 82 = k) :
    SHT W UB (· = σ)
      (fun σ' => σ' = Function.update σ (rg P n 5 + (oe X k : ℕ)) (eV P n σc (b + k))) cUB := by
  obtain ⟨h21, h29, h30, hmat, hpos, he⟩ := hv.ctx hA
  have hw := hv.hw
  obtain ⟨hb1, hB, hW0⟩ := wok_facts hw
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hk := k.isLt
  have hok := (oe X k).isLt
  have hans := eval_ANSe h29 h30 82 b k h86 h82
  rw [he _ (by nlinarith)] at hans
  have okans := ok_ANSe hw h29 h30 82 b k h86 h82 (by norm_num) (by omega)
  have hp := eval_POSr h29 h30 82 k h82
  rw [hpos] at hp
  have okp := ok_POSr hw h29 h30 82 k h82 (by norm_num) (by omega)
  have h81 := rg0_ge81 P n
  have h1 := rg_le_nbmax P n STEP 6 (by omega)
  have h2 := nbmax_le_big P n STEP
  have e5 := rg_k P n 5; have e6 := rg_k P n 6
  have hS := SZ_ge P n
  have haddr : Ex.eval σ (Ex.add (RB 5) (POSr 82)) = ((rg P n 5 + (oe X k : ℕ) : ℕ) : ℤ) := by
    simp only [Ex.eval, eval_RB h29 h30]; rw [hp]; push_cast; ring
  apply SHT.wr (by simp [Ex.depth, RB, POSr]) (by simp [Ex.depth, ANSe, RB])
  rintro σ' rfl
  refine ⟨?_, okans, ?_, ?_⟩
  · refine ⟨ok_RB hw h29 h30 5 (by omega), okp, ?_⟩
    rw [eval_RB h29 h30, hp]
    omega
  · rw [haddr]; omega
  · rw [haddr, tn0, hans]
theorem updloop_ht (hv : VC P n STEP W A X σc) (b : ℕ) (hb : b + X.card ≤ tP P * n)
    (σu : ℕ → ℤ) (hA : Agr (DV P n) σc σu) (h86 : σu 86 = b) (h85 : σu 85 = X.card) :
    SHT W (St.forL 82 (.v 85) UB) (· = σu)
      (fun σ => Agr (fun j => j = 82 ∨ (rg P n 5 ≤ j ∧ j < rg P n 5 + n)) σu σ ∧
        (∀ i : Fin X.card, σ (rg P n 5 + (oe X i : ℕ)) = eV P n σc (b + i)) ∧
        (∀ x : Fin n, x ∉ X → σ (rg P n 5 + x.val) = σu (rg P n 5 + x.val)))
      (forCost X.card 1 cUB) := by
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hN : X.card + 2 < 2 ^ W := by have := n2_lt hv.hw; omega
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5
  have hS := SZ_ge36 P n
  refine SHT.mono (SHT.forL (i := 82) (hi := .v 85) (body := UB) X.card
    (fun k σ => Agr (fun j => j = 82 ∨ (rg P n 5 ≤ j ∧ j < rg P n 5 + n)) σu σ ∧
      (∀ i : Fin X.card, i.val < k → σ (rg P n 5 + (oe X i : ℕ)) = eV P n σc (b + i)) ∧
      (∀ x : Fin n, (∀ i : Fin X.card, i.val < k → oe X i ≠ x) →
        σ (rg P n 5 + x.val) = σu (rg P n 5 + x.val)))
    (by norm_num) (by simp [Ex.depth]) hN ?_ ?_ ?_ ?_) (fun σ h => h) ?_ le_rfl
  · rintro σ rfl
    refine ⟨(Agr.rfl' _ _).upd _ _ (Or.inl rfl), fun i hi => absurd hi (by omega), fun x _ => ?_⟩
    rw [Function.update_of_ne (by omega)]
  · rintro j σ _ ⟨hA', _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hA' 85 (by omega), h85]
  · rintro j σ z ⟨hA', h1, h2⟩
    refine ⟨hA'.upd _ _ (Or.inl rfl), fun i hi => ?_, fun x hx => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h1 i hi
    · rw [Function.update_of_ne (by omega)]; exact h2 x hx
  · intro k hk
    apply SHT_of_forall
    rintro σ ⟨⟨hA', h1, h2⟩, h82⟩
    have hAc : Agr (DV P n) σc σ := hA.trans hA' (fun j h => by unfold DV; omega)
    refine SHT.mono (ub_ht hv b hb σ hAc (by rw [hA' 86 (by omega)]; exact h86) ⟨k, hk⟩ h82)
      (fun _ h => h) ?_ le_rfl
    rintro σ' rfl
    have hok := (oe X ⟨k, hk⟩).isLt
    refine ⟨⟨hA'.upd _ _ (Or.inr ⟨by omega, by omega⟩), fun i hi => ?_, fun x hx => ?_⟩, ?_⟩
    · by_cases e : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext e
        subst this; rw [Function.update_self]
      · have hne : oe X i ≠ oe X ⟨k, hk⟩ := fun h =>
          e (congrArg Fin.val ((X.orderEmbOfFin rfl).injective h))
        rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega)))]
        exact h1 i (by omega)
    · have hne : oe X ⟨k, hk⟩ ≠ x := hx ⟨k, hk⟩ (by simp)
      rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega)))]
      exact h2 x (fun i hi => hx i (by omega))
    · rw [Function.update_of_ne (by omega)]; exact h82
  · rintro σ ⟨⟨hA', h1, h2⟩, _⟩
    refine ⟨hA', fun i => h1 i i.isLt, fun x hx => h2 x (fun i _ h => hx (h ▸ ?_))⟩
    exact Finset.orderEmbOfFin_mem X rfl i
theorem tPn_le_big : tP P * n ≤ BIG P n STEP := by
  have hbase := base_le_big P n STEP
  have h1 : (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) ≤ BIG P n STEP := by
    unfold BIG; exact Nat.le_mul_of_pos_left _ (by omega)
  have : tP P * n ≤ 4 * (tP P + 1) * (n + 1) := by nlinarith
  omega
theorem cb_ht (hv : VC P n STEP W A X σc) (jc : ℕ) (hjc : jc < tP P) (σs : ℕ → ℤ)
    (hA : Agr (DV P n) σc σs) (h80 : σs 80 = jc) (h85 : σs 85 = X.card)
    (hB : Best P n A X σs) :
    SHT W CB (· = σs)
      (fun σ => Agr (DCB P n) σs σ ∧ Best P n A X σ ∧ σs 79 ≤ σ 79 ∧
        (validC A X (eV P n σc) jc → (cntC X (eV P n σc) jc : ℤ) ≤ σ 79)) (cCB X.card) := by
  have hw := hv.hw
  obtain ⟨hb1, hBg, hW0⟩ := wok_facts hw
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  have hnb := n_le_big P n STEP
  have htp := tP_ge P
  have htb := tPn_le_big (P := P) (n := n) (STEP := STEP)
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5
  have hS36 := SZ_ge36 P n
  have hbe : jc * X.card + X.card = (jc + 1) * X.card := by ring
  have hb : jc * X.card + X.card ≤ tP P * n := by
    have : (jc + 1) * X.card ≤ tP P * n := Nat.mul_le_mul (by omega) hXn
    omega
  obtain ⟨S0, hS0, hS0X, hS0ne, hS0i, h790, h79S⟩ := hB
  have hS0c : S0.card ≤ n := by have := S0.card_le_univ; simpa using this
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = Function.update σs 78 1 := ⟨_, rfl⟩
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 81 0 := ⟨_, rfl⟩
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 86 ((jc * X.card : ℕ) : ℤ) := ⟨_, rfl⟩
  have g3 : ∀ j, j ≠ 78 → j ≠ 81 → j ≠ 86 → σ3 j = σs j := fun j a1 a2 a3 => by
    rw [hσ3, Function.update_of_ne a3, hσ2, Function.update_of_ne a2, hσ1,
      Function.update_of_ne a1]
  unfold CB cCB
  apply SHT.seq (T1 := (Ex.c 1).size + 1) (R := (· = σ1))
  · apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    exact ⟨by norm_num, by simp [Ex.ok, hW0], by rw [hσ1]; rfl⟩
  apply SHT.seq (T1 := (Ex.c 0).size + 1) (R := (· = σ2))
  · apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    exact ⟨by norm_num, by simp [Ex.ok], by rw [hσ2]; rfl⟩
  apply SHT.seq (T1 := (Ex.mul (.v 80) (.v 85)).size + 1) (R := (· = σ3))
  · apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    have a80 : σ2 80 = jc := by
      rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num), h80]
    have a85 : σ2 85 = X.card := by
      rw [hσ2, Function.update_of_ne (by norm_num), hσ1, Function.update_of_ne (by norm_num), h85]
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [Ex.ok, Ex.eval, a80, a85]
      refine ⟨by norm_num, by norm_num, ?_⟩
      have : ((jc : ℤ) * X.card) = ((jc * X.card : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    · rw [hσ3]; simp only [Ex.eval, a80, a85]; push_cast; ring_nf
  have hA3 : Agr (DV P n) σc σ3 := hA.trans (fun j hj => g3 j (fun h => hj (by subst h; unfold DV; omega))
    (fun h => hj (by subst h; unfold DV; omega)) (fun h => hj (by subst h; unfold DV; omega)))
    (fun j h => h)
  have c86 : σ3 86 = ((jc * X.card : ℕ) : ℤ) := by rw [hσ3, Function.update_self]
  have c85 : σ3 85 = X.card := by rw [g3 85 (by norm_num) (by norm_num) (by norm_num), h85]
  have c78 : σ3 78 = 1 := by
    rw [hσ3, Function.update_of_ne (by norm_num), hσ2, Function.update_of_ne (by norm_num), hσ1,
      Function.update_self]
  have c81 : σ3 81 = 0 := by
    rw [hσ3, Function.update_of_ne (by norm_num), hσ2, Function.update_self]
  apply SHT.seq (T1 := cIBL X.card) (T2 := cCHK X.card) (R := fun σ =>
    Agr (fun j => j = 78 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84) σ3 σ ∧
      σ 81 = (cntR P n σc (jc * X.card) X.card : ℤ) ∧
      (σ 78 = 1 ↔ ∀ ii : Fin X.card, okE P n σc X A (jc * X.card) ii) ∧ (σ 78 = 0 ∨ σ 78 = 1))
  · exact ibloop_ht hv (jc * X.card) hb σ3 hA3 c86 c85 c78 c81
  apply SHT_of_forall
  rintro σ4 ⟨hA4, h81_4, h78_4, h01_4⟩
  have g4 : ∀ j, j ≠ 78 → j ≠ 81 → j ≠ 82 → j ≠ 83 → j ≠ 84 → j ≠ 86 → σ4 j = σs j :=
    fun j a1 a2 a3 a4 a5 a6 => by rw [hA4 j (by omega)]; exact g3 j a1 a2 a6
  have hD4 : Agr (DCB P n) σs σ4 := fun j hj => g4 j (fun h => hj (by unfold DCB; omega))
    (fun h => hj (by unfold DCB; omega)) (fun h => hj (by unfold DCB; omega))
    (fun h => hj (by unfold DCB; omega)) (fun h => hj (by unfold DCB; omega))
    (fun h => hj (by unfold DCB; omega))
  have r5 : ∀ x : Fin n, σ4 (rg P n 5 + x.val) = σs (rg P n 5 + x.val) := fun x =>
    g4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d79 : σ4 79 = σs 79 := g4 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hB4 : Best P n A X σ4 :=
    Best.of_eq ⟨S0, hS0, hS0X, hS0ne, hS0i, h790, h79S⟩ d79 r5
  have hcnt : cntR P n σc (jc * X.card) X.card = cntC X (eV P n σc) jc := cntR_eq jc
  have hcR := cntR_le (P := P) (n := n) (σc := σc) (jc * X.card) X.card
  unfold CHK cCHK
  apply SHT.ite (T1 := cCHI X.card) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ h => by subst σ; simp [Ex.ok, hW0])
  · apply SHT_of_forall
    rintro σ ⟨hσ, hf⟩; subst σ
    simp only [Ex.eval] at hf
    have hflag : σ4 78 = 1 := by omega
    have hval : validC A X (eV P n σc) jc := (okE_iff jc).1 (h78_4.1 hflag)
    unfold cCHI
    apply SHT.ite (T1 := cUPD X.card) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ h => by
        subst σ
        simp only [Ex.ok, Ex.eval, d79]
        exact ⟨⟨by norm_num, by simp [hW0], by omega⟩, by norm_num⟩)
    · apply SHT_of_forall
      rintro σ ⟨hσ, hlt⟩; subst σ
      simp only [Ex.eval] at hlt
      unfold UPD cUPD
      apply SHT.seq (T1 := (Ex.v 81).size + 1) (T2 := forCost X.card 1 cUB)
        (R := (· = Function.update σ4 79 (σ4 81)))
      · apply SHT.asg (by simp [Ex.depth])
        intro σ hσ; subst σ
        exact ⟨by norm_num, by simp [Ex.ok], by simp [Ex.eval]⟩
      have nDV : ∀ j, ¬ DV P n j → j ≠ 78 ∧ j ≠ 79 ∧ j ≠ 81 ∧ j ≠ 82 ∧ j ≠ 83 ∧ j ≠ 84 ∧ j ≠ 86 :=
        fun j hj => by unfold DV at hj; omega
      have hA5 : Agr (DV P n) σc (Function.update σ4 79 (σ4 81)) := hA.trans (fun j hj => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := nDV j hj
          rw [Function.update_of_ne a2]; exact g4 j a1 a3 a4 a5 a6 a7) (fun j h => h)
      refine SHT.mono (updloop_ht hv (jc * X.card) hb _ hA5
        (by rw [Function.update_of_ne (by norm_num), hA4 86 (by norm_num)]; exact c86)
        (by rw [Function.update_of_ne (by norm_num), g4 85 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), h85]))
        (fun _ h => h) ?_ le_rfl
      rintro σ6 ⟨hA6, ha, hb'⟩
      have s79 : σ6 79 = σ4 81 := by
        rw [hA6 79 (by omega), Function.update_self]
      refine ⟨fun j hj => ?_, ⟨Snew X (eV P n σc) (jc * X.card), fun x => ?_,
        Snew_sub _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · have hj' : ¬ (j = 82 ∨ (rg P n 5 ≤ j ∧ j < rg P n 5 + n)) := fun h => hj (by unfold DCB; omega)
        rw [hA6 j hj', Function.update_of_ne (fun h => hj (by unfold DCB; omega))]
        exact hD4 j hj
      · by_cases hx : x ∈ X
        · obtain ⟨i, rfl⟩ := exists_oe hx
          rw [ha i]
          have h01 := hval.1 i
          by_cases hm : oe X i ∈ Snew X (eV P n σc) (jc * X.card)
          · rw [if_pos hm]; exact (mem_Snew _ _ i).1 hm
          · rw [if_neg hm]
            have : ¬ eV P n σc (jc * X.card + i.val) = 1 := fun h => hm ((mem_Snew _ _ i).2 h)
            omega
        · rw [hb' x hx, Function.update_of_ne (by omega), r5 x, hS0 x,
            if_neg (fun h => hx (hS0X h)), if_neg (fun h => hx (Snew_sub _ _ h))]
      · apply Finset.card_pos.mp
        rw [card_Snew, ← hcnt]; omega
      · intro x hx y hy
        obtain ⟨i, rfl⟩ := exists_oe (Snew_sub _ _ hx)
        obtain ⟨i', rfl⟩ := exists_oe (Snew_sub _ _ hy)
        exact hval.2 i i' ((mem_Snew _ _ i).1 hx) ((mem_Snew _ _ i').1 hy)
      · rw [s79, h81_4]; omega
      · rw [s79, h81_4, card_Snew, hcnt]
      · rw [s79, ← d79]; omega
      · intro _; rw [s79, h81_4, hcnt]
    · apply SHT.mono (SHT.skip _) (fun σ h => h)
      · rintro σ ⟨hσ, hlt⟩; subst σ
        simp only [Ex.eval] at hlt
        refine ⟨hD4, hB4, by rw [d79], fun _ => ?_⟩
        rw [← hcnt]; omega
      · omega
  · apply SHT.mono (SHT.skip _) (fun σ h => h)
    · rintro σ ⟨hσ, hf⟩; subst σ
      simp only [Ex.eval] at hf
      refine ⟨hD4, hB4, by rw [d79], fun hvd => ?_⟩
      have := h78_4.2 ((okE_iff jc).2 hvd)
      omega
    · omega
theorem valid_ht (hv : VC P n STEP W A X σc) (hB : Best P n A X σc) :
    SHT W (VALID P) (· = σc)
      (fun σ => Agr (DV P n) σc σ ∧ Best P n A X σ ∧ σc 79 ≤ σ 79 ∧
        ∀ jc, jc < tP P → validC A X (eV P n σc) jc → (cntC X (eV P n σc) jc : ℤ) ≤ σ 79)
      (cVALID P X.card) := by
  have hw := hv.hw
  obtain ⟨hb1, hBg, hW0⟩ := wok_facts hw
  have htb := tPn_le_big (P := P) (n := n) (STEP := STEP)
  have htp := tP_ge P
  have hn := hv.hn
  have htn : tP P ≤ tP P * n := Nat.le_mul_of_pos_right _ (by omega)
  have htpB : tP P + 2 < 2 ^ W := by omega
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5
  have hS36 := SZ_ge36 P n
  unfold VALID cVALID
  apply SHT.seq (T1 := (Ex.v 103).size + 1) (R := (· = Function.update σc 85 X.card))
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, by simp [Ex.ok], by simp [Ex.eval, hv.h103]⟩
  refine SHT.mono (SHT.forL (i := 80) (hi := .c (tP P)) (body := CB) (tP P)
    (fun k σ => Agr (DV P n) σc σ ∧ σ 85 = X.card ∧ Best P n A X σ ∧ σc 79 ≤ σ 79 ∧
      ∀ jc, jc < k → validC A X (eV P n σc) jc → (cntC X (eV P n σc) jc : ℤ) ≤ σ 79)
    (by norm_num) (by simp [Ex.depth]) htpB ?_ ?_ ?_ ?_) (fun σ h => h) ?_ le_rfl
  · rintro σ rfl
    refine ⟨((Agr.rfl' _ _).upd _ _ (by unfold DV; omega)).upd _ _ (by unfold DV; omega),
      by simp [Function.update_of_ne], Best.of_eq hB (by simp [Function.update_of_ne])
        (fun x => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
      by simp [Function.update_of_ne], fun jc h => absurd h (by omega)⟩
  · rintro j σ _ _
    refine ⟨?_, by simp [Ex.eval]⟩
    simp only [Ex.ok]; omega
  · rintro j σ z ⟨hA', h85, hB', h79, hc⟩
    refine ⟨hA'.upd _ _ (by unfold DV; omega), by rw [Function.update_of_ne (by norm_num)]; exact h85,
      hB'.of_eq (by rw [Function.update_of_ne (by norm_num)])
        (fun x => by rw [Function.update_of_ne (by omega)]),
      by rw [Function.update_of_ne (by norm_num)]; exact h79,
      fun jc hjc hvd => by rw [Function.update_of_ne (by norm_num)]; exact hc jc hjc hvd⟩
  · intro k hk
    apply SHT_of_forall
    rintro σ ⟨⟨hA', h85, hB', h79, hc⟩, h80⟩
    refine SHT.mono (cb_ht hv k hk σ hA' h80 h85 hB') (fun _ h => h) ?_ le_rfl
    rintro σ' ⟨hA2, hB2, h79', hc'⟩
    refine ⟨⟨hA'.trans hA2 (fun j h => by unfold DCB at h; unfold DV; omega),
      by rw [hA2 85 (by unfold DCB; omega)]; exact h85, hB2, le_trans h79 h79',
      fun jc hjc hvd => ?_⟩, by rw [hA2 80 (by unfold DCB; omega)]; exact h80⟩
    by_cases e : jc = k
    · subst e; exact hc' hvd
    · exact le_trans (hc jc (by omega) hvd) h79'
  · rintro σ ⟨⟨hA', _, hB', h79, hc⟩, _⟩
    exact ⟨hA', hB', h79, hc⟩
end VE
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
theorem sp_psht_of_forall {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  intro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩
def SSETUP (P : Prm) : St := .seq (.asg 100 (RB 16)) (.asg 101 (.c (tP P)))
def cSETUP (P : Prm) : ℕ := ((RB 16).size + 1) + ((Ex.c (tP P)).size + 1)
def STRIAL (P : Prm) : PS := .seq (.st (SSETUP P)) (.seq (CALLG P P.Ps) (.st (VALID P)))
def SPARSE' (P : Prm) : PS :=
  .seq (.st (PRE P)) (.seq (PS.forL 76 (.add (.v 21) (.c 2)) (STRIAL P)) (.st (.asg 26 (.c 1))))
def TCsp (P : Prm) (n : ℕ) : ℕ := (Finset.range (P.ps.eval (tP P * n) + 1)).sup (TC P P.Ps n)
def TS' (P : Prm) (n : ℕ) : ℕ :=
  cPRE P n + (forCost (n + 2) (Ex.add (.v 21) (.c 2)).size (cSETUP P + (TCsp P n + cVALID P n)) +
    ((Ex.c 1).size + 1))
theorem cIB_mono {k k' : ℕ} (h : k ≤ k') : cIB k ≤ cIB k' := by
  have := forCost_mono' h (le_refl 1) (le_refl JB.cost)
  unfold cIB cM cS cIn; omega
theorem cCB_mono {k k' : ℕ} (h : k ≤ k') : cCB k ≤ cCB k' := by
  have h1 := forCost_mono' h (le_refl 1) (cIB_mono h)
  have h2 := forCost_mono' h (le_refl 1) (le_refl cUB)
  unfold cCB cIBL cCHK cCHI cUPD; omega
def thetaS (P : Prm) {n : ℕ} (X : Finset (Fin n)) : ℝ :=
  (X.card : ℝ) / (P.C * softPower P.α P.k (tP P * X.card))
def gT (n : ℕ) (θ : ℝ) (j : ℕ) (σ : ℕ → ℤ) : ℝ :=
  if θ ≤ ((σ 79 : ℤ) : ℝ) then 1 else 1 - (1 / 2 : ℝ) ^ (n + 2 - j)
def Fq (P : Prm) (n : ℕ) {m : ℕ} (A : Fin m → Fin m → Prop) (X : Finset (Fin m)) (θ : ℝ) (s : ℤ)
    (j : ℕ) (l : List ℤ) : ℝ :=
  if θ ≤ (s : ℝ) ∨ IsProgressP1 P.C (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P)) l
  then 1 else 1 - (1 / 2 : ℝ) ^ (n + 2 - (j + 1))
theorem inv16_gT (n : ℕ) (θ : ℝ) (j : ℕ) : Inv16 (gT n θ j) := by
  intro r r' h; unfold gT; rw [h 79 (by norm_num)]
theorem sp_inv16_big (P : Prm) (n : ℕ) (V : Finset (Fin n)) :
    Inv16 (fun σ => if Big P n V σ then (1 : ℝ) else 0) := by
  intro r r' h
  have h5 : ∀ i : Fin n, r (rg P n 5 + i.val) = r' (rg P n 5 + i.val) := fun i =>
    h _ (by have := rg0_ge81 P n; have := rg_k P n 5; omega)
  have e : Big P n V r ↔ Big P n V r' := by
    unfold Big IsSet; simp only [h 26 (by norm_num), h5]
  dsimp only
  by_cases hb : Big P n V r
  · rw [if_pos hb, if_pos (e.1 hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (e.2 h'))]
theorem inv16_Fans (P : Prm) (n : ℕ) (F : List ℤ → ℝ) :
    Inv16 (fun σ => F (ansOf (rg P n 7) σ)) := by
  intro r r' h
  have h7 : 16 ≤ rg P n 7 := by have := rg0_ge81 P n; have := rg_k P n 7; omega
  have : ansOf (rg P n 7) r = ansOf (rg P n 7) r' := by
    unfold ansOf; rw [h _ h7]; congr 1; funext i; exact h _ (by omega)
  dsimp only; rw [this]
def FXs (P : Prm) (n NB k : ℕ) : Prop :=
  (70 ≤ k ∧ k < 130) ∨ k = 20 ∨ k = 24 ∨ k = 26 ∨ (rg P n 5 ≤ k ∧ k < rg P n 20) ∨ NB ≤ k
theorem FXs_FX {P : Prm} {n NB k : ℕ} (h : FXs P n NB k) : FX P n NB k := by
  unfold FXs at h; unfold FX; omega
structure TIv (P : Prm) (n STEP NB : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop where
  frame : ∀ k, 16 ≤ k → ¬ FXs P n NB k → σ k = σ0 k
  nb : σ 24 = ((NB + j * STEP : ℕ) : ℤ)
  fresh : ∀ a, NB + j * STEP ≤ a → σ a = 0
  xs : IsSet σ (rg P n 16) n X
  best : Best P n A X σ
theorem TIv.upd {P : Prm} {n STEP NB : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {σ0 σ : ℕ → ℤ} {j : ℕ} (hT : TIv P n STEP NB A X σ0 j σ) (k : ℕ) (z : ℤ)
    (hk : 70 ≤ k ∧ k < 102) (hk79 : k ≠ 79) (hNB : rg P n 21 ≤ NB) :
    TIv P n STEP NB A X σ0 j (Function.update σ k z) := by
  have h81 := rg0_ge81 P n
  have e5 := rg_k P n 5; have e16 := rg_k P n 16; have e21 := rg_k P n 21
  have hS := SZ_ge36 P n
  refine ⟨fun k' hk' hx => ?_, ?_, fun a ha => ?_, fun i => ?_, ?_⟩
  · rw [Function.update_of_ne (fun h => hx (by subst h; unfold FXs; omega))]; exact hT.frame k' hk' hx
  · rw [Function.update_of_ne (by omega)]; exact hT.nb
  · rw [Function.update_of_ne (by omega)]; exact hT.fresh a ha
  · rw [Function.update_of_ne (by omega)]; exact hT.xs i
  · exact hT.best.of_eq (Function.update_of_ne (Ne.symm hk79) _ _)
      (fun x => Function.update_of_ne (by omega) _ _)
section Trial
variable {P : Prm} {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop} {V Vs : Finset (Fin n)}
  {σ0 : ℕ → ℤ}
theorem mat_lt {n : ℕ} (i k : Fin n) : i.val * n + k.val < n * n := by
  have hi := i.isLt; have hk := k.isLt
  have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
  have h2 : (i.val + 1) * n = i.val * n + n := by ring
  omega
theorem cpre_of (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n)) (hn : 2 ≤ n) (j : ℕ)
    (hj : j < n + 2) (σa : ℕ → ℤ) (hT : TIv P n STEP NB A X σ0 j σa)
    (h100 : σa 100 = ((rg P n 16 : ℕ) : ℤ)) (h101 : σa 101 = ((tP P : ℕ) : ℤ)) :
    CPre P W n STEP A X (tP P) (rg P n 16) (NB + j * STEP) σa := by
  have fr := hT.frame
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e10 := rg_k P n 10; have e16 := rg_k P n 16
  have e20 := rg_k P n 20; have e21 := rg_k P n 21
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hNB := h.nb0
  have htp := tP_ge P
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have hjS : (j + 1) * STEP ≤ (n + 2) * STEP := Nat.mul_le_mul_right _ (by omega)
  have hjS' : NB + j * STEP + STEP = NB + (j + 1) * STEP := by ring
  have hnbm := h.nbmax
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.stepok, h.wok, h.symm, h.irr, fun i k => ?_, h100,
    ⟨by omega, by omega⟩, hT.xs, h101, ⟨by omega, le_rfl⟩, hT.nb, by omega, by omega, hT.fresh⟩
  · rw [fr 16 (by norm_num) (by unfold FXs; omega)]; exact l16
  · rw [fr 17 (by norm_num) (by unfold FXs; omega)]; exact l17
  · rw [fr 18 (by norm_num) (by unfold FXs; omega)]; exact l18
  · rw [fr 21 (by norm_num) (by unfold FXs; omega)]; exact l21
  · rw [fr 25 (by norm_num) (by unfold FXs; omega)]; exact l25
  · rw [fr 29 (by norm_num) (by unfold FXs; omega)]; exact l29
  · rw [fr 30 (by norm_num) (by unfold FXs; omega)]; exact l30
  · have := mat_lt i k
    rw [fr (rg P n 0 + i.val * n + k.val) (by omega) (by unfold FXs; omega)]; exact h.mat i k
theorem setup_part (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n)) (hn : 2 ≤ n) (j : ℕ)
    (θ : ℝ) :
    PSHT W (.st (SSETUP P)) (fun σ => TIv P n STEP NB A X σ0 j σ ∧ σ 76 = j)
      (fun σ => TIv P n STEP NB A X σ0 j σ ∧ σ 76 = j ∧ σ 100 = ((rg P n 16 : ℕ) : ℤ) ∧
        σ 101 = ((tP P : ℕ) : ℤ)) (gT n θ j) (gT n θ j) 0 (cSETUP P) := by
  have hw := h.wok
  obtain ⟨hb1, hBg, hW0⟩ := wok_facts hw
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e21 := rg_k P n 21
  have hNB := h.nb0
  have htb := tPn_le_big (P := P) (n := n) (STEP := STEP)
  have htn : tP P ≤ tP P * n := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  apply PSHT.st_inv (gT n θ j) (inv16_gT _ _ _)
  rintro σs ⟨hT, h76⟩
  have fr := hT.frame
  have s29 : σs 29 = SZ P n := by rw [fr 29 (by norm_num) (by unfold FXs; omega)]; exact l29
  have s30 : σs 30 = rg P n 0 := by rw [fr 30 (by norm_num) (by unfold FXs; omega)]; exact l30
  unfold SSETUP cSETUP
  apply SHT.seq (T1 := (RB 16).size + 1) (R := (· = Function.update σs 100 ((rg P n 16 : ℕ) : ℤ)))
  · apply SHT.asg (by simp [Ex.depth, RB])
    intro σ hσ; subst σ
    exact ⟨by norm_num, ok_RB hw s29 s30 16 (by norm_num), by rw [eval_RB s29 s30]⟩
  · apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    refine ⟨by norm_num, ?_, ⟨(hT.upd 100 _ (by norm_num) (by norm_num) hNB).upd 101 _ (by norm_num)
      (by norm_num) hNB, ?_, ?_, ?_⟩, le_of_eq ?_⟩
    · simp only [Ex.ok]; omega
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h76
    · rw [Function.update_of_ne (by norm_num), Function.update_self]
    · rw [Function.update_self]; rfl
    · unfold gT
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
theorem Fq_le (X : Finset (Fin n)) (θ : ℝ) (s : ℤ) (j : ℕ) (l : List ℤ) :
    Fq P n A X θ s j l ≤ 1 := by
  have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2 - (j + 1)) := by positivity
  unfold Fq; split_ifs
  · exact le_rfl
  · linarith
theorem theta_le (hP : Ok P) (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n))
    (hX1 : 1 ≤ X.card) (σc : ℕ → ℤ) (s : ℤ)
    (h2 : IsProgressP1 P.C (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P))
      (ansOf (rg P n 7) σc))
    (hcv : ∀ jc, jc < tP P → validC A X (eV P n σc) jc → (cntC X (eV P n σc) jc : ℤ) ≤ s) :
    thetaS P X ≤ (s : ℝ) := by
  have htp := tP_ge P
  have hN1 : 1 ≤ tP P * X.card := by nlinarith
  have hCf : 0 < P.C * softPower P.α P.k (tP P * X.card) :=
    mul_pos hP.hC (softPower_pos _ _ _ hN1)
  have he : ∀ a, a < (ansOf (rg P n 7) σc).length →
      (ansOf (rg P n 7) σc).getD a 0 = eV P n σc a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ ha]
    simp [ansOf, eV]
  obtain ⟨hvalid, jc, hjc, hle⟩ := copy_good A X (tP P) h.symm h.irr P.C
    (softPower P.α P.k (tP P * X.card)) hCf.le (ansOf (rg P n 7) σc) (eV P n σc) h2 he
    (by omega)
  have hcnt := hcv jc hjc (hvalid jc hjc)
  have hcR : ((cntC X (eV P n σc) jc : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcnt
  have hn' : ((copiesGraph A X (tP P)).n : ℝ) = (tP P : ℝ) * (X.card : ℝ) := by
    show ((tP P * X.card : ℕ) : ℝ) = _; push_cast; ring
  rw [hn'] at hle
  have htpR : (0 : ℝ) < tP P := by exact_mod_cast (show 0 < tP P by omega)
  have h1 : (tP P : ℝ) * X.card ≤ (tP P : ℝ) *
      (P.C * softPower P.α P.k (tP P * X.card) * (cntC X (eV P n σc) jc : ℕ)) := by
    linarith
  have h2' := le_of_mul_le_mul_left h1 htpR
  have h3 := mul_le_mul_of_nonneg_left hcR hCf.le
  unfold thetaS
  rw [div_le_iff₀ hCf]
  linarith
theorem vc_of (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n)) (hn : 2 ≤ n) (j B : ℕ)
    (σa σc : ℕ → ℤ) (hT : TIv P n STEP NB A X σ0 j σa)
    (hc : CPost P P.Ps n STEP B A X (tP P) (NB + j * STEP) σa σc) :
    VC P n STEP W A X σc ∧ Best P n A X σc ∧ σc 79 = σa 79 := by
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e6 := rg_k P n 6; have e21 := rg_k P n 21
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hNB := h.nb0
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have fr := hT.frame
  have ncx : ∀ k, 16 ≤ k → ¬ CX P n (NB + j * STEP) k → σc k = σa k := hc.frame
  have c21 : σc 21 = n := by
    rw [ncx 21 (by norm_num) (by unfold CX; omega), fr 21 (by norm_num) (by unfold FXs; omega)]
    exact l21
  have c29 : σc 29 = SZ P n := by
    rw [ncx 29 (by norm_num) (by unfold CX; omega), fr 29 (by norm_num) (by unfold FXs; omega)]
    exact l29
  have c30 : σc 30 = rg P n 0 := by
    rw [ncx 30 (by norm_num) (by unfold CX; omega), fr 30 (by norm_num) (by unfold FXs; omega)]
    exact l30
  have c79 : σc 79 = σa 79 := ncx 79 (by norm_num) (by unfold CX; omega)
  have hmat : IsMat σc (rg P n 0) n A := by
    intro i k
    have := mat_lt i k
    have a1 : 16 ≤ rg P n 0 + i.val * n + k.val := by omega
    have a2 : ¬ CX P n (NB + j * STEP) (rg P n 0 + i.val * n + k.val) := by unfold CX; omega
    have a3 : ¬ FXs P n NB (rg P n 0 + i.val * n + k.val) := by unfold FXs; omega
    rw [ncx _ a1 a2, fr _ a1 a3]
    exact h.mat i k
  refine ⟨⟨hn, h.wok, c21, c29, c30, hmat, h.irr, hc.card, hc.pos⟩, hT.best.of_eq c79 (fun x => ?_), c79⟩
  have := x.isLt
  have a1 : 16 ≤ rg P n 5 + x.val := by omega
  have a2 : ¬ CX P n (NB + j * STEP) (rg P n 5 + x.val) := by unfold CX; omega
  exact ncx _ a1 a2
theorem tiv_after (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n)) (hn : 2 ≤ n) (j B : ℕ)
    (σa σc σv : ℕ → ℤ) (hT : TIv P n STEP NB A X σ0 j σa) (h76 : σa 76 = j)
    (hc : CPost P P.Ps n STEP B A X (tP P) (NB + j * STEP) σa σc) (hAv : Agr (DV P n) σc σv)
    (hBv : Best P n A X σv) :
    TIv P n STEP NB A X σ0 (j + 1) σv ∧ σv 76 = j := by
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e6 := rg_k P n 6; have e10 := rg_k P n 10
  have e16 := rg_k P n 16; have e20 := rg_k P n 20; have e21 := rg_k P n 21
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hNB := h.nb0
  have fr := hT.frame
  have hjS' : NB + j * STEP + STEP = NB + (j + 1) * STEP := by ring
  have ncx : ∀ k, 16 ≤ k → ¬ CX P n (NB + j * STEP) k → σc k = σa k := hc.frame
  have nDV : ∀ k, (k < 78 ∨ (86 < k ∧ k < rg P n 5) ∨ rg P n 5 + n ≤ k) → σv k = σc k :=
    fun k hk => hAv k (by unfold DV; omega)
  refine ⟨⟨fun k hk hx => ?_, ?_, fun a ha => ?_, fun i => ?_, hBv⟩, ?_⟩
  · have hk1 : ¬ DV P n k := fun hd => hx (by unfold DV at hd; unfold FXs; omega)
    have hk2 : ¬ CX P n (NB + j * STEP) k := fun hc' => hx (by unfold CX at hc'; unfold FXs; omega)
    rw [hAv k hk1, ncx k hk hk2]
    exact fr k hk hx
  · rw [nDV 24 (by omega), hc.nb, hjS']
  · rw [nDV a (by omega)]; exact hc.fresh a (by omega)
  · have := i.isLt
    have a1 : 16 ≤ rg P n 16 + i.val := by omega
    have a2 : ¬ CX P n (NB + j * STEP) (rg P n 16 + i.val) := by unfold CX; omega
    rw [nDV (rg P n 16 + i.val) (by omega), ncx _ a1 a2]
    exact hT.xs i
  · have a2 : ¬ CX P n (NB + j * STEP) 76 := by unfold CX; omega
    rw [nDV 76 (by omega), ncx 76 (by norm_num) a2]; exact h76
theorem valid_part (hP : Ok P) (h : SPre P W n STEP A V Vs NB σ0) (X : Finset (Fin n))
    (hX1 : 1 ≤ X.card) (hn : 2 ≤ n) (j : ℕ) (B : ℕ) (σa : ℕ → ℤ)
    (hT : TIv P n STEP NB A X σ0 j σa) (h76 : σa 76 = j) :
    PSHT W (.st (VALID P)) (CPost P P.Ps n STEP B A X (tP P) (NB + j * STEP) σa)
      (fun σ => TIv P n STEP NB A X σ0 (j + 1) σ ∧ σ 76 = j) (gT n (thetaS P X) (j + 1))
      (fun σ => Fq P n A X (thetaS P X) (σa 79) j (ansOf (rg P n 7) σ)) 0 (cVALID P X.card) := by
  apply PSHT.st _ (inv16_gT _ _ _) (inv16_Fans P n _)
  intro σc hc
  obtain ⟨hv, hBc, c79⟩ := vc_of h X hn j B σa σc hT hc
  refine SHT.mono (valid_ht hv hBc) (fun _ h => h) ?_ le_rfl
  rintro σv ⟨hAv, hBv, h79v, hcv⟩
  refine ⟨tiv_after h X hn j B σa σc σv hT h76 hc hAv hBv, ?_⟩
  by_cases hθ : thetaS P X ≤ ((σv 79 : ℤ) : ℝ)
  · unfold gT; rw [if_pos hθ]; exact Fq_le _ _ _ _ _
  · have hng : ¬ (thetaS P X ≤ ((σa 79 : ℤ) : ℝ) ∨ IsProgressP1 P.C
        (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P))
        (ansOf (rg P n 7) σc)) := by
      rintro (h1 | h2)
      · apply hθ
        have h79a : σa 79 ≤ σv 79 := by rw [← c79]; exact h79v
        have : ((σa 79 : ℤ) : ℝ) ≤ ((σv 79 : ℤ) : ℝ) := by exact_mod_cast h79a
        linarith
      · exact hθ (theta_le hP h X hX1 σc (σv 79) h2 hcv)
    unfold gT Fq; rw [if_neg hθ, if_neg hng]
theorem precall (hP : Ok P) (X : Finset (Fin n)) (hX1 : 1 ≤ X.card) (j : ℕ) (hj : j < n + 2)
    (B : ℕ) (s : ℤ) (σa : ℕ → ℤ)
    (hfrac' : (1 : ℝ) - 1 / ((tP P * X.card : ℕ) : ℝ) ≤ coinFrac P.Ps
      (encGraph (copiesGraph A X (tP P))) B
      (IsProgressP1 P.C (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P))))
    (hs : σa 79 = s) :
    gT n (thetaS P X) j σa ≤ ex B (fun d => Fq P n A X (thetaS P X) s j (capL (tP P * X.card + 3)
      (outputAfter P.Ps noOracle d (encGraph (copiesGraph A X (tP P))) B))) := by
  have htp := tP_ge P
  have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2 - (j + 1)) := by positivity
  have hpow : (1 / 2 : ℝ) ^ (n + 2 - j) = (1 / 2 : ℝ) ^ (n + 2 - (j + 1)) * (1 / 2) := by
    rw [← pow_succ]; congr 1; omega
  by_cases hθa : thetaS P X ≤ ((s : ℤ) : ℝ)
  · have e1 : ex B (fun d => Fq P n A X (thetaS P X) s j (capL (tP P * X.card + 3)
        (outputAfter P.Ps noOracle d (encGraph (copiesGraph A X (tP P))) B))) = 1 := by
      rw [← ex_const B 1]; apply ex_congr; intro c; unfold Fq; rw [if_pos (Or.inl hθa)]
    rw [e1]; unfold gT; split_ifs
    · exact le_rfl
    · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2 - j) := by positivity
      linarith
  · obtain ⟨E0, hE0⟩ : ∃ E0 : (ℕ → Bool) → Prop, E0 = fun c =>
        IsProgressP1 P.C (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P))
          (outputAfter P.Ps noOracle c (encGraph (copiesGraph A X (tP P))) B) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2 : ℝ) ^ (n + 2 - (j + 1)) := ⟨_, rfl⟩
    have hp : (1 / 2 : ℝ) ≤ pr B E0 := by
      rw [hE0, ← coinFrac_eq_pr]
      refine le_trans ?_ hfrac'
      have h8 : (8 : ℝ) ≤ ((tP P * X.card : ℕ) : ℝ) := by
        exact_mod_cast (show 8 ≤ tP P * X.card by nlinarith)
      have : (1 : ℝ) / ((tP P * X.card : ℕ) : ℝ) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) h8
      linarith
    have hmono : ex B (fun d => (1 - r) + r * (if E0 d then 1 else 0)) ≤
        ex B (fun d => Fq P n A X (thetaS P X) s j (capL (tP P * X.card + 3)
          (outputAfter P.Ps noOracle d (encGraph (copiesGraph A X (tP P))) B))) := by
      apply ex_mono; intro c
      by_cases h0 : E0 (extendCoins c)
      · have h0' := h0
        simp only [hE0] at h0'
        have hcap : capL (tP P * X.card + 3) (outputAfter P.Ps noOracle (extendCoins c)
            (encGraph (copiesGraph A X (tP P))) B) = outputAfter P.Ps noOracle (extendCoins c)
            (encGraph (copiesGraph A X (tP P))) B := by
          unfold capL
          obtain ⟨S, ⟨hlen, _⟩, _⟩ := h0'
          rw [if_pos (by rw [hlen]; show tP P * X.card ≤ tP P * X.card + 3; omega)]
        rw [if_pos h0, hcap]; unfold Fq; rw [if_pos (Or.inr h0')]; linarith
      · rw [if_neg h0]; unfold Fq; rw [← hr]; split_ifs
        · rw [hr]; linarith
        · linarith
    have e2 : ex B (fun d => (1 - r) + r * (if E0 d then 1 else 0)) = (1 - r) + r * pr B E0 := by
      rw [ex_add, ex_const, ex_smul]; rfl
    unfold gT; rw [hs, if_neg hθa, hpow, ← hr]
    have hr0' : 0 ≤ r := by rw [hr]; exact hr0
    have hm := mul_nonneg hr0' (sub_nonneg.2 hp)
    nlinarith [hmono, e2, hm]
theorem trial_ht (hP : Ok P) (h : SPre P W n STEP A V Vs NB σ0)
    (X : Finset (Fin n)) (hSD : SparseDomain P.β P.n0 (copiesGraph A X (tP P)))
    (hX1 : 1 ≤ X.card) (hn : 2 ≤ n) (j : ℕ) (hj : j < n + 2) :
    PSHT W (STRIAL P) (fun σ => TIv P n STEP NB A X σ0 j σ ∧ σ 76 = j)
      (fun σ => TIv P n STEP NB A X σ0 (j + 1) σ ∧ σ 76 = j)
      (gT n (thetaS P X) (j + 1)) (gT n (thetaS P X) j) (P.ps.eval (tP P * n))
      (cSETUP P + (TCsp P n + cVALID P n)) := by
  have hXn : X.card ≤ n := by have := X.card_le_univ; simpa using this
  obtain ⟨B, hB⟩ : ∃ B, B = P.ps.eval (tP P * X.card) := ⟨_, rfl⟩
  obtain ⟨hR, hfrac⟩ := hP.hPs _ hSD
  have hR' : AllRunsBounded P.Ps P.qq (encGraph (copiesGraph A X (tP P))) B := by rw [hB]; exact hR
  have hfrac' : (1 : ℝ) - 1 / ((tP P * X.card : ℕ) : ℝ) ≤ coinFrac P.Ps
      (encGraph (copiesGraph A X (tP P))) B
      (IsProgressP1 P.C (softPower P.α P.k (tP P * X.card)) (copiesGraph A X (tP P))) := by
    rw [hB]; exact hfrac
  have hBle : B ≤ P.ps.eval (tP P * n) := by rw [hB]; exact peval_mono _ (Nat.mul_le_mul_left _ hXn)
  unfold STRIAL
  refine PSHT.mono (PSHT.seq (h := gT n (thetaS P X) j) (K1 := 0) (K2 := B + 0)
      (T1 := cSETUP P) (T2 := TC P P.Ps n B + cVALID P X.card)
      (setup_part h X hn j (thetaS P X)) ?_)
    (fun _ h => h) (fun _ h => h) (inv16_gT _ _ _) (inv16_gT _ _ _) (inv16_gT _ _ _)
    (inv16_gT _ _ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_ ?_
  · apply sp_psht_of_forall
    rintro σa ⟨hT, h76, h100, h101⟩
    have hCP := cpre_of h X hn j hj σa hT h100 h101
    have hcall := call_spec P hP P.Ps (Or.inl rfl) W n STEP B A X (tP P) (rg P n 16)
      (NB + j * STEP) σa hCP hR' (Fq P n A X (thetaS P X) (σa 79) j)
    refine PSHT.mono (PSHT.seq (K2 := 0) (T2 := cVALID P X.card) hcall
      (valid_part hP h X hX1 hn j B σa hT h76)) (fun _ h => h) (fun _ h => h) (inv16_gT _ _ _)
      (inv16_gT _ _ _) (Inv16.const _) (inv16_gT _ _ _) (fun _ _ => le_rfl) ?_ le_rfl le_rfl
    intro σ hσ; subst σ
    exact precall hP X hX1 j hj B (σa 79) σa hfrac' rfl
  · omega
  · have h1 : TC P P.Ps n B ≤ TCsp P n :=
      Finset.le_sup (f := TC P P.Ps n) (Finset.mem_range.2 (by omega))
    have h2 : cVALID P X.card ≤ cVALID P n := by
      unfold cVALID
      have := forCost_mono' (le_refl (tP P)) (le_refl (Ex.c (tP P)).size) (cCB_mono hXn)
      omega
    omega
end Trial
end Sp
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace Sp
section Main
variable {P : Prm} {W n STEP NB : ℕ} {A : Fin n → Fin n → Prop} {V Vs : Finset (Fin n)}
  {σ0 : ℕ → ℤ}
theorem tiv0 (h : SPre P W n STEP A V Vs NB σ0) (hn : 2 ≤ n) (σ : ℕ → ℤ)
    (hp : PREpost P n V.card A Vs σ0 σ) :
    TIv P n STEP NB A (Xs P A V.card Vs) σ0 0 (Function.update σ 76 0) := by
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e16 := rg_k P n 16; have e20 := rg_k P n 20
  have e21 := rg_k P n 21
  have hS := SZ_ge P n; have hS36 := SZ_ge36 P n
  have hNB := h.nb0
  obtain ⟨hAg, hX, ⟨x0, hx0, hS0⟩, h79⟩ := hp
  have nD : ∀ k, ¬ FXs P n NB k → σ k = σ0 k := fun k hk => hAg k (fun hd => hk (by
    have := DPRE_scr P n k hd; unfold Scr at this; unfold FXs; omega))
  refine ⟨fun k hk hx => ?_, ?_, fun a ha => ?_, fun i => ?_, ?_⟩
  · rw [Function.update_of_ne (fun e => hx (by subst e; unfold FXs; omega))]; exact nD k hx
  · rw [Function.update_of_ne (by norm_num),
      hAg 24 (fun hd => by have := DPRE_scr P n 24 hd; unfold Scr at this; omega), h.nb]; simp
  · rw [Function.update_of_ne (by omega),
      hAg a (fun hd => by have := DPRE_scr P n a hd; unfold Scr at this; omega)]
    exact h.fresh a (by omega)
  · rw [Function.update_of_ne (by omega)]; exact hX i
  · refine ⟨{x0}, fun i => ?_, by simpa using hx0, by simp, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hS0 i
    · intro x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      subst hx hy; exact h.irr _
    · rw [Function.update_of_ne (by norm_num), h79]
    · rw [Function.update_of_ne (by norm_num), h79]; simp
theorem sparse_spec' (P : Prm) (hP : Ok P) (W n STEP NB : ℕ) (A : Fin n → Fin n → Prop)
    (V Vs : Finset (Fin n)) (σ0 : ℕ → ℤ) (h : SPre P W n STEP A V Vs NB σ0) :
    PSHT W (SPARSE' P) (· = σ0) (SPost P n STEP A V NB σ0)
      (fun σ => if Big P n V σ then 1 else 0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2))
      (KS P n) (TS' P n) := by
  have hw := h.wok
  obtain ⟨hb1, hBg, hW0⟩ := wok_facts hw
  have hVn : V.card ≤ n := by have := V.card_le_univ; simpa using this
  have hbig := h.big
  have hn : 2 ≤ n := by unfold M0 at hbig; omega
  obtain ⟨hSD, h8⟩ := copies_sparse P hP A V Vs h.symm h.irr h.sub h.quarter h.big h.degen h.col3
  have hX1 : 1 ≤ (Xs P A V.card Vs).card := by unfold M0 at hbig; omega
  have hXn : (Xs P A V.card Vs).card ≤ n := by
    have := (Xs P A V.card Vs).card_le_univ; simpa using this
  have hXV : Xs P A V.card Vs ⊆ V := (Xs_sub P A V.card Vs).trans h.sub
  have h149 := rg0_ge P n hn
  have e5 := rg_k P n 5; have e21 := rg_k P n 21
  have hS36 := SZ_ge36 P n
  have hNB := h.nb0
  have hnb := n2_lt hw
  have hn4 : n + 2 + 2 < 2 ^ W := by
    have := n_le_big P n STEP
    have : 4 ≤ n * n := by nlinarith
    omega
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have hpre : PSHT W (.st (PRE P)) (· = σ0) (PREpost P n V.card A Vs σ0)
      (gT n (thetaS P (Xs P A V.card Vs)) 0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2)) 0 (cPRE P n) := by
    apply PSHT.st _ (inv16_gT _ _ _) (Inv16.const _)
    intro σ hσ; subst σ
    refine SHT.mono (pre_ht σ0 ⟨l21, l29, l30, h.m, h.mat, h.vs⟩ hVn hn hw
      (Finset.card_pos.mp (by omega))) (fun _ h => h) (fun σ hσ => ⟨hσ, ?_⟩) le_rfl
    unfold gT; split_ifs
    · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
      linarith
    · simp
  have hfor := PSHT.forL (W := W) (i := 76) (hi := .add (.v 21) (.c 2)) (body := STRIAL P)
    (P := PREpost P n V.card A Vs σ0) (n + 2)
    (fun j σ => TIv P n STEP NB A (Xs P A V.card Vs) σ0 j σ)
    (gT n (thetaS P (Xs P A V.card Vs))) (Kb := P.ps.eval (tP P * n))
    (Tb := cSETUP P + (TCsp P n + cVALID P n)) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ hp => tiv0 h hn σ hp)
    (fun j σ _ hT => by
      have s21 : σ 21 = n := by rw [hT.frame 21 (by norm_num) (by unfold FXs; omega)]; exact l21
      refine ⟨?_, ?_⟩
      · simp only [Ex.ok, Ex.eval, s21]; omega
      · simp only [Ex.eval, s21]; push_cast; ring)
    (fun j σ z hT => hT.upd 76 z (by norm_num) (by norm_num) hNB)
    (fun j => inv16_gT _ _ _)
    (fun j σ z => by unfold gT; rw [Function.update_of_ne (by norm_num)])
    (fun j hj => trial_ht hP h _ hSD hX1 hn j hj)
  have hlast : PSHT W (.st (.asg 26 (.c 1)))
      (fun σ => TIv P n STEP NB A (Xs P A V.card Vs) σ0 (n + 2) σ ∧ σ 76 = ((n + 2 : ℕ) : ℤ))
      (SPost P n STEP A V NB σ0) (fun σ => if Big P n V σ then 1 else 0)
      (gT n (thetaS P (Xs P A V.card Vs)) (n + 2)) 0 ((Ex.c 1).size + 1) := by
    apply PSHT.st _ (sp_inv16_big P n V) (inv16_gT _ _ _)
    rintro σ1 ⟨hT, _⟩
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    obtain ⟨S, hS5, hSX, hSne, hSi, h790, h79S⟩ := hT.best
    have hIS : IsSet (Function.update σ1 26 (Ex.eval σ1 (.c 1))) (rg P n 5) n S := fun x => by
      rw [Function.update_of_ne (by omega)]; exact hS5 x
    refine ⟨by norm_num, by simp [Ex.ok, hW0], ⟨fun k hk hx => ?_,
      ⟨NB + (n + 2) * STEP, ?_, by omega, le_rfl, fun a ha => ?_⟩,
      ⟨by simp [Ex.eval], S, hIS, hSne, hSX.trans hXV, hSi⟩⟩, ?_⟩
    · have hx' : ¬ FXs P n NB k := fun hf => hx (FXs_FX hf)
      rw [Function.update_of_ne (fun e => hx' (by subst e; unfold FXs; omega))]
      exact hT.frame k hk hx'
    · rw [Function.update_of_ne (by norm_num)]; exact hT.nb
    · rw [Function.update_of_ne (by omega)]; exact hT.fresh a ha
    · unfold gT
      by_cases hθ : thetaS P (Xs P A V.card Vs) ≤ ((σ1 79 : ℤ) : ℝ)
      · rw [if_pos hθ, if_pos]
        right
        refine ⟨S, hIS, ?_⟩
        apply big_of_card P hP V.card (Xs P A V.card Vs).card (tP P * (Xs P A V.card Vs).card)
          S.card h8 (Nat.mul_le_mul_left _ hXn) (by have := tP_ge P; nlinarith)
        have : ((σ1 79 : ℤ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h79S
        exact le_trans hθ this
      · rw [if_neg hθ, Nat.sub_self, pow_zero, sub_self]
        split_ifs <;> norm_num
  unfold SPARSE'
  refine PSHT.mono (PSHT.seq hpre (PSHT.seq hfor hlast)) (fun _ h => h) (fun _ h => h)
    (sp_inv16_big P n V) (sp_inv16_big P n V) (Inv16.const _) (Inv16.const _)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_ ?_
  · unfold KS; omega
  · unfold TS'; exact le_rfl
end Main
def PB (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n
theorem PB.const (c : ℕ) : PB fun _ => c := ⟨Polynomial.C c, fun n => by simp⟩
theorem PB.idn : PB fun n => n := ⟨Polynomial.X, fun n => by simp⟩
theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n + g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by simp only [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩
theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n * g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by simp only [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩
theorem PB.le {f g : ℕ → ℕ} (hg : PB g) (h : ∀ n, f n ≤ g n) : PB f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => (h n).trans (hp n)⟩
theorem PB.fc {N S T : ℕ → ℕ} (hN : PB N) (hS : PB S) (hT : PB T) :
    PB fun n => forCost (N n) (S n) (T n) :=
  PB.le (((PB.const 7).add hS).add (hN.mul ((hT.add hS).add (PB.const 9))))
    (fun n => le_of_eq (by unfold forCost; ring))
theorem TS_poly' (P : Prm) : ∃ pT : Polynomial ℕ, ∀ n, TS' P n ≤ pT.eval n := by
  have hfc1 : ∀ k : ℕ, PB fun n => forCost n 1 k := fun k => PB.fc PB.idn (PB.const 1) (PB.const k)
  have hXB : PB fun n => cXB P n :=
    PB.le ((PB.const (cXB P 0)).add (hfc1 DEGB.cost)) (fun n => by unfold cXB; omega)
  have hPRE : PB fun n => cPRE P n :=
    PB.le ((PB.const (cPRE P 0)).add (PB.fc PB.idn (PB.const 1) hXB))
      (fun n => by unfold cPRE; omega)
  have hIB : PB fun n => cIB n :=
    PB.le ((PB.const (cIB 0)).add (hfc1 JB.cost)) (fun n => by unfold cIB cM cS cIn; omega)
  have hCB : PB fun n => cCB n :=
    PB.le ((PB.const (cCB 0)).add ((PB.fc PB.idn (PB.const 1) hIB).add (hfc1 cUB)))
      (fun n => by unfold cCB cIBL cCHK cCHI cUPD; omega)
  have hVAL : PB fun n => cVALID P n :=
    PB.le ((PB.const (cVALID P 0)).add (PB.fc (PB.const (tP P)) (PB.const (Ex.c (tP P)).size) hCB))
      (fun n => by unfold cVALID; omega)
  have hps : PB fun n => P.ps.eval (tP P * n) :=
    ⟨P.ps.comp (Polynomial.C (tP P) * Polynomial.X), fun n => by simp [Polynomial.eval_comp]⟩
  have hTC : PB fun n => TCsp P n := by
    obtain ⟨c, pT, hTC⟩ := TC_poly P P.Ps
    have hpT : PB fun n => pT.eval n := ⟨pT, fun _ => le_rfl⟩
    refine PB.le (hpT.add ((PB.const c).mul (hps.add (PB.const 1)))) (fun n => ?_)
    unfold TCsp
    apply Finset.sup_le
    intro B hB
    have := Finset.mem_range.1 hB
    have h1 := hTC n B
    have h2 : c * (B + 1) ≤ c * (P.ps.eval (tP P * n) + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hall : PB fun n => TS' P n :=
    PB.le ((hPRE.add (PB.fc (PB.idn.add (PB.const 2)) (PB.const (Ex.add (.v 21) (.c 2)).size)
      ((PB.const (cSETUP P)).add (hTC.add hVAL)))).add (PB.const ((Ex.c 1).size + 1)))
      (fun n => by unfold TS'; exact le_rfl)
  exact hall
end Sp
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
def SPARSE (P : Prm) : PS := Sp.SPARSE' P
def TS (P : Prm) (n : ℕ) : ℕ := Sp.TS' P n
theorem sparse_spec (P : Prm) (hP : Ok P) (W n STEP NB : ℕ) (A : Fin n → Fin n → Prop)
    (V Vs : Finset (Fin n)) (σ0 : ℕ → ℤ) (h : SPre P W n STEP A V Vs NB σ0) :
    PSHT W (SPARSE P) (· = σ0) (SPost P n STEP A V NB σ0)
      (fun σ => if Big P n V σ then 1 else 0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2))
      (KS P n) (TS P n) :=
  Sp.sparse_spec' P hP W n STEP NB A V Vs σ0 h
theorem TS_poly (P : Prm) : ∃ pT : Polynomial ℕ, ∀ n, TS P n ≤ pT.eval n :=
  Sp.TS_poly' P
end RecGaussColoring.Main.B2R


