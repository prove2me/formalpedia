-- Prove2me | Definitions.hex_b2.hex_71.Def_RecGaussColoring_B2R_C1
-- name    : RecGaussColoring_B2R_C1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:27:45.725132+00:00
-- url     : https://prove2.me/theorems/b2719a28-6dc7-53e2-90bf-11522372d64e
-- title:
--   B2R RAM combination, part 1: layout and black-box CALL
-- statement:
--   Part 1 of the verified integer-RAM implementation of the randomized progress-to-colouring combination (Narang–Tang, Appendix B, Theorem B.2, randomized half; Blum's Lemma 1 combined with the Karger–Thorup game).
--
--   It fixes the parameter record (an oracle program $P_s$ giving randomized type-1 progress on sparse graphs, $\delta$-dense deterministic progress $P_d$, polynomials and $\beta = p/q$), the memory layout of the combined program, and the subroutine **CALL**: given a vertex set $X$ and a number $t$ of copies, it writes the graph consisting of $t$ disjoint copies of $G[X]$ at a fresh memory base, runs $P_s$ or $P_d$ on it as a black box, and copies back the (length-capped) answer. The main fact proved here is a probabilistic Hoare triple for CALL with a polynomial cost bound.
--
--   **Formalization Note** Programs are KCF structured programs (`PS`) over the CongruencyTU RAM; specifications are `PSHT` triples.
-- source:
--   Narang–Tang, STOC'27 #295, Appendix B, Theorem B.2 (p. 26); Blum 1994 Lemma 1; Karger–Motwani–Sudan / Karger–Thorup 2012 §8

import Definitions.hex_06.hex_12.Def_KCF_PT_E
import Definitions.hex_ad.hex_c8.Def_KCF_RAM_Top
import Definitions.hex_5f.hex_b8.Def_RecGaussColoring_Main_Progress

set_option maxHeartbeats 1000000

open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
structure Prm where
  α : ℝ
  β : ℝ
  k : ℕ
  C : ℝ
  n0 : ℕ
  p : ℕ
  q : ℕ
  Ps : Program
  Pd : Program
  ps : Polynomial ℕ
  pd : Polynomial ℕ
  qq : Polynomial ℕ
structure Ok (P : Prm) : Prop where
  hβ : P.β = (P.p : ℝ) / P.q
  hq : 0 < P.q
  hp : 0 < P.p
  hβ1 : P.β < 1
  hα0 : 0 < P.α
  hα1 : P.α < 1
  hC : 0 < P.C
  hPs : ∀ I : Graph3, SparseDomain P.β P.n0 I →
    AllRunsBounded P.Ps P.qq (encGraph I) (P.ps.eval I.n) ∧
    (1 : ℝ) - 1 / (I.n : ℝ) ≤
      coinFrac P.Ps (encGraph I) (P.ps.eval I.n) (IsProgressP1 P.C (softPower P.α P.k I.n) I)
  hPd : ∀ I : Graph3, DenseDomain P.β P.n0 I →
    AllRunsBounded P.Pd P.qq (encGraph I) (P.pd.eval I.n) ∧
    ∀ c : Fin (P.pd.eval I.n) → Bool,
      IsProgress P.C (softPower P.α P.k I.n) I
        (outputAfter P.Pd noOracle (extendCoins c) (encGraph I) (P.pd.eval I.n))
def tP (P : Prm) : ℕ := 8 * 4 ^ P.q
def M0 (P : Prm) : ℕ := 2 * P.n0 + 2
def SZ (P : Prm) (n : ℕ) : ℕ := (tP P + 1) * (n * n + n + 4)
def rg (P : Prm) (n k : ℕ) : ℕ := inBase (n * n + 1) + (n * n + 1) + k * SZ P n
def IsSet (σ : ℕ → ℤ) (b n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, σ (b + i.val) = if i ∈ S then 1 else 0
def IsMat (σ : ℕ → ℤ) (b n : ℕ) (A : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, σ (b + i.val * n + j.val) = if A i j then 1 else 0
def ansOf (b : ℕ) (σ : ℕ → ℤ) : List ℤ :=
  (List.range (σ b).toNat).map fun i => σ (b + 1 + i)
def capL (c : ℕ) (l : List ℤ) : List ℤ := if l.length ≤ c then l else []
def cEmb {n : ℕ} (X : Finset (Fin n)) {tt : ℕ} (a : Fin (tt * X.card)) : Fin n :=
  X.orderEmbOfFin rfl ⟨a.val % X.card, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    have h2 : a.val < tt * X.card := a.isLt
    simp [h] at h2)⟩
def copiesGraph {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt : ℕ) : Graph3 where
  n := tt * X.card
  G := SimpleGraph.fromRel fun a b => a.val / X.card = b.val / X.card ∧ A (cEmb X a) (cEmb X b)
def Lay (P : Prm) (n STEP : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 16 = (n * n + 1 : ℕ) ∧ σ 17 = inBase (n * n + 1) ∧ σ 18 = inBase (n * n + 1) + (n * n + 1) ∧
  σ 21 = n ∧ σ 25 = STEP ∧ σ 29 = SZ P n ∧ σ 30 = rg P n 0
def STEPOK (P : Prm) (n STEP : ℕ) : Prop :=
  2 ^ (P.qq.eval (3 * (tP P * n) ^ 2 + 3)) + CPof P.Ps + CPof P.Pd + (tP P * n) ^ 2 + 16 ≤ STEP
def NBmax (P : Prm) (n STEP : ℕ) : ℕ := rg P n 21 + (n * (2 * n + 3) + 1) * STEP
def WOK (P : Prm) (n STEP W : ℕ) : Prop :=
  2 ^ 64 * (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) < 2 ^ W
def CX (P : Prm) (n NB j : ℕ) : Prop :=
  (100 ≤ j ∧ j < 130) ∨ j = 20 ∨ j = 24 ∨ (rg P n 6 ≤ j ∧ j < rg P n 10) ∨ NB ≤ j
structure CPre (P : Prm) (W n STEP : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (tt XB NB : ℕ) (σ : ℕ → ℤ) : Prop where
  lay : Lay P n STEP σ
  stepok : STEPOK P n STEP
  wok : WOK P n STEP W
  symm : ∀ i j, A i j → A j i
  irr : ∀ i, ¬ A i i
  mat : IsMat σ (rg P n 0) n A
  xb : σ 100 = XB
  xbr : rg P n 10 ≤ XB ∧ XB + n ≤ rg P n 20
  xset : IsSet σ XB n X
  tt1 : σ 101 = tt
  tt2 : 1 ≤ tt ∧ tt ≤ tP P
  nb : σ 24 = NB
  nb0 : rg P n 21 ≤ NB
  nbmax : NB + STEP ≤ NBmax P n STEP
  fresh : ∀ a, NB ≤ a → σ a = 0
structure CPost (P : Prm) (Pg : Program) (n STEP B : ℕ) (A : Fin n → Fin n → Prop)
    (X : Finset (Fin n)) (tt NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  frame : ∀ j, 16 ≤ j → ¬ CX P n NB j → σ j = σ0 j
  nb : σ 24 = (NB + STEP : ℕ)
  fresh : ∀ a, NB + STEP ≤ a → σ a = 0
  card : σ 103 = X.card
  pos : ∀ a : Fin X.card, σ (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
  ans : ∃ d : Fin B → Bool, ansOf (rg P n 7) σ =
    capL (tt * X.card + 3) (outputAfter Pg noOracle (extendCoins d) (encGraph (copiesGraph A X tt)) B)
def FX (P : Prm) (n NB j : ℕ) : Prop :=
  (40 ≤ j ∧ j < 160) ∨ j = 20 ∨ j = 24 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨
    (rg P n 5 ≤ j ∧ j < rg P n 20) ∨ NB ≤ j
structure FPre (P : Prm) (W n STEP : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (NB : ℕ) (σ : ℕ → ℤ) : Prop where
  lay : Lay P n STEP σ
  stepok : STEPOK P n STEP
  wok : WOK P n STEP W
  symm : ∀ i j, A i j → A j i
  irr : ∀ i, ¬ A i i
  mat : IsMat σ (rg P n 0) n A
  vset : IsSet σ (rg P n 2) n V
  ne : V.Nonempty
  col3 : ∃ κ : Fin n → Fin 3, ∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y
  nb : σ 24 = NB
  nb0 : rg P n 21 ≤ NB
  nbmax : NB + (2 * n + 3) * STEP ≤ NBmax P n STEP
  fresh : ∀ a, NB ≤ a → σ a = 0
def FRes (P : Prm) (n : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) (σ : ℕ → ℤ) : Prop :=
  (σ 26 = 1 ∧ ∃ S : Finset (Fin n), IsSet σ (rg P n 5) n S ∧ S.Nonempty ∧ S ⊆ V ∧
      ∀ x ∈ S, ∀ y ∈ S, ¬ A x y) ∨
  (σ 26 = 3 ∧ ∃ u v : Fin n, σ 27 = (u : ℕ) ∧ σ 28 = (v : ℕ) ∧ u ≠ v ∧ u ∈ V ∧ v ∈ V ∧
      ∀ κ : Fin n → Fin 3, (∀ x ∈ V, ∀ y ∈ V, A x y → κ x ≠ κ y) → κ u = κ v)
structure FPost (P : Prm) (n STEP : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  frame : ∀ j, 16 ≤ j → ¬ FX P n NB j → σ j = σ0 j
  nb : ∃ NB' : ℕ, σ 24 = NB' ∧ NB ≤ NB' ∧ NB' ≤ NB + (2 * n + 3) * STEP ∧
    ∀ a, NB' ≤ a → σ a = 0
  res : FRes P n A V σ
def ct (P : Prm) : ℝ := (tP P : ℝ) ^ P.α * (1 + Real.log (tP P) / Real.log 2) ^ P.k
def Kc (P : Prm) : ℝ := max (max (2 * P.C) (4 * (1 + P.C))) (max (8 * P.C * ct P) (M0 P))
def Big (P : Prm) (n : ℕ) (V : Finset (Fin n)) (σ : ℕ → ℤ) : Prop :=
  σ 26 = 3 ∨ ∃ S : Finset (Fin n), IsSet σ (rg P n 5) n S ∧
    (V.card : ℝ) ≤ Kc P * softPower P.α P.k n * S.card
def KF (P : Prm) (n : ℕ) : ℕ := (n + 2) * P.ps.eval (tP P * n) + (n + 2) * P.pd.eval n
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace CallP
theorem flat_getD {α : Type*} (N : ℕ) (r : α → List ℤ) (hr : ∀ a, (r a).length = N) :
    ∀ (l : List α) (p : ℕ) (hp : p < l.length * N),
      (l.flatMap r).getD p 0 = (r (l[p / N]'(by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp at hp
        · exact (Nat.div_lt_iff_lt_mul h).2 hp))).getD (p % N) 0
  | [], p, hp => by simp at hp
  | a :: l, p, hp => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hp
      · exact h
    rw [List.flatMap_cons]
    by_cases hpN : p < N
    · rw [List.getD_append _ _ _ _ (by rw [hr]; exact hpN)]
      simp [Nat.div_eq_of_lt hpN, Nat.mod_eq_of_lt hpN]
    · rw [List.getD_append_right _ _ _ _ (by rw [hr]; omega), hr]
      have hp' : p - N < l.length * N := by
        simp only [List.length_cons] at hp; rw [Nat.add_mul] at hp; omega
      rw [flat_getD N r hr l (p - N) hp']
      have e1 : p / N = (p - N) / N + 1 := by
        conv_lhs => rw [show p = (p - N) + N by omega]
        rw [Nat.add_div_right _ hN]
      have e2 : p % N = (p - N) % N := by
        conv_lhs => rw [show p = (p - N) + N by omega]
        rw [Nat.add_mod_right]
      simp only [e1, e2, List.getElem_cons_succ]
theorem grid_getD (N : ℕ) (g : Fin N → Fin N → ℤ) (p : ℕ) (hp : p < N * N) :
    ((List.finRange N).flatMap fun i => (List.finRange N).map fun j => g i j).getD p 0 =
      g ⟨p / N, by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp at hp
        · exact (Nat.div_lt_iff_lt_mul h).2 hp⟩
        ⟨p % N, Nat.mod_lt _ (by rcases Nat.eq_zero_or_pos N with h | h
                                 · subst h; simp at hp
                                 · exact h)⟩ := by
  rw [flat_getD N _ (fun a => by simp) (List.finRange N) p (by simpa using hp)]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hp
    · exact h))]
  simp
theorem card_filter_lt_emb {n m : ℕ} (X : Finset (Fin n)) (hm : X.card = m) (a : Fin m) :
    (X.filter (· < X.orderEmbOfFin hm a)).card = a.val := by
  have e : X.filter (· < X.orderEmbOfFin hm a) =
      (Finset.univ.filter (· < a)).map (X.orderEmbOfFin hm).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, hlt⟩
      have : y ∈ Set.range (X.orderEmbOfFin hm) := by rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨b, rfl⟩ := this
      exact ⟨b, (X.orderEmbOfFin hm).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (X.orderEmbOfFin hm).lt_iff_lt.2 hb⟩
  rw [e, Finset.card_map, show Finset.univ.filter (· < a) = Finset.Iio a by ext; simp]
  exact Fin.card_Iio a
theorem emb_of_mem {n m : ℕ} (X : Finset (Fin n)) (hm : X.card = m) (x : Fin n) (hx : x ∈ X)
    (h : (X.filter (· < x)).card < m) :
    X.orderEmbOfFin hm ⟨(X.filter (· < x)).card, h⟩ = x := by
  have : x ∈ Set.range (X.orderEmbOfFin hm) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨b, rfl⟩ := this
  congr 1; ext; simp [card_filter_lt_emb]
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
theorem bitSize_cons (z : ℤ) (l : List ℤ) : bitSize (z :: l) = (1 + Nat.size z.natAbs) + bitSize l := by
  simp [bitSize]
theorem bitSize_01 : ∀ l : List ℤ, (∀ z ∈ l, z.natAbs ≤ 1) → bitSize l ≤ 2 * l.length
  | [], _ => by simp [bitSize]
  | z :: l, h => by
    rw [bitSize_cons]
    have h1 := bitSize_01 l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h2 : Nat.size z.natAbs ≤ 1 := Nat.size_le.2 (by have := h z (by simp); omega)
    simp only [List.length_cons]; omega
theorem encGraph_eq (I : Graph3) : encGraph I = (I.n : ℤ) :: ((List.finRange I.n).flatMap fun i =>
    (List.finRange I.n).map fun j => if I.G.Adj i j then 1 else 0) := by
  unfold encGraph; congr
theorem encGraph_length (I : Graph3) : (encGraph I).length = I.n * I.n + 1 := by
  rw [encGraph_eq]; simp
theorem bitSize_encGraph (I : Graph3) : bitSize (encGraph I) ≤ 3 * I.n ^ 2 + 3 := by
  rw [encGraph_eq, bitSize_cons]
  have h1 : Nat.size (I.n : ℤ).natAbs ≤ I.n := by
    rw [Int.natAbs_natCast]; exact Nat.size_le.2 (Nat.lt_two_pow_self)
  have h2 := bitSize_01 ((List.finRange I.n).flatMap fun i =>
    (List.finRange I.n).map fun j => if I.G.Adj i j then (1 : ℤ) else 0) (by
      intro z hz
      simp only [List.mem_flatMap, List.mem_map] at hz
      obtain ⟨i, _, j, _, rfl⟩ := hz
      split_ifs <;> simp)
  simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul] at h2
  nlinarith
theorem encGraph_getD (I : Graph3) (a b : ℕ) (ha : a < I.n) (hb : b < I.n) :
    (encGraph I).getD (1 + (a * I.n + b)) 0 = if I.G.Adj ⟨a, ha⟩ ⟨b, hb⟩ then 1 else 0 := by
  rw [encGraph_eq, show 1 + (a * I.n + b) = (a * I.n + b) + 1 by omega, List.getD_cons_succ]
  have hp : a * I.n + b < I.n * I.n := by nlinarith
  rw [grid_getD I.n _ _ hp]
  have e1 : (a * I.n + b) / I.n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]; simp
  have e2 : (a * I.n + b) % I.n = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp only [e1, e2]
theorem encGraph_getD0 (I : Graph3) : (encGraph I).getD 0 0 = I.n := by
  rw [encGraph_eq]; simp
theorem copies_adj {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i) (a b : Fin (tt * X.card)) (hm : 0 < X.card) :
    (copiesGraph A X tt).G.Adj a b ↔ a.val / X.card = b.val / X.card ∧
      A (X.orderEmbOfFin rfl ⟨a.val % X.card, Nat.mod_lt _ hm⟩)
        (X.orderEmbOfFin rfl ⟨b.val % X.card, Nat.mod_lt _ hm⟩) := by
  have hc : ∀ c : Fin (tt * X.card), cEmb X c = X.orderEmbOfFin rfl ⟨c.val % X.card, Nat.mod_lt _ hm⟩ :=
    fun c => rfl
  simp only [copiesGraph, SimpleGraph.fromRel_adj, hc]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, symm _ _ h.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, Or.inl ⟨h1, h2⟩⟩
    subst e; exact irr _ h2
theorem copies_entry {n : ℕ} (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt : ℕ)
    (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i) (a b : ℕ) (ha : a < tt * X.card)
    (hb : b < tt * X.card) (hm : 0 < X.card) :
    (encGraph (copiesGraph A X tt)).getD (1 + (a * (tt * X.card) + b)) 0 =
      if a / X.card = b / X.card then
        (if A (X.orderEmbOfFin rfl ⟨a % X.card, Nat.mod_lt _ hm⟩)
          (X.orderEmbOfFin rfl ⟨b % X.card, Nat.mod_lt _ hm⟩) then 1 else 0) else 0 := by
  have := encGraph_getD (copiesGraph A X tt) a b ha hb
  erw [this]
  have h := copies_adj A X tt symm irr ⟨a, ha⟩ ⟨b, hb⟩ hm
  simp only at h
  split_ifs with hx h1 h2 h1' h2'
  · rfl
  · exact absurd (h.1 hx).2 h2
  · exact absurd (h.1 hx).1 h1
  · exact absurd (h.2 ⟨h1', h2'⟩) hx
  · rfl
  · rfl
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def ENUM0 : St := .asg 103 (.c 0)
def BODYE : St := St.ifEq (.rd (.add (.v 100) (.v 102))) (.c 1)
  (.seq (.wr (.add (.add (.v 30) (.mul (.c 6) (.v 29))) (.v 103)) (.v 102))
    (.asg 103 (.add (.v 103) (.c 1)))) .skip
def ENUM : St := St.forL 102 (.v 21) BODYE
def SETUP : St := .seq (.asg 104 (.mul (.v 101) (.v 103))) (.seq (.asg 107 (.v 24))
  (.seq (.asg 24 (.add (.v 24) (.v 25)))
  (.seq (.wr (.v 107) (.add (.mul (.v 104) (.v 104)) (.c 1))) (.wr (.add (.v 107) (.c 1)) (.v 104)))))
def POSA (r : ℕ) : Ex := .rd (.add (.add (.v 30) (.mul (.c 6) (.v 29))) (.mod (.v r) (.v 103)))
def ADDR : Ex := .add (.add (.add (.v 107) (.c 2)) (.mul (.v 105) (.v 104))) (.v 106)
def BODYB : St := St.ifEq (.div (.v 105) (.v 103)) (.div (.v 106) (.v 103))
   (.wr ADDR (.rd (.add (.add (.v 30) (.mul (POSA 105) (.v 21))) (POSA 106)))) (.wr ADDR (.c 0))
def BUILD : St := St.forL 105 (.v 104) (St.forL 106 (.v 104) BODYB)
def PREP : St := .seq (.seq ENUM0 ENUM) (.seq SETUP (.seq BUILD (.asg 20 (.v 107))))
def RA : Ex := .add (.v 30) (.mul (.c 7) (.v 29))
def COPY0 : St := .seq (.asg 109 (.c 0)) (.seq (St.ifLe (.c 1) (.rd (.v 107))
  (St.ifLe (.rd (.v 107)) (.add (.v 104) (.c 3)) (.asg 109 (.rd (.v 107))))) (.wr RA (.v 109)))
def COPYL : St := St.forL 110 (.v 109)
  (.wr (.add (.add RA (.c 1)) (.v 110)) (.rd (.add (.add (.v 107) (.c 1)) (.v 110))))
def COPY : St := .seq COPY0 COPYL
def Fr (σ0 : ℕ → ℤ) (S : ℕ → Prop) (σ : ℕ → ℤ) : Prop := ∀ j, 16 ≤ j → ¬ S j → σ j = σ0 j
theorem rg_eq (P : Prm) (n k : ℕ) : rg P n k = rg P n 0 + k * SZ P n := by
  unfold rg; ring
theorem rg0_ge (P : Prm) (n : ℕ) : 81 ≤ rg P n 0 := by
  unfold rg inBase; omega
theorem rg0_eq (P : Prm) (n : ℕ) : rg P n 0 = 17 * (n * n) + 81 := by
  unfold rg inBase; ring
theorem SZ_ge1 (P : Prm) (n : ℕ) : n * n + n + 4 ≤ SZ P n := by
  unfold SZ; nlinarith
theorem SZ_ge2 (P : Prm) (n : ℕ) : tP P * n + 4 ≤ SZ P n := by
  unfold SZ; nlinarith
theorem SZ_ge3 (P : Prm) (n : ℕ) : 36 ≤ SZ P n := by
  unfold SZ tP
  have : 1 ≤ 4 ^ P.q := Nat.one_le_pow _ _ (by norm_num)
  nlinarith
theorem card_le (n : ℕ) (X : Finset (Fin n)) : X.card ≤ n := by
  simpa using Finset.card_le_univ X
theorem NBmax_ge (P : Prm) (n STEP : ℕ) : STEP ≤ NBmax P n STEP := by
  unfold NBmax
  have : STEP ≤ (n * (2 * n + 3) + 1) * STEP := Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem wok_big {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) : 1000 * (NBmax P n STEP + 1) < 2 ^ W := by
  unfold WOK at h
  have h1 : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by positivity)
  have h2 : (1000 : ℕ) ≤ 2 ^ 64 := by norm_num
  calc 1000 * (NBmax P n STEP + 1) ≤ 2 ^ 64 * (NBmax P n STEP + 1) * 1 := by
        rw [mul_one]; exact Nat.mul_le_mul_right _ h2
    _ ≤ 2 ^ 64 * (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) :=
        Nat.mul_le_mul_left _ h1
    _ < 2 ^ W := h
theorem N_le {P : Prm} {n : ℕ} (X : Finset (Fin n)) {tt : ℕ} (htt : tt ≤ tP P) :
    tt * X.card ≤ tP P * n := Nat.mul_le_mul htt (card_le n X)
theorem NN_le {P : Prm} {n STEP : ℕ} (X : Finset (Fin n)) {tt : ℕ} (htt : tt ≤ tP P)
    (hs : STEPOK P n STEP) : (tt * X.card) * (tt * X.card) + 16 ≤ STEP := by
  unfold STEPOK at hs
  generalize 2 ^ Polynomial.eval (3 * (tP P * n) ^ 2 + 3) P.qq = E at hs
  have h1 := N_le X htt
  have : (tt * X.card) * (tt * X.card) ≤ (tP P * n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
  omega
def cnt {n : ℕ} (X : Finset (Fin n)) (i : ℕ) : ℕ := (X.filter (fun x => x.val < i)).card
theorem cnt_zero {n : ℕ} (X : Finset (Fin n)) : cnt X 0 = 0 := by simp [cnt]
theorem cnt_all {n : ℕ} (X : Finset (Fin n)) : cnt X n = X.card := by
  unfold cnt; congr 1; ext x; simp
theorem cnt_succ_mem {n : ℕ} (X : Finset (Fin n)) (j : ℕ) (hj : j < n) (hx : (⟨j, hj⟩ : Fin n) ∈ X) :
    cnt X (j + 1) = cnt X j + 1 := by
  unfold cnt
  have e : X.filter (fun x => x.val < j + 1) = insert ⟨j, hj⟩ (X.filter (fun x => x.val < j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x.val = j
      · left; ext; exact h
      · right; exact ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hx, by simp⟩
      · exact ⟨h1, by omega⟩
  rw [e, Finset.card_insert_of_notMem (by simp)]
theorem cnt_succ_nmem {n : ℕ} (X : Finset (Fin n)) (j : ℕ) (hj : j < n) (hx : (⟨j, hj⟩ : Fin n) ∉ X) :
    cnt X (j + 1) = cnt X j := by
  unfold cnt
  congr 1; ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    have : x = ⟨j, hj⟩ := by ext; simp; omega
    exact hx (this ▸ h1)
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
theorem cnt_lt {n : ℕ} (X : Finset (Fin n)) (j : ℕ) (hj : j < n) (hx : (⟨j, hj⟩ : Fin n) ∈ X) :
    cnt X j < X.card := by
  unfold cnt
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hx
  simp at this
theorem cnt_le {n : ℕ} (X : Finset (Fin n)) (j : ℕ) : cnt X j ≤ X.card :=
  Finset.card_le_card (Finset.filter_subset _ _)
theorem emb_cnt {n : ℕ} (X : Finset (Fin n)) (j : ℕ) (hj : j < n) (hx : (⟨j, hj⟩ : Fin n) ∈ X) :
    ((X.orderEmbOfFin rfl ⟨cnt X j, cnt_lt X j hj hx⟩ : Fin n) : ℕ) = j := by
  have e : X.filter (· < (⟨j, hj⟩ : Fin n)) = X.filter (fun x => x.val < j) := by
    ext x; simp [Fin.lt_def]
  have h2 := emb_of_mem X rfl ⟨j, hj⟩ hx (by rw [e]; exact cnt_lt X j hj hx)
  have e2 : (⟨(X.filter (· < (⟨j, hj⟩ : Fin n))).card, by rw [e]; exact cnt_lt X j hj hx⟩ : Fin X.card) =
      ⟨cnt X j, cnt_lt X j hj hx⟩ := by ext; simp only [cnt]; rw [e]
  rw [e2] at h2; rw [h2]
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def ES (P : Prm) (n : ℕ) (j : ℕ) : Prop := j = 102 ∨ j = 103 ∨ (rg P n 6 ≤ j ∧ j < rg P n 6 + n)
def EInv (P : Prm) (n : ℕ) (X : Finset (Fin n)) (σ0 : ℕ → ℤ) (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr σ0 (ES P n) σ ∧ σ 103 = cnt X i ∧
  ∀ a : Fin X.card, a.val < cnt X i → σ (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
set_option maxHeartbeats 10000000 in
theorem bodyE_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (j : ℕ) (hj : j < n) :
    SHT W BODYE (fun σ => EInv P n X σ0 j σ ∧ σ 102 = j)
      (fun σ => EInv P n X σ0 (j + 1) σ ∧ σ 102 = j) BODYE.cost := by
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ ⟨⟨hfr, h103, hpos⟩, h102⟩
  have hrg6 := rg_eq P n 6
  have hrg10 := rg_eq P n 10
  have hrg20 := rg_eq P n 20
  have hrg21 := rg_eq P n 21
  have hb0 := rg0_ge P n
  have hSZ := SZ_ge1 P n
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hxb := h.xbr
  have hnb := h.nbmax
  have hnb0 := h.nb0
  have hcl := cnt_le X j
  have hcard := card_le n X
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have e100 : σ 100 = XB := by rw [hfr 100 (by norm_num) (by simp [ES]; omega)]; exact h.xb
  have e30 : σ 30 = (rg P n 0 : ℕ) := by rw [hfr 30 (by norm_num) (by simp [ES]; omega)]; exact l30
  have e29 : σ 29 = (SZ P n : ℕ) := by rw [hfr 29 (by norm_num) (by simp [ES]; omega)]; exact l29
  have ex : σ (XB + j) = if (⟨j, hj⟩ : Fin n) ∈ X then 1 else 0 := by
    rw [hfr _ (by omega) (by simp [ES]; omega)]; exact h.xset ⟨j, hj⟩
  have et : ((XB : ℤ) + (j : ℤ)).toNat = XB + j := by
    rw [show ((XB : ℤ) + (j : ℤ)) = ((XB + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have ep : ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (cnt X j : ℤ)).toNat = rg P n 6 + cnt X j := by
    rw [show ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (cnt X j : ℤ)) = ((rg P n 6 + cnt X j : ℕ) : ℤ) by
      rw [hrg6]; push_cast; ring, Int.toNat_natCast]
  simp only [BODYE, St.ifEq, wp, Ex.ok, Ex.eval, e100, h102, et, ex, h103, e30, e29, ep]
  have hW1 : (1 : ℤ).natAbs < 2 ^ W := by rw [show (1 : ℤ).natAbs = 1 from rfl]; omega
  have hW6 : (6 : ℤ).natAbs < 2 ^ W := by rw [show (6 : ℤ).natAbs = 6 from rfl]; omega
  have hXj : ((XB : ℤ) + (j : ℤ)).natAbs < 2 ^ W := by omega
  by_cases hm : (⟨j, hj⟩ : Fin n) ∈ X
  · have hc1 := cnt_succ_mem X j hj hm
    have hcl2 := cnt_lt X j hj hm
    have hemb : ∀ h' : cnt X j < X.card, ((X.orderEmbOfFin rfl ⟨cnt X j, h'⟩ : Fin n) : ℕ) = j :=
      fun _ => emb_cnt X j hj hm
    simp only [if_pos hm, EInv, hc1]
    clear ex
    generalize cnt X j = c at *
    have hu103 : Function.update σ (rg P n 6 + c) (j : ℤ) 103 = (c : ℤ) := by
      rw [Function.update_of_ne (by omega)]; exact h103
    simp only [hu103]
    refine ⟨⟨⟨by norm_num, by norm_num, hXj⟩, by omega⟩, hW1, fun _ => ?_, fun h => absurd (by norm_num) h⟩
    refine ⟨hW1, ⟨⟨by norm_num, by norm_num, hXj⟩, by omega⟩, fun _ => ?_, fun h => absurd le_rfl h⟩
    have q1 : ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ)).natAbs < 2 ^ W := by omega
    have q2 : ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (c : ℤ)).natAbs < 2 ^ W := by omega
    have q3 : (6 * (SZ P n : ℤ)).natAbs < 2 ^ W := by omega
    have q4 : ((c : ℤ) + 1).natAbs < 2 ^ W := by omega
    have q5 : (16 : ℤ) ≤ (rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (c : ℤ) := by omega
    refine ⟨⟨⟨by norm_num, ⟨hW6, by norm_num, q3⟩, q1⟩, by norm_num, q2⟩, by norm_num, q5, by norm_num,
      ⟨by norm_num, hW1, q4⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> clear q1 q2 q3 q4 q5
    · intro k hk hS
      simp only [ES, not_or, not_and, not_lt] at hS
      rw [Function.update_of_ne hS.2.1, Function.update_of_ne (show k ≠ rg P n 6 + c by omega)]
      exact hfr k hk (by simp only [ES, not_or, not_and, not_lt]; exact hS)
    · rw [Function.update_self]; push_cast; ring
    · have hr6 : 105 ≤ rg P n 6 := by omega
      rintro ⟨av, hav⟩ ha
      simp only at ha ⊢
      rw [Function.update_of_ne (show rg P n 6 + av ≠ 103 by omega)]
      by_cases hac : av = c
      · subst hac
        rw [Function.update_self, hemb hcl2]
      · rw [Function.update_of_ne (show rg P n 6 + av ≠ rg P n 6 + c by omega)]
        exact hpos ⟨av, hav⟩ (by simp only; omega)
    · rw [Function.update_of_ne (show (102 : ℕ) ≠ 103 by norm_num),
        Function.update_of_ne (show (102 : ℕ) ≠ rg P n 6 + c by omega)]; exact h102
  · have hc1 := cnt_succ_nmem X j hj hm
    simp only [if_neg hm]
    refine ⟨⟨⟨by norm_num, by norm_num, hXj⟩, by omega⟩, hW1, fun _ => ⟨hW1, ⟨⟨by norm_num, by norm_num,
      hXj⟩, by omega⟩, fun h => absurd h (by norm_num), fun _ => ⟨⟨hfr, by rw [hc1]; exact h103,
      by rw [hc1]; exact hpos⟩, trivial⟩⟩, fun h => absurd (by norm_num) h⟩
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
theorem enum_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) :
    SHT W (.seq ENUM0 ENUM) (· = σ0) (fun σ => EInv P n X σ0 n σ ∧ σ 102 = n)
      (2 + forCost n 1 BODYE.cost) := by
  have hrg6 := rg_eq P n 6
  have hb0 := rg0_ge P n
  have hSZ := SZ_ge1 P n
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hl21 := h.lay.2.2.2.1
  have hnb0 := h.nb0
  have hrg21 := rg_eq P n 21
  have h1 : SHT W ENUM0 (· = σ0) (· = Function.update σ0 103 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, by simp [Ex.ok], rfl⟩
  have h2 : SHT W ENUM (· = Function.update σ0 103 0) (fun σ => EInv P n X σ0 n σ ∧ σ 102 = n)
      (forCost n 1 BODYE.cost) := by
    apply SHT.forL n (EInv P n X σ0) (by norm_num) (by simp [Ex.depth]) (by omega)
    · rintro σ rfl
      refine ⟨fun k hk hS => ?_, ?_, fun a ha => absurd ha (by simp [cnt_zero])⟩
      · simp only [ES, not_or] at hS
        rw [Function.update_of_ne hS.1, Function.update_of_ne hS.2.1]
      · rw [Function.update_of_ne (by norm_num), Function.update_self, cnt_zero]; rfl
    · rintro j σ _ ⟨hfr, _, _⟩
      refine ⟨by simp [Ex.ok], ?_⟩
      simp only [Ex.eval]
      rw [hfr 21 (by norm_num) (by simp only [ES]; omega)]; exact hl21
    · rintro j σ z ⟨hfr, h103, hpos⟩
      refine ⟨fun k hk hS => ?_, ?_, fun a ha => ?_⟩
      · simp only [ES, not_or] at hS
        rw [Function.update_of_ne hS.1]; exact hfr k hk (by simp only [ES, not_or]; exact hS)
      · rw [Function.update_of_ne (by norm_num)]; exact h103
      · rw [Function.update_of_ne (show rg P n 6 + a.val ≠ 102 by omega)]; exact hpos a ha
    · intro j hj
      exact bodyE_ht h j hj
  exact SHT.seq h1 h2
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def SS (P : Prm) (n NB : ℕ) (j : ℕ) : Prop :=
  ES P n j ∨ j = 104 ∨ j = 107 ∨ j = 24 ∨ j = NB ∨ j = NB + 1
structure SP (P : Prm) (n STEP : ℕ) (X : Finset (Fin n)) (tt NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  fr : Fr σ0 (SS P n NB) σ
  c103 : σ 103 = X.card
  pos : ∀ a : Fin X.card, σ (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
  c104 : σ 104 = (tt * X.card : ℕ)
  c107 : σ 107 = NB
  c24 : σ 24 = (NB + STEP : ℕ)
  cNB : σ NB = ((tt * X.card) * (tt * X.card) + 1 : ℕ)
  cNB1 : σ (NB + 1) = (tt * X.card : ℕ)
  z : ∀ a, NB + 2 ≤ a → σ a = 0
set_option maxHeartbeats 10000000 in
theorem setup_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) :
    SHT W SETUP (fun σ => EInv P n X σ0 n σ ∧ σ 102 = n) (SP P n STEP X tt NB σ0) SETUP.cost := by
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ ⟨⟨hfr, h103, hpos⟩, h102⟩
  rw [cnt_all] at h103 hpos
  have hrg6 := rg_eq P n 6
  have hrg21 := rg_eq P n 21
  have hb0 := rg0_ge P n
  have hSZ := SZ_ge1 P n
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hnb0 := h.nb0
  have hcard := card_le n X
  have hNN := NN_le X h.tt2.2 h.stepok
  have hN := N_le X h.tt2.2
  have hN1 : tt * X.card ≤ STEP := by nlinarith
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have e101 : σ 101 = tt := by rw [hfr 101 (by norm_num) (by simp [ES]; omega)]; exact h.tt1
  have e24 : σ 24 = NB := by rw [hfr 24 (by norm_num) (by simp [ES]; omega)]; exact h.nb
  have e25 : σ 25 = STEP := by rw [hfr 25 (by norm_num) (by simp [ES]; omega)]; exact l25
  have hSZ3 := SZ_ge3 P n
  have n107 : ¬ (107 = NB) := by omega
  have n104 : ¬ (104 = NB) := by omega
  have t1 : ((NB : ℤ) + 1).toNat = NB + 1 := by
    rw [show ((NB : ℤ) + 1) = ((NB + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  simp only [SETUP, wp, Ex.ok, Ex.eval, Function.update_apply, e101, h103, e24, e25, Nat.reduceEqDiff,
    reduceIte, Int.toNat_natCast, n107, n104, if_false, t1]
  clear t1
  have q1 : ((tt : ℤ) * (X.card : ℤ)).natAbs < 2 ^ W := by
    rw [show ((tt : ℤ) * (X.card : ℤ)) = ((tt * X.card : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  have q2 : ((NB : ℤ) + (STEP : ℤ)).natAbs < 2 ^ W := by
    rw [show ((NB : ℤ) + (STEP : ℤ)) = ((NB + STEP : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  have q3 : ((tt : ℤ) * (X.card : ℤ) * ((tt : ℤ) * (X.card : ℤ))).natAbs < 2 ^ W := by
    rw [show ((tt : ℤ) * (X.card : ℤ) * ((tt : ℤ) * (X.card : ℤ))) = ((tt * X.card * (tt * X.card) : ℕ) : ℤ)
      by push_cast; ring, Int.natAbs_natCast]
    omega
  have q4 : ((tt : ℤ) * (X.card : ℤ) * ((tt : ℤ) * (X.card : ℤ)) + 1).natAbs < 2 ^ W := by
    rw [show ((tt : ℤ) * (X.card : ℤ) * ((tt : ℤ) * (X.card : ℤ)) + 1) =
      ((tt * X.card * (tt * X.card) + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  have q5 : ((NB : ℤ) + 1).natAbs < 2 ^ W := by
    rw [show ((NB : ℤ) + 1) = ((NB + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  have hW1 : (1 : ℤ).natAbs < 2 ^ W := by rw [show (1 : ℤ).natAbs = 1 from rfl]; omega
  refine ⟨by norm_num, ⟨by norm_num, by norm_num, q1⟩, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, q2⟩, by norm_num, ⟨⟨by norm_num, by norm_num, q3⟩, hW1, q4⟩, by omega,
    ⟨by norm_num, hW1, q5⟩, by norm_num, by omega, ?_⟩
  clear q1 q2 q3 q4 q5 hW1
  constructor
  · intro j hj hS
    simp only [SS, ES, not_or, not_and, not_lt] at hS
    simp (disch := omega) only [upd_ne]
    exact hfr j hj (by simp only [ES, not_or, not_and, not_lt]; omega)
  · simp (disch := omega) only [upd_ne]; exact h103
  · intro a
    have := a.isLt
    simp (disch := omega) only [upd_ne]; exact hpos a this
  · simp (disch := omega) only [upd_ne, upd_eq]; push_cast; ring
  · simp (disch := omega) only [upd_ne, upd_eq]
  · simp (disch := omega) only [upd_ne, upd_eq]; push_cast; ring
  · simp (disch := omega) only [upd_ne, upd_eq]; push_cast; ring
  · simp (disch := omega) only [upd_ne, upd_eq]; push_cast; ring
  · intro a ha
    simp (disch := omega) only [upd_ne]
    rw [hfr a (by omega) (by simp only [ES, not_or, not_and, not_lt]; omega)]
    exact h.fresh a (by omega)
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def BS (NB : ℕ) (j : ℕ) : Prop := j = 105 ∨ j = 106 ∨ NB ≤ j
def Bld (y : List ℤ) (N NB : ℕ) (σS : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr σS (BS NB) σ ∧ σ NB = (N * N + 1 : ℕ) ∧ σ (NB + 1) = (N : ℕ) ∧
    (∀ p, p < k → σ (NB + 2 + p) = y.getD (1 + p) 0) ∧ ∀ j, NB + 2 + k ≤ j → σ j = 0
theorem bld_step {y : List ℤ} {N NB : ℕ} {σS : ℕ → ℤ} {k : ℕ} {σ σ' : ℕ → ℤ}
    (h : Bld y N NB σS k σ) (hNB : 106 < NB)
    (hag : ∀ j, j ≠ NB + 2 + k → σ' j = σ j) (hv : σ' (NB + 2 + k) = y.getD (1 + k) 0) :
    Bld y N NB σS (k + 1) σ' := by
  obtain ⟨hfr, h0, h1, hp, hz⟩ := h
  refine ⟨fun j hj hS => ?_, ?_, ?_, fun p hp' => ?_, fun j hj => ?_⟩
  · simp only [BS, not_or, not_le] at hS
    rw [hag j (by omega)]; exact hfr j hj (by simp only [BS, not_or, not_le]; exact hS)
  · rw [hag NB (by omega)]; exact h0
  · rw [hag (NB + 1) (by omega)]; exact h1
  · by_cases e : p = k
    · subst e; exact hv
    · rw [hag _ (by omega)]; exact hp p (by omega)
  · rw [hag j (by omega)]; exact hz j (by omega)
theorem bld_upd {y : List ℤ} {N NB : ℕ} {σS : ℕ → ℤ} {k : ℕ} {σ : ℕ → ℤ}
    (h : Bld y N NB σS k σ) (hNB : 106 < NB) (r : ℕ) (hr : r = 105 ∨ r = 106) (z : ℤ) :
    Bld y N NB σS k (Function.update σ r z) := by
  obtain ⟨hfr, h0, h1, hp, hz⟩ := h
  refine ⟨fun j hj hS => ?_, ?_, ?_, fun p hp' => ?_, fun j hj => ?_⟩
  · simp only [BS, not_or, not_le] at hS
    rw [Function.update_of_ne (by omega)]; exact hfr j hj (by simp only [BS, not_or, not_le]; exact hS)
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact h1
  · rw [Function.update_of_ne (by omega)]; exact hp p hp'
  · rw [Function.update_of_ne (by omega)]; exact hz j hj
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
theorem okB (a b N m n NB SZv rg0 ST M W e1 e2 : ℕ) (hm : 0 < m) (ha : a < N) (hb : b < N)
    (hNN : N * N + 16 ≤ ST) (hNBS : NB + ST ≤ M) (hrg : rg0 + 21 * SZv ≤ NB) (hSZ : n * n + n + 4 ≤ SZv)
    (hmn : m ≤ n) (he1 : e1 < n) (he2 : e2 < n) (hr0 : 81 ≤ rg0) (hW : 1000 * (M + 1) < 2 ^ W) :
    (((a / m : ℕ) : ℤ)).natAbs < 2 ^ W ∧ (((b / m : ℕ) : ℤ)).natAbs < 2 ^ W ∧
    ((NB : ℤ) + 2).natAbs < 2 ^ W ∧ ((a : ℤ) * (N : ℤ)).natAbs < 2 ^ W ∧
    ((NB : ℤ) + 2 + (a : ℤ) * (N : ℤ)).natAbs < 2 ^ W ∧
    ((NB : ℤ) + 2 + (a : ℤ) * (N : ℤ) + (b : ℤ)).natAbs < 2 ^ W ∧
    (6 * (SZv : ℤ)).natAbs < 2 ^ W ∧ ((rg0 : ℤ) + 6 * (SZv : ℤ)).natAbs < 2 ^ W ∧
    ((a : ℤ) % (m : ℤ)).natAbs < 2 ^ W ∧ ((b : ℤ) % (m : ℤ)).natAbs < 2 ^ W ∧
    ((rg0 : ℤ) + 6 * (SZv : ℤ) + (a : ℤ) % (m : ℤ)).natAbs < 2 ^ W ∧
    ((rg0 : ℤ) + 6 * (SZv : ℤ) + (b : ℤ) % (m : ℤ)).natAbs < 2 ^ W ∧
    (16 : ℤ) ≤ (rg0 : ℤ) + 6 * (SZv : ℤ) + (a : ℤ) % (m : ℤ) ∧
    (16 : ℤ) ≤ (rg0 : ℤ) + 6 * (SZv : ℤ) + (b : ℤ) % (m : ℤ) ∧
    ((e1 : ℤ) * (n : ℤ)).natAbs < 2 ^ W ∧ ((rg0 : ℤ) + (e1 : ℤ) * (n : ℤ)).natAbs < 2 ^ W ∧
    ((rg0 : ℤ) + (e1 : ℤ) * (n : ℤ) + (e2 : ℤ)).natAbs < 2 ^ W ∧
    (16 : ℤ) ≤ (rg0 : ℤ) + (e1 : ℤ) * (n : ℤ) + (e2 : ℤ) ∧
    (16 : ℤ) ≤ (NB : ℤ) + 2 + (a : ℤ) * (N : ℤ) + (b : ℤ) ∧ 0 < 2 ^ W ∧ 2 < 2 ^ W ∧ 6 < 2 ^ W := by
  have c1 : (a : ℤ) * (N : ℤ) = ((a * N : ℕ) : ℤ) := by push_cast; ring
  have c2 : (e1 : ℤ) * (n : ℤ) = ((e1 * n : ℕ) : ℤ) := by push_cast; ring
  have c3 : (a : ℤ) % (m : ℤ) = ((a % m : ℕ) : ℤ) := (Int.natCast_mod a m).symm
  have c4 : (b : ℤ) % (m : ℤ) = ((b % m : ℕ) : ℤ) := (Int.natCast_mod b m).symm
  have c5 := Nat.div_le_self a m
  have c6 := Nat.div_le_self b m
  have c7 : a * N + b < N * N := by nlinarith
  have c8 : N ≤ N * N + 16 := by nlinarith
  have c9 : e1 * n + e2 < n * n := by nlinarith
  have c10 := Nat.mod_lt a hm
  have c11 := Nat.mod_lt b hm
  rw [c1, c2, c3, c4]
  generalize a / m = qa at *
  generalize b / m = qb at *
  generalize a * N = aN at *
  generalize e1 * n = en at *
  generalize a % m = am at *
  generalize b % m = bm at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
set_option maxHeartbeats 20000000 in
theorem bodyB_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) {σS : ℕ → ℤ}
    (hS : SP P n STEP X tt NB σ0 σS) (a b : ℕ) (ha : a < tt * X.card) (hb : b < tt * X.card) :
    SHT W BODYB
      (fun σ => (Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (a * (tt * X.card) + b) σ ∧
        σ 105 = a) ∧ σ 106 = b)
      (fun σ => (Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (a * (tt * X.card) + (b + 1)) σ ∧
        σ 105 = a) ∧ σ 106 = b) BODYB.cost := by
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ ⟨⟨hB, h105⟩, h106⟩
  have hm : 0 < X.card := by
    rcases Nat.eq_zero_or_pos X.card with h0 | h0
    · simp [h0] at ha
    · exact h0
  have hrg6 := rg_eq P n 6
  have hrg21 := rg_eq P n 21
  have hrg1 := rg_eq P n 1
  have hb0 := rg0_ge P n
  have hSZ := SZ_ge1 P n
  have hSZ3 := SZ_ge3 P n
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hnb0 := h.nb0
  have hcard := card_le n X
  have hNN := NN_le X h.tt2.2 h.stepok
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have gS : ∀ j, 16 ≤ j → j < NB → j ≠ 105 → j ≠ 106 → σ j = σS j :=
    fun j hj hj2 h1 h2 => hB.1 j hj (by simp only [BS]; omega)
  have g0 : ∀ j, 16 ≤ j → ¬ SS P n NB j → σS j = σ0 j := hS.fr
  have e103 : σ 103 = X.card := (gS 103 (by norm_num) (by omega) (by norm_num) (by norm_num)).trans hS.c103
  have e104 : σ 104 = (tt * X.card : ℕ) :=
    (gS 104 (by norm_num) (by omega) (by norm_num) (by norm_num)).trans hS.c104
  have e107 : σ 107 = NB := (gS 107 (by norm_num) (by omega) (by norm_num) (by norm_num)).trans hS.c107
  have e30 : σ 30 = (rg P n 0 : ℕ) := by
    rw [gS 30 (by norm_num) (by omega) (by norm_num) (by norm_num),
      g0 30 (by norm_num) (by simp only [SS, ES]; omega)]; exact l30
  have e29 : σ 29 = (SZ P n : ℕ) := by
    rw [gS 29 (by norm_num) (by omega) (by norm_num) (by norm_num),
      g0 29 (by norm_num) (by simp only [SS, ES]; omega)]; exact l29
  have e21 : σ 21 = (n : ℕ) := by
    rw [gS 21 (by norm_num) (by omega) (by norm_num) (by norm_num),
      g0 21 (by norm_num) (by simp only [SS, ES]; omega)]; exact l21
  have ham : a % X.card < X.card := Nat.mod_lt _ hm
  have hbm : b % X.card < X.card := Nat.mod_lt _ hm
  have eA : σ (rg P n 6 + a % X.card) = ((X.orderEmbOfFin rfl ⟨a % X.card, ham⟩ : Fin n) : ℕ) := by
    rw [gS _ (by omega) (by omega) (by omega) (by omega)]
    exact hS.pos ⟨a % X.card, ham⟩
  have eB : σ (rg P n 6 + b % X.card) = ((X.orderEmbOfFin rfl ⟨b % X.card, hbm⟩ : Fin n) : ℕ) := by
    rw [gS _ (by omega) (by omega) (by omega) (by omega)]
    exact hS.pos ⟨b % X.card, hbm⟩
  have hentry := copies_entry A X tt h.symm h.irr a b ha hb hm
  generalize X.orderEmbOfFin rfl ⟨a % X.card, ham⟩ = e1 at eA hentry
  generalize X.orderEmbOfFin rfl ⟨b % X.card, hbm⟩ = e2 at eB hentry
  have he1 := e1.isLt
  have he2 := e2.isLt
  have hmat : e1.val * n + e2.val < n * n := by nlinarith
  have hr0 := rg0_eq P n
  have eM : σ (rg P n 0 + e1.val * n + e2.val) = if A e1 e2 then 1 else 0 := by
    rw [gS _ (by omega) (by omega) (by omega) (by omega),
      g0 _ (by omega) (by simp only [SS, ES]; omega)]
    exact h.mat e1 e2
  have haN : a * (tt * X.card) + b < (tt * X.card) * (tt * X.card) := by nlinarith
  generalize tt * X.card = N at *
  generalize X.card = m at *
  have tA : ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (a : ℤ) % (m : ℤ)).toNat = rg P n 6 + a % m := by
    rw [← Int.natCast_mod, show ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + ((a % m : ℕ) : ℤ)) =
      ((rg P n 6 + a % m : ℕ) : ℤ) by rw [hrg6]; push_cast; ring, Int.toNat_natCast]
  have tB : ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + (b : ℤ) % (m : ℤ)).toNat = rg P n 6 + b % m := by
    rw [← Int.natCast_mod, show ((rg P n 0 : ℤ) + 6 * (SZ P n : ℤ) + ((b % m : ℕ) : ℤ)) =
      ((rg P n 6 + b % m : ℕ) : ℤ) by rw [hrg6]; push_cast; ring, Int.toNat_natCast]
  have tM : ((rg P n 0 : ℤ) + ((e1.val : ℕ) : ℤ) * (n : ℤ) + ((e2.val : ℕ) : ℤ)).toNat =
      rg P n 0 + e1.val * n + e2.val := by
    rw [show ((rg P n 0 : ℤ) + ((e1.val : ℕ) : ℤ) * (n : ℤ) + ((e2.val : ℕ) : ℤ)) =
      ((rg P n 0 + e1.val * n + e2.val : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have tW : ((NB : ℤ) + 2 + (a : ℤ) * (N : ℤ) + (b : ℤ)).toNat = NB + 2 + (a * N + b) := by
    rw [show ((NB : ℤ) + 2 + (a : ℤ) * (N : ℤ) + (b : ℤ)) = ((NB + 2 + (a * N + b) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have dA : (a : ℤ) / (m : ℤ) = ((a / m : ℕ) : ℤ) := (Int.natCast_div a m).symm
  have dB : (b : ℤ) / (m : ℤ) = ((b / m : ℕ) : ℤ) := (Int.natCast_div b m).symm
  simp only [BODYB, ADDR, POSA, St.ifEq, wp, Ex.ok, Ex.eval, h105, h106, e103, e104, e107, e30, e29, e21,
    tA, tB, eA, eB, tM, eM, tW, dA, dB, Nat.cast_le]
  clear tA tB tM tW dA dB eA eB eM
  have hpos : 106 < NB + 2 + (a * N + b) := by omega
  have S1 : a / m = b / m →
      (Bld (encGraph (copiesGraph A X tt)) N NB σS (a * N + (b + 1))
        (Function.update σ (NB + 2 + (a * N + b)) (if A e1 e2 then 1 else 0)) ∧
        Function.update σ (NB + 2 + (a * N + b)) (if A e1 e2 then 1 else 0) 105 = ↑a) ∧
      Function.update σ (NB + 2 + (a * N + b)) (if A e1 e2 then 1 else 0) 106 = ↑b := by
    intro e
    rw [show a * N + (b + 1) = a * N + b + 1 by ring]
    refine ⟨⟨bld_step hB (by omega) (fun j hj => Function.update_of_ne hj _ _) ?_, ?_⟩, ?_⟩
    · rw [Function.update_self, hentry, if_pos e]
    · rw [Function.update_of_ne (by omega)]; exact h105
    · rw [Function.update_of_ne (by omega)]; exact h106
  have S0 : a / m ≠ b / m →
      (Bld (encGraph (copiesGraph A X tt)) N NB σS (a * N + (b + 1))
        (Function.update σ (NB + 2 + (a * N + b)) 0) ∧
        Function.update σ (NB + 2 + (a * N + b)) 0 105 = ↑a) ∧
      Function.update σ (NB + 2 + (a * N + b)) 0 106 = ↑b := by
    intro e
    rw [show a * N + (b + 1) = a * N + b + 1 by ring]
    refine ⟨⟨bld_step hB (by omega) (fun j hj => Function.update_of_ne hj _ _) ?_, ?_⟩, ?_⟩
    · rw [Function.update_self, hentry, if_neg e]
    · rw [Function.update_of_ne (by omega)]; exact h105
    · rw [Function.update_of_ne (by omega)]; exact h106
  obtain ⟨o1, o2, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, w0, w2, w6⟩ :=
    okB a b N m n NB (SZ P n) (rg P n 0) STEP (NBmax P n STEP) W e1.val e2.val hm ha hb (by omega) hnb
      (by omega) hSZ hcard he1 he2 (by omega) hW
  have w2' : Int.natAbs 2 < 2 ^ W := by rw [show Int.natAbs 2 = 2 from rfl]; exact w2
  have w6' : Int.natAbs 6 < 2 ^ W := by rw [show Int.natAbs 6 = 6 from rfl]; exact w6
  simp only [o1, o2, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, w0, w2',
    w6', Int.natAbs_zero, Nat.reduceLeDiff, true_and, and_true]
  refine ⟨fun h1 => ⟨fun h2 => S1 (le_antisymm h1 h2), fun h2 => S0 (fun e => h2 (e ▸ le_refl _))⟩,
    fun h1 => S0 (fun e => h1 (e ▸ le_refl _))⟩
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
set_option maxHeartbeats 10000000 in
theorem build_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) {σS : ℕ → ℤ}
    (hS : SP P n STEP X tt NB σ0 σS) :
    SHT W BUILD (· = σS)
      (fun σ => Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (tt * X.card * (tt * X.card)) σ ∧
        σ 105 = (tt * X.card : ℕ))
      (forCost (tt * X.card) 1 (forCost (tt * X.card) 1 BODYB.cost)) := by
  have hrg21 := rg_eq P n 21
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hnb0 := h.nb0
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hNN := NN_le X h.tt2.2 h.stepok
  have hN8 : tt * X.card ≤ tt * X.card * (tt * X.card) + 16 := by nlinarith
  have hNW : tt * X.card + 2 < 2 ^ W := by omega
  have hNB : 106 < NB := by omega
  have e104 : ∀ k σ, Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS k σ →
      (Ex.v 104).ok W σ ∧ (Ex.v 104).eval σ = ((tt * X.card : ℕ) : ℤ) := by
    intro k σ hB
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]
    rw [hB.1 104 (by norm_num) (by simp only [BS]; omega)]; exact hS.c104
  apply SHT.forL (tt * X.card) (fun a σ => Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS
    (a * (tt * X.card)) σ) (by norm_num) (by simp [Ex.depth]) hNW
  · rintro σ rfl
    rw [Nat.zero_mul]
    refine ⟨fun j hj hj' => ?_, ?_, ?_, fun p hp => absurd hp (by omega), fun j hj => ?_⟩
    · simp only [BS, not_or, not_le] at hj'
      rw [Function.update_of_ne hj'.1]
    · rw [Function.update_of_ne (by omega)]; exact hS.cNB
    · rw [Function.update_of_ne (by omega)]; exact hS.cNB1
    · rw [Function.update_of_ne (by omega)]; exact hS.z j (by omega)
  · intro j σ _ hB; exact e104 _ σ hB
  · intro j σ z hB; exact bld_upd hB hNB 105 (Or.inl rfl) z
  · intro a ha
    have hin := SHT.forL (W := W) (i := 106) (hi := .v 104) (body := BODYB)
      (P := fun σ => Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (a * (tt * X.card)) σ ∧
        σ 105 = a) (tt * X.card)
      (fun b σ => Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (a * (tt * X.card) + b) σ ∧
        σ 105 = a) (by norm_num) (by simp [Ex.depth]) hNW
      (fun σ ⟨hB, h5⟩ => ⟨by rw [Nat.add_zero]; exact bld_upd hB hNB 106 (Or.inr rfl) 0, by
        rw [Function.update_of_ne (by norm_num)]; exact h5⟩)
      (fun j σ _ ⟨hB, _⟩ => e104 _ σ hB)
      (fun j σ z ⟨hB, h5⟩ => ⟨bld_upd hB hNB 106 (Or.inr rfl) z, by
        rw [Function.update_of_ne (by norm_num)]; exact h5⟩)
      (fun b hb => bodyB_ht h hS a b ha hb)
    refine hin.mono (fun σ h => h) (fun σ ⟨⟨hB, h5⟩, _⟩ => ⟨?_, h5⟩) le_rfl
    rw [Nat.succ_mul]; exact hB
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
structure QM (P : Prm) (n STEP : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt NB : ℕ)
    (σ0 σ : ℕ → ℤ) : Prop where
  fr : Fr σ0 (CX P n NB) σ
  c103 : σ 103 = X.card
  pos : ∀ a : Fin X.card, σ (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
  c104 : σ 104 = (tt * X.card : ℕ)
  c107 : σ 107 = NB
  c24 : σ 24 = (NB + STEP : ℕ)
  bp : BuildPost (encGraph (copiesGraph A X tt)) NB σ
theorem forCost_mono {N N' S Tb Tb' : ℕ} (hN : N ≤ N') (hT : Tb ≤ Tb') :
    forCost N S Tb ≤ forCost N' S Tb' := by
  unfold forCost
  have := Nat.mul_le_mul hN (show Tb + 4 + (1 + (S + 2)) + 2 ≤ Tb' + 4 + (1 + (S + 2)) + 2 by omega)
  omega
def TPREP (P : Prm) (n : ℕ) : ℕ :=
  2 + forCost n 1 BODYE.cost + (SETUP.cost +
    (forCost (tP P * n) 1 (forCost (tP P * n) 1 BODYB.cost) + 2))
set_option maxHeartbeats 10000000 in
theorem asg20_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) {σS : ℕ → ℤ}
    (hS : SP P n STEP X tt NB σ0 σS) :
    SHT W (.asg 20 (.v 107))
      (fun σ => Bld (encGraph (copiesGraph A X tt)) (tt * X.card) NB σS (tt * X.card * (tt * X.card)) σ ∧
        σ 105 = (tt * X.card : ℕ))
      (QM P n STEP A X tt NB σ0) 2 := by
  have hrg6 := rg_eq P n 6
  have hrg10 := rg_eq P n 10
  have hrg21 := rg_eq P n 21
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hSZ := SZ_ge1 P n
  have hnb0 := h.nb0
  have hcard := card_le n X
  apply SHT.asg (by simp [Ex.depth])
  rintro σ ⟨⟨hfr, h0, h1, hp, hz⟩, h105⟩
  have g : ∀ j, 16 ≤ j → j < NB → j ≠ 105 → j ≠ 106 → σ j = σS j :=
    fun j hj hj2 a1 a2 => hfr j hj (by simp only [BS]; omega)
  have e107 : σ 107 = NB := (g 107 (by norm_num) (by omega) (by norm_num) (by norm_num)).trans hS.c107
  refine ⟨by norm_num, by simp [Ex.ok], ?_⟩
  simp only [Ex.eval, e107]
  refine ⟨fun j hj hj' => ?_, ?_, fun a => ?_, ?_, ?_, ?_, ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩⟩
  · simp only [CX, not_or, not_and, not_lt, not_le] at hj'
    rw [Function.update_of_ne hj'.2.1, g j hj (by omega) (by omega) (by omega)]
    exact hS.fr j hj (by simp only [SS, ES, not_or, not_and, not_lt]; omega)
  · rw [Function.update_of_ne (by norm_num), g 103 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    exact hS.c103
  · have := a.isLt
    rw [Function.update_of_ne (by omega), g _ (by omega) (by omega) (by omega) (by omega)]
    exact hS.pos a
  · rw [Function.update_of_ne (by norm_num), g 104 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    exact hS.c104
  · rw [Function.update_of_ne (by norm_num)]; exact e107
  · rw [Function.update_of_ne (by norm_num), g 24 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    exact hS.c24
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), h0, encGraph_length]; rfl
  · rw [Function.update_of_ne (by omega)]
    rw [encGraph_length] at hj
    have hj' : j < tt * X.card * (tt * X.card) + 1 := hj
    rcases Nat.eq_zero_or_pos j with e | e
    · subst e
      rw [Nat.add_zero, h1, encGraph_getD0]; rfl
    · have := hp (j - 1) (by omega)
      rw [show NB + 1 + j = NB + 2 + (j - 1) by omega, this, show 1 + (j - 1) = j by omega]
  · rw [Function.update_of_ne (by omega)]
    rw [encGraph_length] at hj
    have hj' : tt * X.card * (tt * X.card) + 1 < j := hj
    exact hz _ (by omega)
theorem sht_of_forall {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl
theorem prep_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) :
    SHT W PREP (· = σ0) (QM P n STEP A X tt NB σ0) (TPREP P n) := by
  have hN := N_le X h.tt2.2
  refine SHT.cost_le (SHT.seq (enum_ht h) (SHT.seq (setup_ht h) (sht_of_forall fun σS hS =>
    SHT.seq ((build_ht h hS).mono (fun σ e => e) (fun _ h => h) le_rfl) (asg20_ht h hS)))) ?_
  unfold TPREP
  have := forCost_mono (S := 1) hN (forCost_mono (S := 1) (Tb := BODYB.cost) hN le_rfl)
  omega
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
structure QP (P : Prm) (Pg : Program) (n STEP B : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (tt NB : ℕ) (σ0 σ : ℕ → ℤ) : Prop where
  fr : Fr σ0 (CX P n NB) σ
  c103 : σ 103 = X.card
  pos : ∀ a : Fin X.card, σ (rg P n 6 + a.val) = ((X.orderEmbOfFin rfl a : Fin n) : ℕ)
  c104 : σ 104 = (tt * X.card : ℕ)
  c107 : σ 107 = NB
  c24 : σ 24 = (NB + STEP : ℕ)
  fresh : ∀ a, NB + STEP ≤ a → σ a = 0
  ans : ∃ d : Fin B → Bool,
    ansOf NB σ = outputAfter Pg noOracle (extendCoins d) (encGraph (copiesGraph A X tt)) B
theorem psht_of_forall {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  rintro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩
theorem ansOf_inv16 (b : ℕ) (hb : 16 ≤ b) (F : List ℤ → ℝ) : Inv16 (fun σ => F (ansOf b σ)) := by
  intro r r' hA
  simp only [ansOf]
  rw [hA b hb]
  congr 2
  funext i
  rw [hA _ (by omega)]
theorem qq_bound {P : Prm} {n STEP : ℕ} (X : Finset (Fin n)) {tt : ℕ} (htt : tt ≤ tP P)
    (A : Fin n → Fin n → Prop) (hs : STEPOK P n STEP) (Pg : Program) (hPg : Pg = P.Ps ∨ Pg = P.Pd) :
    2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) + CPof Pg + (tt * X.card) * (tt * X.card) + 16
      ≤ STEP := by
  unfold STEPOK at hs
  have h1 := bitSize_encGraph (copiesGraph A X tt)
  have h2 : (copiesGraph A X tt).n = tt * X.card := rfl
  rw [h2] at h1
  have h3 := N_le X htt
  have h4 : tt * X.card * (tt * X.card) ≤ (tP P * n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h3 h3
  have h5 : bitSize (encGraph (copiesGraph A X tt)) ≤ 3 * (tP P * n) ^ 2 + 3 := by
    have : (tt * X.card) ^ 2 ≤ (tP P * n) ^ 2 := Nat.pow_le_pow_left h3 2
    omega
  have h6 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (peval_mono P.qq h5)
  have h7 : CPof Pg ≤ CPof P.Ps + CPof P.Pd := by rcases hPg with e | e <;> rw [e] <;> omega
  omega
theorem call_step {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (Pg : Program)
    (hPg : Pg = P.Ps ∨ Pg = P.Pd) (B : ℕ)
    (hR : AllRunsBounded Pg P.qq (encGraph (copiesGraph A X tt)) B) (F : List ℤ → ℝ) :
    PSHT W (.call Pg) (QM P n STEP A X tt NB σ0) (QP P Pg n STEP B A X tt NB σ0)
      (fun σ => F (capL (tt * X.card + 3) (ansOf NB σ)))
      (fun _ => ex B (fun d => F (capL (tt * X.card + 3)
        (outputAfter Pg noOracle d (encGraph (copiesGraph A X tt)) B))))
      B (3 + (3 * Pg.length + 40) * (B + 1)) := by
  have hrg21 := rg_eq P n 21
  have hrg6 := rg_eq P n 6
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hSZ := SZ_ge1 P n
  have hnb0 := h.nb0
  have hW := wok_big h.wok
  have hnb := h.nbmax
  have hcard := card_le n X
  have hq := qq_bound X h.tt2.2 A h.stepok Pg hPg
  have hWc : 4 * (2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) + NB + CPof Pg) + 4 < 2 ^ W := by
    generalize 2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) = E at hq ⊢; omega
  have hE : 2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) ≤ STEP := by
    generalize 2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) = E at hq ⊢; omega
  have hCP : CPof Pg + (tt * X.card) * (tt * X.card) + 16 ≤ STEP := by
    generalize 2 ^ P.qq.eval (bitSize (encGraph (copiesGraph A X tt))) = E at hq ⊢; omega
  clear hq
  apply psht_of_forall
  intro σ1 hQ
  apply PSHT.call Pg (encGraph (copiesGraph A X tt)) B NB P.qq σ1 _ _
    (fun o => F (capL (tt * X.card + 3) o)) hR hQ.bp (by omega) hWc
  intro σ' d hfr' hreg
  have hout : ansOf NB σ' = outputAfter Pg noOracle (extendCoins d) (encGraph (copiesGraph A X tt)) B := by
    simp only [ansOf, outputAfter, outputOf, readBlock]
    rw [show σ' NB = σ' (NB + 0) by rw [Nat.add_zero], hreg 0]
    congr 1
    funext i
    rw [show NB + 1 + i = NB + (0 + 1 + i) by omega, hreg]
  refine ⟨⟨fun j hj hj' => ?_, ?_, fun a => ?_, ?_, ?_, ?_, fun a ha => ?_, ⟨d, hout⟩⟩, ?_⟩
  · simp only [CX, not_or, not_and, not_lt, not_le] at hj'
    rw [hfr' j hj (by omega)]
    exact hQ.fr j hj (by simp only [CX, not_or, not_and, not_lt, not_le]; omega)
  · rw [hfr' 103 (by norm_num) (by omega)]; exact hQ.c103
  · have := a.isLt
    rw [hfr' _ (by omega) (by omega)]; exact hQ.pos a
  · rw [hfr' 104 (by norm_num) (by omega)]; exact hQ.c104
  · rw [hfr' 107 (by norm_num) (by omega)]; exact hQ.c107
  · rw [hfr' 24 (by norm_num) (by omega)]; exact hQ.c24
  · have hrz := run_reg_zero Pg (extendCoins d) (encGraph (copiesGraph A X tt)) B P.qq (hR d) STEP
      (fun ins hins => by have := insMax_le_CP Pg ins hins; omega) hE
      (by rw [encGraph_length]; change tt * X.card * (tt * X.card) + 1 < STEP; omega) B
    rw [show a = NB + (a - NB) by omega, hreg]
    exact hrz _ (by omega)
  · rw [hout]
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def capLen (v : ℤ) (c : ℕ) : ℕ := if 1 ≤ v ∧ v ≤ c then v.toNat else 0
theorem capLen_le (v : ℤ) (c : ℕ) : capLen v c ≤ c := by
  unfold capLen; split_ifs with h <;> omega
theorem copy_ans (v : ℤ) (f : ℕ → ℤ) (c : ℕ) :
    (List.range (capLen v c)).map f = capL c ((List.range v.toNat).map f) := by
  unfold capL capLen
  by_cases h1 : 1 ≤ v ∧ v ≤ c
  · rw [if_pos h1, if_pos (by simp; omega)]
  · rw [if_neg h1]
    by_cases h2 : v ≤ 0
    · have : v.toNat = 0 := by omega
      simp [this]
    · rw [if_neg (by simp; omega)]; simp
def CP0 (P : Prm) (n : ℕ) (σ1 : ℕ → ℤ) (L : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ j, j ≠ 109 → j ≠ rg P n 7 → σ j = σ1 j) ∧ σ 109 = L ∧ σ (rg P n 7) = L
set_option maxHeartbeats 10000000 in
theorem copy0_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (Pg : Program) (B : ℕ)
    (σ1 : ℕ → ℤ) (hQ : QP P Pg n STEP B A X tt NB σ0 σ1) :
    SHT W COPY0 (· = σ1) (CP0 P n σ1 (capLen (σ1 NB) (tt * X.card + 3))) COPY0.cost := by
  have hrg21 := rg_eq P n 21
  have hrg7 := rg_eq P n 7
  have hrg6 := rg_eq P n 6
  have hrg10 := rg_eq P n 10
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hnb0 := h.nb0
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hNN := NN_le X h.tt2.2 h.stepok
  have hN8 : tt * X.card ≤ tt * X.card * (tt * X.card) + 16 := by nlinarith
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have e30 : σ1 30 = (rg P n 0 : ℕ) := by
    rw [hQ.fr 30 (by norm_num) (by simp only [CX]; omega)]; exact l30
  have e29 : σ1 29 = (SZ P n : ℕ) := by
    rw [hQ.fr 29 (by norm_num) (by simp only [CX]; omega)]; exact l29
  have e107 := hQ.c107
  have e104 := hQ.c104
  have hn109 : ¬ NB = 109 := by omega
  have t7 : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ)).toNat = rg P n 7 := by
    rw [show ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ)) = ((rg P n 7 : ℕ) : ℤ) by rw [hrg7]; push_cast; ring,
      Int.toNat_natCast]
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ rfl
  have q1 : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ)).natAbs < 2 ^ W := by
    rw [show ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ)) = ((rg P n 7 : ℕ) : ℤ) by rw [hrg7]; push_cast; ring,
      Int.natAbs_natCast]; omega
  have q2 : (7 * (SZ P n : ℤ)).natAbs < 2 ^ W := by omega
  have q3 : (((tt * X.card : ℕ) : ℤ) + 3).natAbs < 2 ^ W := by omega
  have w0 : (0 : ℤ).natAbs < 2 ^ W := by simp
  have w1 : (1 : ℤ).natAbs < 2 ^ W := by rw [show (1 : ℤ).natAbs = 1 from rfl]; omega
  have w3 : (3 : ℤ).natAbs < 2 ^ W := by rw [show (3 : ℤ).natAbs = 3 from rfl]; omega
  have w7 : (7 : ℤ).natAbs < 2 ^ W := by rw [show (7 : ℤ).natAbs = 7 from rfl]; omega
  have hr7 : (16 : ℤ) ≤ (rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) := by omega
  have hNB16 : (16 : ℤ) ≤ (NB : ℤ) := by omega
  have r7 : rg P n 7 ≠ 109 := by omega
  simp only [COPY0, St.ifLe, RA, wp, Ex.ok, Ex.eval, Function.update_apply, e107, e104, e30, e29,
    Nat.reduceEqDiff, reduceIte, Int.toNat_natCast, hn109, if_false, t7, q1, q2, q3, w0, w1, w3, w7, hr7,
    hNB16, true_and, and_true, Nat.reduceLeDiff]
  clear q1 q2 q3 w0 w1 w3 w7 hr7 hNB16 t7
  refine ⟨fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun h1 => ?_⟩
  · have hc : ((capLen (σ NB) (tt * X.card + 3) : ℕ) : ℤ) = σ NB := by
      unfold capLen; rw [if_pos ⟨h1, by push_cast; omega⟩]; omega
    refine ⟨fun j hj1 hj2 => ?_, ?_, ?_⟩
    · simp (disch := omega) only [upd_ne]
    · simp (disch := omega) only [upd_ne, upd_eq]; exact hc.symm
    · simp (disch := omega) only [upd_ne, upd_eq]; exact hc.symm
  · have hc : capLen (σ NB) (tt * X.card + 3) = 0 := by
      unfold capLen; rw [if_neg (by push_cast; omega)]
    rw [hc]
    refine ⟨fun j hj1 hj2 => ?_, ?_, ?_⟩
    · simp (disch := omega) only [upd_ne]
    · simp (disch := omega) only [upd_ne, upd_eq]; rfl
    · simp (disch := omega) only [upd_ne, upd_eq]; rfl
  · have hc : capLen (σ NB) (tt * X.card + 3) = 0 := by
      unfold capLen; rw [if_neg (by omega)]
    rw [hc]
    refine ⟨fun j hj1 hj2 => ?_, ?_, ?_⟩
    · simp (disch := omega) only [upd_ne]
    · simp (disch := omega) only [upd_ne, upd_eq]; rfl
    · simp (disch := omega) only [upd_ne, upd_eq]; rfl
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def BODYC : St := .wr (.add (.add RA (.c 1)) (.v 110)) (.rd (.add (.add (.v 107) (.c 1)) (.v 110)))
theorem COPYL_eq : COPYL = St.forL 110 (.v 109) BODYC := rfl
def CI (P : Prm) (n : ℕ) (σ1 : ℕ → ℤ) (NB L : ℕ) (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ j, j ≠ 109 → j ≠ 110 → ¬ (rg P n 7 ≤ j ∧ j < rg P n 7 + 1 + L) → σ j = σ1 j) ∧
  σ 109 = L ∧ σ (rg P n 7) = L ∧ ∀ i', i' < i → σ (rg P n 7 + 1 + i') = σ1 (NB + 1 + i')
set_option maxHeartbeats 10000000 in
theorem bodyC_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (Pg : Program) (B : ℕ)
    (σ1 : ℕ → ℤ) (hQ : QP P Pg n STEP B A X tt NB σ0 σ1) (L : ℕ) (hL : L ≤ tt * X.card + 3)
    (j : ℕ) (hj : j < L) :
    SHT W BODYC (fun σ => CI P n σ1 NB L j σ ∧ σ 110 = j) (fun σ => CI P n σ1 NB L (j + 1) σ ∧ σ 110 = j)
      BODYC.cost := by
  have hrg21 := rg_eq P n 21
  have hrg7 := rg_eq P n 7
  have hrg8 := rg_eq P n 8
  have hrg6 := rg_eq P n 6
  have hrg10 := rg_eq P n 10
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hSZ2 := SZ_ge2 P n
  have hnb0 := h.nb0
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hNN := NN_le X h.tt2.2 h.stepok
  have hN := N_le X h.tt2.2
  have hN8 : tt * X.card ≤ tt * X.card * (tt * X.card) + 16 := by nlinarith
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ ⟨⟨hfr, h109, h7, hp⟩, h110⟩
  have g : ∀ k, 16 ≤ k → k ≠ 109 → k ≠ 110 → ¬ (rg P n 7 ≤ k ∧ k < rg P n 7 + 1 + L) → σ k = σ1 k :=
    fun k _ a1 a2 a3 => hfr k a1 a2 a3
  have e30 : σ 30 = (rg P n 0 : ℕ) := by
    rw [g 30 (by norm_num) (by norm_num) (by norm_num) (by omega),
      hQ.fr 30 (by norm_num) (by simp only [CX]; omega)]; exact l30
  have e29 : σ 29 = (SZ P n : ℕ) := by
    rw [g 29 (by norm_num) (by norm_num) (by norm_num) (by omega),
      hQ.fr 29 (by norm_num) (by simp only [CX]; omega)]; exact l29
  have e107 : σ 107 = NB := by
    rw [g 107 (by norm_num) (by norm_num) (by norm_num) (by omega)]; exact hQ.c107
  have eV : σ (NB + 1 + j) = σ1 (NB + 1 + j) := g _ (by omega) (by omega) (by omega) (by omega)
  have tA : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) + 1 + (j : ℤ)).toNat = rg P n 7 + 1 + j := by
    rw [show ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) + 1 + (j : ℤ)) = ((rg P n 7 + 1 + j : ℕ) : ℤ) by
      rw [hrg7]; push_cast; ring, Int.toNat_natCast]
  have tB : ((NB : ℤ) + 1 + (j : ℤ)).toNat = NB + 1 + j := by
    rw [show ((NB : ℤ) + 1 + (j : ℤ)) = ((NB + 1 + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  simp only [BODYC, RA, wp, Ex.ok, Ex.eval, e30, e29, e107, h110, tA, tB, eV]
  clear tA tB
  have o1 : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) + 1 + (j : ℤ)).natAbs < 2 ^ W := by omega
  have o2 : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) + 1).natAbs < 2 ^ W := by omega
  have o3 : ((rg P n 0 : ℤ) + 7 * (SZ P n : ℤ)).natAbs < 2 ^ W := by omega
  have o4 : (7 * (SZ P n : ℤ)).natAbs < 2 ^ W := by omega
  have o5 : ((NB : ℤ) + 1 + (j : ℤ)).natAbs < 2 ^ W := by omega
  have o6 : ((NB : ℤ) + 1).natAbs < 2 ^ W := by omega
  have o7 : (16 : ℤ) ≤ (rg P n 0 : ℤ) + 7 * (SZ P n : ℤ) + 1 + (j : ℤ) := by omega
  have o8 : (16 : ℤ) ≤ (NB : ℤ) + 1 + (j : ℤ) := by omega
  have w1 : Int.natAbs 1 < 2 ^ W := by rw [show (1 : ℤ).natAbs = 1 from rfl]; omega
  have w7 : Int.natAbs 7 < 2 ^ W := by rw [show (7 : ℤ).natAbs = 7 from rfl]; omega
  simp only [o1, o2, o3, o4, o5, o6, o7, o8, w1, w7, Nat.reduceLeDiff, true_and]
  clear o1 o2 o3 o4 o5 o6 o7 o8 w1 w7
  refine ⟨⟨fun k k1 k2 k3 => ?_, ?_, ?_, fun i' hi' => ?_⟩, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hfr k k1 k2 k3
  · rw [Function.update_of_ne (by omega)]; exact h109
  · rw [Function.update_of_ne (by omega)]; exact h7
  · by_cases e : i' = j
    · subst e; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hp i' (by omega)
  · rw [Function.update_of_ne (by omega)]; exact h110
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
set_option maxHeartbeats 10000000 in
theorem copyl_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (Pg : Program) (B : ℕ)
    (σ1 : ℕ → ℤ) (hQ : QP P Pg n STEP B A X tt NB σ0 σ1) (F : List ℤ → ℝ) :
    SHT W COPYL (CP0 P n σ1 (capLen (σ1 NB) (tt * X.card + 3)))
      (fun σ => CPost P Pg n STEP B A X tt NB σ0 σ ∧
        F (capL (tt * X.card + 3) (ansOf NB σ1)) ≤ F (ansOf (rg P n 7) σ))
      (forCost (capLen (σ1 NB) (tt * X.card + 3)) 1 BODYC.cost) := by
  have hrg21 := rg_eq P n 21
  have hrg7 := rg_eq P n 7
  have hrg8 := rg_eq P n 8
  have hrg6 := rg_eq P n 6
  have hrg10 := rg_eq P n 10
  have hb0 := rg0_ge P n
  have hSZ3 := SZ_ge3 P n
  have hSZ2 := SZ_ge2 P n
  have hSZ1 := SZ_ge1 P n
  have hnb0 := h.nb0
  have hW := wok_big h.wok
  have hM := NBmax_ge P n STEP
  have hnb := h.nbmax
  have hN := N_le X h.tt2.2
  have hcard := card_le n X
  have hL := capLen_le (σ1 NB) (tt * X.card + 3)
  generalize hLd : capLen (σ1 NB) (tt * X.card + 3) = L at hL ⊢
  rw [COPYL_eq]
  refine (SHT.forL L (CI P n σ1 NB L) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_
    (fun j hj => bodyC_ht h Pg B σ1 hQ L hL j hj)).mono (fun _ h => h) ?_ le_rfl
  · rintro σ ⟨hfr, h109, h7⟩
    refine ⟨fun k k1 k2 k3 => ?_, ?_, ?_, fun i' hi' => absurd hi' (by omega)⟩
    · rw [Function.update_of_ne k2]; exact hfr k k1 (by omega)
    · rw [Function.update_of_ne (by norm_num)]; exact h109
    · rw [Function.update_of_ne (by omega)]; exact h7
  · rintro j σ _ ⟨_, h109, _, _⟩
    exact ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact h109⟩
  · rintro j σ z ⟨hfr, h109, h7, hp⟩
    refine ⟨fun k k1 k2 k3 => ?_, ?_, ?_, fun i' hi' => ?_⟩
    · rw [Function.update_of_ne k2]; exact hfr k k1 k2 k3
    · rw [Function.update_of_ne (by norm_num)]; exact h109
    · rw [Function.update_of_ne (by omega)]; exact h7
    · rw [Function.update_of_ne (by omega)]; exact hp i' hi'
  · rintro σ ⟨⟨hfr, h109, h7, hp⟩, _⟩
    have g : ∀ k, 16 ≤ k → ¬ CX P n NB k → σ k = σ1 k := fun k k1 k2 => by
      simp only [CX, not_or, not_and, not_lt, not_le] at k2
      exact hfr k (by omega) (by omega) (by omega)
    have hans : ansOf (rg P n 7) σ = capL (tt * X.card + 3) (ansOf NB σ1) := by
      unfold ansOf
      rw [h7, Int.toNat_natCast]
      have e : (List.range L).map (fun i => σ (rg P n 7 + 1 + i)) =
          (List.range L).map (fun i => σ1 (NB + 1 + i)) :=
        List.map_congr_left (fun i hi => hp i (List.mem_range.mp hi))
      rw [e, ← hLd, copy_ans]
    obtain ⟨d, hd⟩ := hQ.ans
    refine ⟨⟨fun j hj hj' => ?_, ?_, fun a ha => ?_, ?_, fun a => ?_, ⟨d, by rw [hans, hd]⟩⟩,
      le_of_eq (by rw [hans])⟩
    · rw [g j hj hj']; exact hQ.fr j hj hj'
    · rw [hfr 24 (by norm_num) (by norm_num) (by omega)]; exact hQ.c24
    · rw [hfr a (by omega) (by omega) (by omega)]; exact hQ.fresh a ha
    · rw [hfr 103 (by norm_num) (by norm_num) (by omega)]; exact hQ.c103
    · have := a.isLt
      rw [hfr _ (by omega) (by omega) (by omega)]; exact hQ.pos a
end CallP
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace CallP
def TCOPY (P : Prm) (n : ℕ) : ℕ := COPY0.cost + forCost (tP P * n + 3) 1 BODYC.cost
theorem copy_ht {P : Prm} {W n STEP : ℕ} {A : Fin n → Fin n → Prop} {X : Finset (Fin n)}
    {tt XB NB : ℕ} {σ0 : ℕ → ℤ} (h : CPre P W n STEP A X tt XB NB σ0) (Pg : Program) (B : ℕ)
    (σ1 : ℕ → ℤ) (hQ : QP P Pg n STEP B A X tt NB σ0 σ1) (F : List ℤ → ℝ) :
    SHT W COPY (· = σ1)
      (fun σ => CPost P Pg n STEP B A X tt NB σ0 σ ∧
        F (capL (tt * X.card + 3) (ansOf NB σ1)) ≤ F (ansOf (rg P n 7) σ))
      (TCOPY P n) := by
  have hN := N_le X h.tt2.2
  unfold COPY TCOPY
  exact SHT.cost_le (SHT.seq (copy0_ht h Pg B σ1 hQ) (copyl_ht h Pg B σ1 hQ F))
    (Nat.add_le_add_left (forCost_mono (le_trans (capLen_le _ _) (by omega)) le_rfl) _)
end CallP
open CallP
def CALLG (P : Prm) (Pg : Program) : PS := .seq (.st PREP) (.seq (.call Pg) (.st COPY))
def TC (P : Prm) (Pg : Program) (n B : ℕ) : ℕ :=
  TPREP P n + ((3 + (3 * Pg.length + 40) * (B + 1)) + TCOPY P n)
theorem call_spec (P : Prm) (hP : Ok P) (Pg : Program) (hPg : Pg = P.Ps ∨ Pg = P.Pd)
    (W n STEP B : ℕ) (A : Fin n → Fin n → Prop) (X : Finset (Fin n)) (tt XB NB : ℕ)
    (σ0 : ℕ → ℤ) (h : CPre P W n STEP A X tt XB NB σ0)
    (hR : AllRunsBounded Pg P.qq (encGraph (copiesGraph A X tt)) B) (F : List ℤ → ℝ) :
    PSHT W (CALLG P Pg) (· = σ0) (CPost P Pg n STEP B A X tt NB σ0)
      (fun σ => F (ansOf (rg P n 7) σ))
      (fun _ => ex B (fun d => F (capL (tt * X.card + 3)
        (outputAfter Pg noOracle d (encGraph (copiesGraph A X tt)) B)))) B (TC P Pg n B) := by
  have hb7 : 16 ≤ rg P n 7 := by have := rg0_ge P n; have := rg_eq P n 7; omega
  have hNB : 16 ≤ NB := by have := rg0_ge P n; have := rg_eq P n 21; have := h.nb0; omega
  have s1 : PSHT W (.st PREP) (· = σ0) (QM P n STEP A X tt NB σ0)
      (fun _ => ex B (fun d => F (capL (tt * X.card + 3)
        (outputAfter Pg noOracle d (encGraph (copiesGraph A X tt)) B))))
      (fun _ => ex B (fun d => F (capL (tt * X.card + 3)
        (outputAfter Pg noOracle d (encGraph (copiesGraph A X tt)) B)))) 0 (TPREP P n) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _)
    rintro _ rfl
    exact (prep_ht h).mono (fun _ e => e) (fun _ q => ⟨q, le_rfl⟩) le_rfl
  have s2 := call_step h Pg hPg B hR F
  have s3 : PSHT W (.st COPY) (QP P Pg n STEP B A X tt NB σ0) (CPost P Pg n STEP B A X tt NB σ0)
      (fun σ => F (ansOf (rg P n 7) σ)) (fun σ => F (capL (tt * X.card + 3) (ansOf NB σ)))
      0 (TCOPY P n) :=
    PSHT.st (fun σ1 hQ => copy_ht h Pg B σ1 hQ F) (ansOf_inv16 _ hb7 F)
      (ansOf_inv16 NB hNB (fun l => F (capL (tt * X.card + 3) l)))
  unfold CALLG TC
  exact (PSHT.seq s1 (PSHT.seq s2 s3)).mono (fun _ e => e) (fun _ q => q) (ansOf_inv16 _ hb7 F)
    (ansOf_inv16 _ hb7 F) (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (by omega) le_rfl
theorem TC_key (P : Prm) (n : ℕ) :
    TPREP P n + 3 + TCOPY P n ≤ ((tP P + 1) * (n + 1)) * ((tP P + 1) * (n + 1)) *
      (BODYE.cost + BODYB.cost + 4 * BODYC.cost + SETUP.cost + COPY0.cost + 120) := by
  unfold TPREP TCOPY forCost
  have h1 : n ≤ (tP P + 1) * (n + 1) := by nlinarith
  have h2 : tP P * n ≤ (tP P + 1) * (n + 1) := by nlinarith
  have h3 : 1 ≤ (tP P + 1) * (n + 1) := by nlinarith
  generalize (tP P + 1) * (n + 1) = q at h1 h2 h3 ⊢
  generalize tP P * n = x at h2 ⊢
  generalize BODYE.cost = a
  generalize BODYB.cost = b
  generalize BODYC.cost = cc
  generalize SETUP.cost = s
  generalize COPY0.cost = c0
  have hqq : q ≤ q * q := by nlinarith
  have hn : n ≤ q * q := le_trans h1 hqq
  have hx : x ≤ q * q := le_trans h2 hqq
  have hxx : x * x ≤ q * q := Nat.mul_le_mul h2 h2
  have h1q : 1 ≤ q * q := le_trans h3 hqq
  have f1 : n * a ≤ q * q * a := Nat.mul_le_mul_right _ hn
  have f2 : x * x * b ≤ q * q * b := Nat.mul_le_mul_right _ hxx
  have f3 : x * cc ≤ q * q * cc := Nat.mul_le_mul_right _ hx
  have f4 : 1 * s ≤ q * q * s := Nat.mul_le_mul_right _ h1q
  have f5 : 1 * c0 ≤ q * q * c0 := Nat.mul_le_mul_right _ h1q
  have f6 : 1 * cc ≤ q * q * cc := Nat.mul_le_mul_right _ h1q
  nlinarith
theorem TC_poly (P : Prm) (Pg : Program) :
    ∃ (c : ℕ) (pT : Polynomial ℕ), ∀ n B, TC P Pg n B ≤ pT.eval n + c * (B + 1) := by
  refine ⟨3 * Pg.length + 40, Polynomial.C ((tP P + 1) ^ 2 *
    (BODYE.cost + BODYB.cost + 4 * BODYC.cost + SETUP.cost + COPY0.cost + 120)) *
      (Polynomial.X + 1) ^ 2, fun n B => ?_⟩
  have k := TC_key P n
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  unfold TC
  have e : (tP P + 1) ^ 2 * (BODYE.cost + BODYB.cost + 4 * BODYC.cost + SETUP.cost + COPY0.cost + 120) *
      (n + 1) ^ 2 = ((tP P + 1) * (n + 1)) * ((tP P + 1) * (n + 1)) *
      (BODYE.cost + BODYB.cost + 4 * BODYC.cost + SETUP.cost + COPY0.cost + 120) := by ring
  rw [e]
  omega
end RecGaussColoring.Main.B2R


