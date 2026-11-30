-- Prove2me | Definitions.hex_2c.hex_c0.Def_CMatch_MR
-- name    : CMatch_MR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:41.443401+00:00
-- url     : https://prove2.me/theorems/2cc021c1-aa15-518b-b62b-3714fca53055
-- title:
--   Catalytic matching: maximum-rank assignment in CLP
-- statement:
--   Top-level program for the maximum-rank assignment problem: Phase 1 on the input graph produces a Geelen local optimum $a$ of rank $2\nu(G)$, equal to the generic rank of the Tutte matrix; the machine outputs the rational encoding of the evaluated Tutte matrix $T_a$ and then restores the catalyst. Gives `mra_final : InCLP graphDomain maximumRankRelation`. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_7a.hex_41.Def_CatalyticMatching_General_SearchRelations
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_e8.hex_2b.Def_CMatch_TPA
import Definitions.hex_3d.hex_aa.Def_CMatch_OR
import Definitions.hex_53.hex_8d.Def_CMatch_MATH
import Definitions.hex_31.hex_24.Def_CMatch_FINAL
import Definitions.hex_93.hex_17.Def_CMatch_SZ

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General Matrix Module
variable {n : ℕ}
theorem mr_exists_nonsing {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} (hA : ∀ i j, A j i = -A i j) :
    ∃ X : Finset (Fin n), X.card = A.rank ∧
      (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K)
    (v := fun j : Fin n => Aᵀ j) (s := ∅) (t := Set.univ) (linearIndepOn_empty _ _)
    (Set.empty_subset _)
  set X : Finset (Fin n) := b.toFinset with hX
  set e := X.orderEmbOfFin rfl with he
  set u : Fin X.card → (Fin n → K) := fun k => Aᵀ (e k) with hu
  have hmemX : ∀ k, e k ∈ b := by
    intro k; exact Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem X rfl k)
  have hliu : LinearIndependent K u := by
    have := LinearIndependent.comp hli (fun k => (⟨e k, hmemX k⟩ : b)) (by
      intro k l hkl; simpa using congrArg Subtype.val hkl)
    exact this
  have hrange : Set.range u = (fun j : Fin n => Aᵀ j) '' b := by
    have h1 : Set.range e = (X : Set (Fin n)) := Finset.range_orderEmbOfFin X rfl
    have h2 : (X : Set (Fin n)) = b := by simp [hX]
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact ⟨e k, hmemX k, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have : t ∈ Set.range e := by rw [h1, h2]; exact ht
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, rfl⟩
  have hspan' : ∀ t, Aᵀ t ∈ Submodule.span K (Set.range u) := by
    intro t; rw [hrange]; exact hspan ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨X, ?_, ?_⟩
  · have hsp : Submodule.span K (Set.range u) = Submodule.span K (Set.range (fun j => Aᵀ j)) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hspan' t
    have := finrank_span_eq_card hliu
    rw [hsp, Fintype.card_fin] at this
    rw [Matrix.rank, Matrix.range_mulVecLin]
    exact this.symm
  · intro hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    apply hw0
    have hSw : ∀ m, ∑ k, A (e m) (e k) * w k = 0 := by
      intro m; have := congrFun hw m; simpa [mulVec, dotProduct] using this
    have hz : ∑ k, w k • u k = 0 := by
      ext t
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan' t)
      have hrow : ∀ k, A t (e k) = -∑ m, c m * A (e k) (e m) := by
        intro k
        have := congrFun hc (e k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply] at this
        rw [this, hA t (e k)]; ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply, Pi.zero_apply]
      calc ∑ k, w k * A t (e k) = -∑ m, c m * ∑ k, w k * A (e k) (e m) := by
            simp only [hrow, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl
            intro k _; ring
        _ = 0 := by
            have : ∀ m, ∑ k, w k * A (e k) (e m) = 0 := by
              intro m
              have h := hSw m
              have : ∑ k, w k * A (e k) (e m) = -∑ k, A (e m) (e k) * w k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
                rw [hA (e m) (e k)]; ring
              rw [this, h, neg_zero]
            simp [this]
    exact funext (Fintype.linearIndependent_iff.1 hliu w hz)
theorem mr_card_le_rank {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (X : Finset (Fin n))
    (h : (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0) :
    X.card ≤ A.rank := by
  have hu : IsUnit (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)) :=
    (isUnit_iff_isUnit_det _).2 (Ne.isUnit h)
  have h1 := rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact rank_submatrix_le _ _ _
theorem mr_tutte_skew (G : SimpleGraph (Fin n)) {R : Type} [Ring R] (a : G.edgeSet → R) (p q : Fin n) :
    tutteEval G a q p = -tutteEval G a p q := by
  unfold tutteEval
  by_cases hpq : G.Adj p q
  · have hqp : G.Adj q p := hpq.symm
    have hne : p ≠ q := G.ne_of_adj hpq
    have hs : s(q, p) = s(p, q) := Sym2.eq_swap
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hpq, hqp, h, not_lt.2 h.le, hs]
    · simp [hpq, hqp, h, not_lt.2 h.le, hs]
  · have hqp : ¬ G.Adj q p := fun h => hpq h.symm
    simp [hpq, hqp]
theorem mr_tutte_map (G : SimpleGraph (Fin n)) {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (a : G.edgeSet → R) : (tutteEval G a).map f = tutteEval G (fun e => f (a e)) := by
  ext i j
  simp only [Matrix.map_apply]
  unfold tutteEval
  split_ifs <;> simp
noncomputable abbrev mrTp (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) (MvPolynomial G.edgeSet ℚ) :=
  tutteEval G (fun e => MvPolynomial.X e)
theorem mr_gen_eq (G : SimpleGraph (Fin n)) :
    genericTutte G = (mrTp G).map (algebraMap (MvPolynomial G.edgeSet ℚ) (TutteField G)) := by
  rw [mr_tutte_map]; rfl
theorem mr_eval_eq (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ) :
    (mrTp G).map (MvPolynomial.eval a) = tutteEval G a := by
  rw [mr_tutte_map]; simp
theorem mr_det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (X : Finset (Fin n)) :
    ((M.map f).submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det =
      f ((M.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det) := by
  rw [RingHom.map_det]; rfl
theorem mr_eval_le_generic (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ) :
    (tutteEval G a).rank ≤ (genericTutte G).rank := by
  obtain ⟨X, hX, hdet⟩ := mr_exists_nonsing (mr_tutte_skew G a)
  rw [← hX]
  apply mr_card_le_rank
  rw [mr_gen_eq, mr_det_map]
  rw [← mr_eval_eq, mr_det_map] at hdet
  intro h0
  apply hdet
  have hinj := IsFractionRing.injective (MvPolynomial G.edgeSet ℚ) (TutteField G)
  have : ((mrTp G).submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det = 0 :=
    hinj (by rw [h0, map_zero])
  rw [this, map_zero]
theorem mr_generic_le_eval (G : SimpleGraph (Fin n)) :
    ∃ a : G.edgeSet → ℚ, (genericTutte G).rank ≤ (tutteEval G a).rank := by
  obtain ⟨X, hX, hdet⟩ := mr_exists_nonsing (mr_tutte_skew G
    (fun e => algebraMap (MvPolynomial G.edgeSet ℚ) (TutteField G) (MvPolynomial.X e)))
  have hdet' : ((mrTp G).submatrix (fun k => X.orderEmbOfFin rfl k)
      (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
    intro h0; apply hdet
    have := mr_det_map (algebraMap (MvPolynomial G.edgeSet ℚ) (TutteField G)) (mrTp G) X
    rw [← mr_gen_eq] at this
    exact this.trans (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ : ∃ a : G.edgeSet → ℚ, MvPolynomial.eval a ((mrTp G).submatrix
      (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hdet'
    apply MvPolynomial.funext
    intro x; rw [hc x, map_zero]
  refine ⟨a, ?_⟩
  show (genericTutte G).rank ≤ _
  have hX' : X.card = (genericTutte G).rank := hX
  rw [← hX']
  apply mr_card_le_rank
  rw [← mr_eval_eq, mr_det_map]
  exact ha
open Classical in
theorem mr_tutte_tmat (G : SimpleGraph (Fin n)) (b : G.edgeSet → ℚ) :
    tutteEval G b = tmat G (fun i j => if h : G.Adj i j then b ⟨s(i, j), G.mem_edgeSet.2 h⟩ else 0) := by
  ext i j
  unfold tutteEval tmat
  by_cases h : G.Adj i j
  · have h' : G.Adj j i := h.symm
    have hs : (⟨s(j, i), G.mem_edgeSet.2 h'⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.2 h⟩ :=
      Subtype.ext Sym2.eq_swap
    simp only [dif_pos h, if_pos h, dif_pos h', hs]
  · simp [h]
theorem mr_generic_le_twoNu (hPf : PfFacts) (G : SimpleGraph (Fin n)) :
    (genericTutte G).rank ≤ 2 * matchingNumber G := by
  obtain ⟨b, hb⟩ := mr_generic_le_eval G
  refine hb.trans ?_
  rw [mr_tutte_tmat]
  exact rankLeTwoNu hPf G _
theorem mr_rank_eq_generic (hPf : PfFacts) (G : SimpleGraph (Fin n)) (a : G.edgeSet → ℚ)
    (h : (tutteEval G a).rank = 2 * matchingNumber G) : (tutteEval G a).rank = (genericTutte G).rank :=
  le_antisymm (mr_eval_le_generic G a) (h ▸ mr_generic_le_twoNu hPf G)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def mrBitLoop (r : Reg) (b1 b0 : Bool) : Prog NR :=
  .loop (.neg (.zero r)) (.seq (.ite (.odd r) (.op (.emit b1)) (.op (.emit b0))) (.op (.shr r)))
def mrDig (b1 b0 : Bool) (v : ℕ) : List Bool := (Nat.digits 2 v).map (fun d => if d = 1 then b1 else b0)
theorem mr_bit_loop (r : Reg) (b1 b0 : Bool) (v : ℕ) : ∀ s : St NR, s.reg r = v →
    ∃ t, Exec x w (mrBitLoop r b1 b0) s
      { s with reg := Function.update s.reg r 0, out := s.out ++ mrDig b1 b0 v } t ∧ t ≤ 4 * v + 1 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro s hv
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst h0
      have hs : ({ s with reg := Function.update s.reg r 0, out := s.out ++ mrDig b1 b0 0 } : St NR) = s := by
        cases s; simp only [St.mk.injEq]
        refine ⟨?_, trivial, trivial, trivial, by simp [mrDig]⟩
        funext q; by_cases h : q = r
        · subst h; simp only [Function.update_self]; exact hv.symm
        · simp [Function.update_of_ne h]
      rw [hs]
      exact ⟨1, Exec.loopF (by simp [Cond.eval, hv]), by omega⟩
    · set b : Bool := (if v % 2 = 1 then b1 else b0) with hb
      have hb1 : Exec x w (.ite (.odd r) (.op (.emit b1)) (.op (.emit b0))) s
          { s with out := s.out ++ [b] } 2 := by
        by_cases hodd : v % 2 = 1
        · have := Exec.iteT (x := x) (w := w) (q := (Prog.op (Op.emit b0)))
            (show (Cond.odd r).eval x s = true by simp [Cond.eval, hv, hodd]) (Exec.op (Op.emit b1) s)
          rw [show b = b1 from by simp [hb, hodd]]; simpa [Op.sem] using this
        · have := Exec.iteF (x := x) (w := w) (p := (Prog.op (Op.emit b1)))
            (show (Cond.odd r).eval x s = false by simp [Cond.eval, hv, hodd]) (Exec.op (Op.emit b0) s)
          rw [show b = b0 from by simp [hb, hodd]]; simpa [Op.sem] using this
      set s1 : St NR := { s with out := s.out ++ [b] } with hs1
      have hsh := Exec.op (x := x) (w := w) (Op.shr r) s1
      set s2 := (Op.shr r).sem x w s1 with hs2
      have hv2 : s2.reg r = v / 2 := by simp [hs2, Op.sem, setReg, hs1, hv]
      obtain ⟨t, he, ht⟩ := ih (v / 2) (Nat.div_lt_self hpos (by norm_num)) s2 hv2
      have hd : mrDig b1 b0 v = b :: mrDig b1 b0 (v / 2) := by
        unfold mrDig
        rw [Nat.digits_def' (by norm_num) hpos]
        simp [hb]
      have heq : ({ s2 with reg := Function.update s2.reg r 0, out := s2.out ++ mrDig b1 b0 (v / 2) } : St NR) =
          { s with reg := Function.update s.reg r 0, out := s.out ++ mrDig b1 b0 v } := by
        simp only [hs2, Op.sem, setReg, hs1, Function.update_idem, hd, List.append_assoc, List.singleton_append]
      rw [heq] at he
      exact ⟨2 + 1 + t + 1, Exec.loopT (by simp [Cond.eval, hv]; omega) (Exec.seq hb1 hsh) he, by omega⟩
theorem mr_dig_natBits (v : ℕ) : mrDig true false v = natBits v := by
  unfold mrDig natBits; congr 1
theorem mr_dig_ones (v : ℕ) : mrDig true true v = List.replicate (natBits v).length true := by
  unfold mrDig natBits; simp [List.map_const']
def mrZeroBits : List Bool := [false, false, true, false, true]
def mrEnt (adj lt : Bool) (v : ℕ) : List Bool :=
  if adj then (!lt) :: (List.replicate (natBits v).length true ++ [false] ++ natBits v ++ [true, false, true])
  else mrZeroBits
theorem mr_ratBits_zero : ratBits (0 : ℚ) = mrZeroBits := by
  simp [ratBits, frame, natBits, mrZeroBits]
theorem mr_ratBits_nat (v : ℕ) : ratBits ((v : ℕ) : ℚ) = mrEnt true true v := by
  unfold ratBits; rw [Rat.num_natCast, Rat.den_natCast]
  have : decide ((v : ℤ) < 0) = false := by simp
  simp [frame, mrEnt, natBits, this]
theorem mr_ratBits_neg (v : ℕ) (hv : 1 ≤ v) : ratBits (-((v : ℕ) : ℚ)) = mrEnt true false v := by
  simp [ratBits, frame, mrEnt, natBits]
  omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
noncomputable def mrA {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar) : G.edgeSet → ℚ :=
  fun e => Sym2.lift ⟨fun i j : Fin n => (aV cat (gN2 n) P (min i.val j.val) (max i.val j.val) : ℚ),
    fun i j => by simp only [min_comm, max_comm]⟩ e.val
def mrF (x cat : List Bool) (n : ℕ) (P : OPar) (i j : ℕ) : List Bool :=
  mrEnt (inBit x (n + 2 + i * n + j)) (decide (i < j)) (aV cat (gN2 n) P (min i j) (max i j))
def mrRows (x cat : List Bool) (n : ℕ) (P : OPar) (k : ℕ) : List Bool :=
  (List.range k).flatMap (fun i => (List.range n).flatMap (fun j => mrF x cat n P i j))
theorem mr_rows_succ (x cat : List Bool) (n : ℕ) (P : OPar) (k : ℕ) :
    mrRows x cat n P (k + 1) = mrRows x cat n P k ++ (List.range n).flatMap (fun j => mrF x cat n P k j) := by
  simp [mrRows, List.range_succ, List.flatMap_append]
theorem mr_flatMap_succ (f : ℕ → List Bool) (j : ℕ) :
    (List.range (j + 1)).flatMap f = (List.range j).flatMap f ++ f j := by
  simp [List.range_succ, List.flatMap_append]
theorem mr_flatten_map_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    ((l.flatMap f).map g).flatten = l.flatMap (fun a => ((f a).map g).flatten) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem mr_finRange_flatMap {β : Type*} (n : ℕ) (H : ℕ → List β) :
    (List.finRange n).flatMap (fun i : Fin n => H i.val) = (List.range n).flatMap H := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
theorem mr_entry {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar)
    (hpos : ∀ i j, i < n → j < n → 1 ≤ aV cat (gN2 n) P i j) (i j : Fin n) :
    ratBits (tutteEval G (mrA G cat P) i j) = mrF (graphBits G) cat n P i.val j.val := by
  unfold mrF
  rw [Orx.inBit_graphBits G i.val j.val i.isLt j.isLt]
  simp only [Fin.eta]
  unfold tutteEval
  by_cases h : G.Adj i j
  · simp only [dif_pos h]
    simp only [mrA, Sym2.lift_mk]
    by_cases hl : i < j
    · have hl' : i.val < j.val := hl
      rw [if_pos hl, min_eq_left hl'.le, max_eq_right hl'.le, mr_ratBits_nat]
      simp [hl', h]
    · have hl' : ¬ i.val < j.val := hl
      rw [if_neg hl, min_eq_right (not_lt.1 hl'), max_eq_left (not_lt.1 hl'),
        mr_ratBits_neg _ (hpos _ _ j.isLt i.isLt)]
      simp [hl', h]
  · simp only [dif_neg h, mr_ratBits_zero, mrEnt]
    simp [h]
theorem mr_matrixBits {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar)
    (hpos : ∀ i j, i < n → j < n → 1 ≤ aV cat (gN2 n) P i j) :
    matrixBits (tutteEval G (mrA G cat P)) = mrRows (graphBits G) cat n P n := by
  unfold matrixBits vertexPairs mrRows
  rw [mr_flatten_map_flatMap]
  simp only [List.map_map, Function.comp_def]
  have : ∀ i : Fin n, (List.map (fun x : Fin n => ratBits (tutteEval G (mrA G cat P) i x))
      (List.finRange n)).flatten = (List.range n).flatMap (fun j => mrF (graphBits G) cat n P i.val j) := by
    intro i
    rw [← mr_finRange_flatMap, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro j _
    exact mr_entry G cat P hpos i j
  simp only [this]
  exact mr_finRange_flatMap n (fun i => (List.range n).flatMap (fun j => mrF (graphBits G) cat n P i j))
theorem mr_M1_rank {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar)
    (hN : P.N = n) (hd : P.d = 0) (hz : P.zf = 0) (hm : P.mf = 0) :
    (M1 (graphBits G) cat n P).rank = (tutteEval G (mrA G cat P)).rank := by
  unfold M1
  rw [rank_matOf_congr hN]
  congr 1
  ext i j
  simp only [matOf, Matrix.map_apply]
  rw [tutteZ_entry G cat P i.val j.val (by rw [hd]; exact i.isLt) (by rw [hd]; exact j.isLt)]
  simp only [hz, ne_eq, not_true_eq_false, false_and, if_false]
  have hadj : (kG G P.d (keepM cat (gN2 n) P)).Adj ⟨i.val, by rw [hd]; exact i.isLt⟩
      ⟨j.val, by rw [hd]; exact j.isLt⟩ ↔ G.Adj i j := by
    simp only [kG, keepM, hm, decide_true, Bool.true_or, and_true, dummyAdj]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h; exact Or.inl ⟨i.isLt, j.isLt, h⟩
  unfold tutteEval
  by_cases h : G.Adj i j
  · rw [if_pos (hadj.2 h), dif_pos h]
    simp only [mrA, Sym2.lift_mk]
    by_cases hl : i < j
    · have hl' : i.val < j.val := hl
      rw [if_pos hl', if_pos hl, min_eq_left hl'.le, max_eq_right hl'.le]
    · have hl' : ¬ i.val < j.val := hl
      rw [if_neg hl', if_neg hl, min_eq_right (not_lt.1 hl'), max_eq_left (not_lt.1 hl')]
  · rw [if_neg (fun h' => h (hadj.1 h')), dif_neg h]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def mrI : Reg := rg 49
def mrJ : Reg := rg 50
def mrT : Reg := rg 51
def mrD : Reg := rg 52
def mrV : Reg := rg 53
def mrC : Reg := rg 54
def mrU : Reg := rg 55
def mrW : Reg := rg 56
def mrEmits : List Bool → Prog NR
  | [] => .skip
  | b :: l => .seq (.op (.emit b)) (mrEmits l)
theorem mr_emits : ∀ (l : List Bool) (s : St NR),
    Exec x w (mrEmits l) s { s with out := s.out ++ l } l.length
  | [], s => by simpa [mrEmits] using Exec.skip (x := x) (w := w) s
  | b :: l, s => by
    have h1 := Exec.op (x := x) (w := w) (Op.emit b) s
    have h2 := mr_emits l ((Op.emit b).sem x w s)
    have := Exec.seq h1 h2
    simp only [Op.sem, List.append_assoc, List.singleton_append] at this
    simpa [mrEmits, Nat.add_comm] using this
def mrPosSL : List SL := [.mul mrT mrI RN, .add mrT mrJ, .add mrT RN, .inc mrT, .inc mrT]
def mrAddrSL : List SL := [.mul mrT mrU RN2, .add mrT mrW, .mul mrT mrT P1St, .add mrT P1Sb]
def mrSelLt : List SL := [.mov mrU mrI, .mov mrW mrJ]
def mrSelGe : List SL := [.mov mrU mrJ, .mov mrW mrI]
def mrValP (L : LibOps) : Prog NR :=
  .seq (slProg L mrAddrSL) (.seq (L.readBits mrV mrT P1Sw 64) (slProg L [.add mrV P1Sp]))
def mrFrameP : Prog NR :=
  .seq (.op (.mov mrC mrV)) (.seq (mrBitLoop mrC true true) (.seq (.op (.emit false))
    (.seq (.op (.mov mrC mrV)) (mrBitLoop mrC true false))))
def mrAdjP (L : LibOps) : Prog NR :=
  .seq (.ite (.lt mrI mrJ) (.seq (.op (.emit false)) (slProg L mrSelLt))
      (.seq (.op (.emit true)) (slProg L mrSelGe)))
    (.seq (mrValP L) (.seq mrFrameP (mrEmits [true, false, true])))
def mrBodyP (L : LibOps) : Prog NR :=
  .seq (slProg L mrPosSL) (.seq (L.readIn mrD mrT 64) (.ite (.zero mrD) (mrEmits mrZeroBits) (mrAdjP L)))
def mrInnerP (L : LibOps) : Prog NR := .seq (.op (.clr mrJ)) (forUp mrJ RN (mrBodyP L))
def mrEmitP (L : LibOps) : Prog NR := .seq (.op (.clr mrI)) (forUp mrI RN (mrInnerP L))
theorem mr_frame (s : St NR) (v : ℕ) (hv : s.reg mrV = v) :
    ∃ t s', Exec x w mrFrameP s s' t ∧
      s'.out = s.out ++ (List.replicate (natBits v).length true ++ [false] ++ natBits v) ∧
      (∀ q, q ≠ mrC → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧
      t ≤ 8 * v + 6 ∧ s'.reg mrC = 0 := by
  have e1 := Exec.op (x := x) (w := w) (Op.mov mrC mrV) s
  set s1 := (Op.mov mrC mrV).sem x w s with hs1
  have hv1 : s1.reg mrC = v := by simp [hs1, Op.sem, setReg, hv]
  obtain ⟨t2, e2⟩ := mr_bit_loop (x := x) (w := w) mrC true true v s1 hv1
  set s2 : St NR := { s1 with reg := Function.update s1.reg mrC 0, out := s1.out ++ mrDig true true v }
  have e3 := Exec.op (x := x) (w := w) (Op.emit false) s2
  set s3 := (Op.emit false).sem x w s2 with hs3
  have e4 := Exec.op (x := x) (w := w) (Op.mov mrC mrV) s3
  set s4 := (Op.mov mrC mrV).sem x w s3 with hs4
  have hCV : mrC ≠ mrV := by decide
  have hv4 : s4.reg mrC = v := by
    simp [hs4, hs3, s2, hs1, Op.sem, setReg, Function.update_of_ne hCV.symm, hv]
  obtain ⟨t5, e5⟩ := mr_bit_loop (x := x) (w := w) mrC true false v s4 hv4
  refine ⟨_, _, Exec.seq e1 (Exec.seq e2.1 (Exec.seq e3 (Exec.seq e4 e5.1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs4, hs3, s2, hs1, Op.sem, setReg, mr_dig_ones, mr_dig_natBits]
  · intro q hq
    simp [hs4, hs3, s2, hs1, Op.sem, setReg, Function.update_of_ne hq]
  · simp [hs4, hs3, s2, hs1, Op.sem, setReg]
  · simp [hs4, hs3, s2, hs1, Op.sem, setReg]
  · simp [hs4, hs3, s2, hs1, Op.sem, setReg]
  · have := e2.2; have := e5.2; omega
  · simp
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
structure MrCtx (x : List Bool) (w n : ℕ) (c0 : List Bool) (P : OPar) : Prop where
  hn : 1 ≤ n
  hlen : x.length = n + 1 + n * n
  hb : GBounds n w c0.length
  hsw : P.sw < w
  hswB : P.sw ≤ gB n
  hsp : P.sp ≤ 1
  hpe : P.pe = 0
  hfld : ∀ e, e < gS n → P.sb + e * P.st + P.sw ≤ c0.length
def MrS (n : ℕ) (c0 : List Bool) (P : OPar) (s : St NR) : Prop :=
  s.cat = c0 ∧ Globals n s ∧ s.reg P1Sb = P.sb ∧ s.reg P1St = P.st ∧ s.reg P1Sw = P.sw ∧ s.reg P1Sp = P.sp
theorem mr_pos (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s : St NR) (hs : MrS n c0 P s) (hreg : RegOK w s) (hh : HeadsOK x s) (i j : ℕ)
    (hi : s.reg mrI = i) (hj : s.reg mrJ = j) (hin : i < n) (hjn : j < n) :
    Terminates x w (slProg L mrPosSL) s (fun s' => s'.reg mrT = n + 2 + i * n + j ∧
      (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      RegOK w s' ∧ HeadsOK x s') (mrPosSL.length * (20 * (w + 2))) := by
  have hRN : s.reg RN = n := hs.2.1.1
  have hb := hc.hb
  have hC : n + 1 + n * n ≤ c0.length := by have := hb.hV; nlinarith
  have hin' : i * n + j + n + 2 ≤ n + 1 + n * n := by nlinarith
  refine (slProg_ok L hL mrPosSL s s.reg (fun _ _ => rfl) ?_ hreg hh.1 hh.2).mono ?_ le_rfl
  · simp only [mrPosSL, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq, scr_rg_iff, slTb, libScr, mrT, mrI, mrJ, RN,
      Function.update_apply, rg_eq_rg_iff]
    simp only [mrI, mrJ, RN] at hi hj hRN
    norm_num [hi, hj, hRN]
    refine ⟨hb.hM _ _ (by omega) (by omega), hb.hA _ (by omega), hb.hA _ (by omega), hb.hA _ (by omega),
      hb.hA _ (by omega)⟩
  · rintro s' ⟨he, hc', ho, hr, h1, h2⟩
    refine ⟨?_, fun q hq => ?_, hc', ho, hr, h1, h2⟩
    · rw [he _ (by unfold Scr mrT; decide)]
      simp only [mrPosSL, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, mrT, mrI, mrJ, RN]
      simp only [mrI, mrJ, RN] at hi hj hRN
      norm_num [hi, hj, hRN]; ring
    · rw [he q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 51 (by
        simp only [mrPosSL, List.map_cons, List.map_nil, SL.dst, mrT, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
theorem mr_aV_eq {n : ℕ} {c0 : List Bool} {P : OPar} (hpe : P.pe = 0) (u v : ℕ) :
    aV c0 (gN2 n) P u v = bitsVal c0 (P.sb + (u * gN2 n + v) * P.st) P.sw + P.sp := by
  simp [aV, hpe, srcV]
theorem mr_val (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s : St NR) (hs : MrS n c0 P s) (hreg : RegOK w s) (hh : HeadsOK x s) (u v : ℕ)
    (hu : s.reg mrU = u) (hv : s.reg mrW = v) (hun : u < n) (hvn : v < n) :
    Terminates x w (mrValP L) s (fun s' => s'.reg mrV = aV c0 (gN2 n) P u v ∧
      (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      RegOK w s' ∧ HeadsOK x s') (5 * (20 * (w + 2)) + 10 * (3 * c0.length + w + 2)) := by
  obtain ⟨hcat, hgl, hsb, hst, hsw, hsp⟩ := hs
  have hRN2 : s.reg RN2 = 2 * n := hgl.2.1
  have hb := hc.hb
  have hS : gS n = 2 * n * (2 * n) := rfl
  have he : u * (2 * n) + v < gS n := by rw [hS]; nlinarith
  have hf := hc.hfld _ he
  have hf1 := hc.hfld 1 (by rw [hS]; nlinarith [hc.hn])
  have hstC : P.st ≤ c0.length := by omega
  have heC : u * (2 * n) + v ≤ c0.length := by have := hb.hS; omega
  have hn2C : 2 * n ≤ c0.length := by have := hb.hV; nlinarith
  have hprod : (u * (2 * n) + v) * P.st ≤ c0.length := by
    have : (u * (2 * n) + v) * P.st ≤ P.sb + (u * (2 * n) + v) * P.st + P.sw := by omega
    omega
  unfold mrValP
  refine Terminates.mono (B := mrAddrSL.length * (20 * (w + 2)) + (10 * (3 * c0.length + w + 2) + 1 * (20 * (w + 2))))
    ?_ (fun _ h => h) (by simp only [mrAddrSL, List.length_cons, List.length_nil]; omega)
  refine Terminates.seq (slProg_ok L hL mrAddrSL s s.reg (fun _ _ => rfl) ?_ hreg hh.1 hh.2) fun s1 h1 => ?_
  · simp only [mrAddrSL, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq, scr_rg_iff, slTb, libScr, mrT, mrU, mrW, RN2, P1St, P1Sb,
      Function.update_apply, rg_eq_rg_iff]
    simp only [mrU, mrW, RN2, P1St, P1Sb] at hu hv hRN2 hst hsb
    norm_num [hu, hv, hRN2, hst, hsb]
    refine ⟨hb.hM _ _ (by nlinarith) hn2C, hb.hA _ (by omega), hb.hM _ _ heC hstC, hb.hA _ (by omega)⟩
  obtain ⟨e1, c1, o1, r1, k1h, k1c⟩ := h1
  have t1 : s1.reg mrT = P.sb + (u * gN2 n + v) * P.st := by
    rw [e1 _ (by unfold Scr mrT; decide)]
    simp only [mrAddrSL, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, mrT, mrU, mrW,
      RN2, P1St, P1Sb]
    simp only [mrU, mrW, RN2, P1St, P1Sb] at hu hv hRN2 hst hsb
    norm_num [hu, hv, hRN2, hst, hsb]; unfold gN2; ring
  have f1 : ∀ q : Reg, q.val < 51 → s1.reg q = s.reg q := fun q hq => by
    rw [e1 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 51 (by
      simp only [mrAddrSL, List.map_cons, List.map_nil, SL.dst, mrT, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have sw1 : s1.reg P1Sw = P.sw := by rw [f1 _ (by unfold P1Sw; decide)]; exact hsw
  have sp1 : s1.reg P1Sp = P.sp := by rw [f1 _ (by unfold P1Sp; decide)]; exact hsp
  have cat1 : s1.cat = c0 := c1.trans hcat
  obtain ⟨s2, t2, ex2, ⟨hv2, hfr2, hr2, -⟩, ht2⟩ := hL.readBits x w mrV mrT P1Sw 64 s1 (by norm_num)
    (by unfold Scr mrV; decide) (by unfold Scr mrT; decide) (by unfold Scr P1Sw; decide) r1
    (by rw [sw1]; exact hc.hsw) k1c (by rw [t1, sw1, cat1]; exact hf)
  have hh2 := Exec.heads ex2 k1h k1c
  have f2 : ∀ q : Reg, q.val < 51 → s2.reg q = s.reg q := fun q hq => by
    have hq' : ¬ (q = mrV ∨ Scr 64 libScr q) := by
      rintro (h | h)
      · subst h; exact absurd hq (by unfold mrV; decide)
      · unfold Scr at h; omega
    rw [hfr2.1 q hq']
    exact f1 q hq
  have hbv : bitsVal c0 (P.sb + (u * gN2 n + v) * P.st) P.sw < 2 ^ gB n :=
    lt_of_lt_of_le (bitsVal_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) hc.hswB)
  have v2 : s2.reg mrV = bitsVal c0 (P.sb + (u * gN2 n + v) * P.st) P.sw := by rw [hv2, t1, sw1, cat1]
  have sp2 : s2.reg P1Sp = P.sp := by rw [f2 _ (by unfold P1Sp; decide)]; exact hsp
  have hsum : s2.reg mrV + s2.reg P1Sp < 2 ^ w := by
    rw [v2, sp2]; apply hb.hA; have := hb.hP; have := hc.hsp; omega
  obtain ⟨s3, t3, ex3, ⟨e3, c3, o3, r3, k3h, k3c⟩, ht3⟩ := slProg_ok (x := x) L hL [.add mrV P1Sp] s2 s2.reg
    (fun _ _ => rfl) (by
      refine ⟨⟨?_, hsum⟩, trivial⟩
      intro q hq
      simp only [SL.regs, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · unfold Scr mrV; decide
      · unfold Scr P1Sp; decide) hr2 hh2.1 hh2.2
  refine ⟨s3, _, Exec.seq ex2 ex3, ⟨?_, fun q hq => ?_, ?_, ?_, r3, k3h, k3c⟩, ?_⟩
  · rw [e3 _ (by unfold Scr mrV; decide)]
    simp only [slEval, SL.eval, SL.dst, SL.val, Function.update_apply, if_true, rg_eq_rg_iff, mrV, P1Sp]
    simp only [mrV] at v2
    norm_num [v2, sp2]
    rw [mr_aV_eq hc.hpe]
    simp only [P1Sp] at sp2; rw [sp2]
  · rw [e3 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 51 (by
      simp only [List.map_cons, List.map_nil, SL.dst, mrV, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
    exact f2 q hq
  · rw [c3, hfr2.2.1, c1]
  · rw [o3, hfr2.2.2, o1]
  · simp only [List.length_cons, List.length_nil] at ht3
    rw [t1, sw1] at ht2
    suffices t2 ≤ 10 * (3 * c0.length + w + 2) by omega
    have hk1 : s1.ch ≤ c0.length := by rw [← cat1]; exact k1c
    have : P.sb + (u * gN2 n + v) * P.st ≤ c0.length := by unfold gN2; omega
    have := hc.hsw
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem mr_noscr (a : ℕ) (h : a < 500) : ¬ Scr slTb libScr (rg a) := by
  rw [scr_rg_iff]; show ¬ (500 ≤ a % 512 ∧ a % 512 < 500 + 8); omega
theorem mr_noscr64 (a : ℕ) (h : a < 64) : ¬ Scr 64 libScr (rg a) := by
  rw [scr_rg_iff]; show ¬ (64 ≤ a % 512 ∧ a % 512 < 64 + 8); omega
theorem mr_S_of {n : ℕ} {c0 : List Bool} {P : OPar} {s s' : St NR} (hs : MrS n c0 P s)
    (hf : ∀ q : Reg, q.val < 49 → s'.reg q = s.reg q) (hc : s'.cat = s.cat) : MrS n c0 P s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨hc.trans h1, globals_of h2 (fun q hq => hf q (by omega)), ?_, ?_, ?_, ?_⟩
  · rw [hf _ (by unfold P1Sb; decide)]; exact h3
  · rw [hf _ (by unfold P1St; decide)]; exact h4
  · rw [hf _ (by unfold P1Sw; decide)]; exact h5
  · rw [hf _ (by unfold P1Sp; decide)]; exact h6
theorem mr_aV_le {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P) (u v : ℕ) :
    aV c0 (gN2 n) P u v ≤ c0.length + 1 := by
  rw [mr_aV_eq hc.hpe]
  have h1 : bitsVal c0 (P.sb + (u * gN2 n + v) * P.st) P.sw < 2 ^ gB n :=
    lt_of_lt_of_le (bitsVal_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) hc.hswB)
  have := hc.hb.hP; have := hc.hsp; omega
theorem mr_selB (L : LibOps) (hL : LibOK L) (s : St NR) (hreg : RegOK w s) (hh : HeadsOK x s)
    (b : Bool) (a1 a2 : Reg) (hn1 : ¬ Scr slTb libScr a1) (hn2 : ¬ Scr slTb libScr a2) (h2U : a2 ≠ mrU)
    (hv1 : s.reg a1 < 2 ^ w) (hv2 : s.reg a2 < 2 ^ w) :
    Terminates x w (.seq (.op (.emit b)) (slProg L [.mov mrU a1, .mov mrW a2])) s
      (fun s' => s'.out = s.out ++ [b] ∧ s'.reg mrU = s.reg a1 ∧ s'.reg mrW = s.reg a2 ∧
        (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ RegOK w s' ∧ HeadsOK x s')
      (1 + 2 * (20 * (w + 2))) := by
  refine Terminates.seq (B₂ := 2 * (20 * (w + 2))) (Terminates.op' (Q := fun s' => s' = (Op.emit b).sem x w s) rfl) (fun s1 hs1 => ?_)
  subst hs1
  refine Terminates.mono (B' := 2 * (20 * (w + 2)))
    (slProg_ok L hL [.mov mrU a1, .mov mrW a2] _ s.reg (fun _ _ => rfl) ?_ hreg hh.1 hh.2) ?_
    (by simp only [List.length_cons, List.length_nil]; omega)
  · refine ⟨⟨?_, hv1⟩, ⟨?_, ?_⟩, trivial⟩
    · intro q hq
      simp only [SL.regs, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact mr_noscr 55 (by norm_num)
      · exact hn1
    · intro q hq
      simp only [SL.regs, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact mr_noscr 56 (by norm_num)
      · exact hn2
    · show Function.update s.reg mrU (s.reg a1) a2 < 2 ^ w
      rw [Function.update_of_ne h2U]; exact hv2
  · rintro s' ⟨he, hc', ho, hr, h1, h2⟩
    refine ⟨ho, ?_, ?_, fun q hq => ?_, hc', hr, h1, h2⟩
    · rw [he mrU (mr_noscr 55 (by norm_num))]
      show Function.update (Function.update s.reg mrU (s.reg a1)) mrW
        (Function.update s.reg mrU (s.reg a1) a2) mrU = s.reg a1
      rw [Function.update_of_ne (by decide), Function.update_self]
    · rw [he mrW (mr_noscr 56 (by norm_num))]
      show Function.update (Function.update s.reg mrU (s.reg a1)) mrW
        (Function.update s.reg mrU (s.reg a1) a2) mrW = s.reg a2
      rw [Function.update_self, Function.update_of_ne h2U]
    · rw [he q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 51 (by
        simp only [List.map_cons, List.map_nil, SL.dst, mrU, mrW, rg_val_eq, NR, Nat.reduceMod]; decide)
        ⟨Nat.zero_le _, hq⟩]
theorem mr_sel (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s : St NR) (hreg : RegOK w s) (hh : HeadsOK x s) (i j : ℕ)
    (hi : s.reg mrI = i) (hj : s.reg mrJ = j) (hin : i < n) (hjn : j < n) :
    Terminates x w (.ite (.lt mrI mrJ) (.seq (.op (.emit false)) (slProg L mrSelLt))
      (.seq (.op (.emit true)) (slProg L mrSelGe))) s
      (fun s' => s'.out = s.out ++ [!decide (i < j)] ∧ s'.reg mrU = min i j ∧ s'.reg mrW = max i j ∧
        (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ RegOK w s' ∧ HeadsOK x s')
      (1 + 2 * (20 * (w + 2)) + 1) := by
  have hb := hc.hb
  have hC : n ≤ c0.length := by have := hb.hV; nlinarith
  have hiw : i < 2 ^ w := hb.hA _ (by omega)
  have hjw : j < 2 ^ w := hb.hA _ (by omega)
  apply Terminates.ite
  · intro hcnd
    have hij : i < j := by simpa [Cond.eval, hi, hj] using hcnd
    refine (mr_selB L hL s hreg hh false mrI mrJ (mr_noscr 49 (by norm_num)) (mr_noscr 50 (by norm_num))
      (by decide) (by rw [hi]; exact hiw) (by rw [hj]; exact hjw)).mono ?_ le_rfl
    rintro s' ⟨o, u, v, f, c, r, h⟩
    refine ⟨by rw [o]; simp [hij], ?_, ?_, f, c, r, h⟩
    · rw [u, hi, Nat.min_eq_left hij.le]
    · rw [v, hj, Nat.max_eq_right hij.le]
  · intro hcnd
    have hij : ¬ i < j := by simpa [Cond.eval, hi, hj] using hcnd
    refine (mr_selB L hL s hreg hh true mrJ mrI (mr_noscr 50 (by norm_num)) (mr_noscr 49 (by norm_num))
      (by decide) (by rw [hj]; exact hjw) (by rw [hi]; exact hiw)).mono ?_ le_rfl
    rintro s' ⟨o, u, v, f, c, r, h⟩
    refine ⟨by rw [o]; simp [hij], ?_, ?_, f, c, r, h⟩
    · rw [u, hj, Nat.min_eq_right (by omega)]
    · rw [v, hi, Nat.max_eq_left (by omega)]
def mrAC (w C : ℕ) : ℕ := 200 * (w + 2) + 40 * C + 20 * w + 50
theorem mr_adj (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s : St NR) (hs : MrS n c0 P s) (hreg : RegOK w s) (hh : HeadsOK x s) (i j : ℕ)
    (hi : s.reg mrI = i) (hj : s.reg mrJ = j) (hin : i < n) (hjn : j < n) :
    Terminates x w (mrAdjP L) s (fun s' =>
      s'.out = s.out ++ mrEnt true (decide (i < j)) (aV c0 (gN2 n) P (min i j) (max i j)) ∧
      (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ RegOK w s' ∧ HeadsOK x s')
      (mrAC w c0.length) := by
  obtain ⟨s1, t1, e1, ⟨o1, u1, w1, f1, c1, r1, h1⟩, ht1⟩ := mr_sel L hL hc s hreg hh i j hi hj hin hjn
  have hs1 : MrS n c0 P s1 := mr_S_of hs (fun q hq => f1 q (by omega)) c1
  obtain ⟨s2, t2, e2, ⟨v2, f2, c2, o2, r2, h2⟩, ht2⟩ :=
    mr_val L hL hc s1 hs1 r1 h1 (min i j) (max i j) u1 w1 (by omega) (by omega)
  obtain ⟨t3, s3, e3, o3, f3, c3, ih3, ch3, ht3, z3⟩ := mr_frame (x := x) (w := w) s2 _ v2
  have e4 := mr_emits (x := x) (w := w) [true, false, true] s3
  have hav := mr_aV_le hc (min i j) (max i j)
  refine ⟨_, _, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 e4)), ⟨?_, fun q hq => ?_, ?_, ?_, ?_⟩, ?_⟩
  · show s3.out ++ [true, false, true] = _
    rw [o3, o2, o1]; simp [mrEnt, List.append_assoc]
  · show s3.reg q = s.reg q
    rw [f3 q (by rintro rfl; revert hq; unfold mrC; decide), f2 q hq, f1 q hq]
  · show s3.cat = s.cat
    rw [c3, c2, c1]
  · intro q
    show s3.reg q < 2 ^ w
    by_cases hq : q = mrC
    · rw [hq, z3]; positivity
    · rw [f3 q hq]; exact r2 q
  · exact ⟨by show s3.ih ≤ _; rw [ih3]; exact h2.1, by show s3.ch ≤ s3.cat.length; rw [ch3, c3]; exact h2.2⟩
  · simp only [List.length_cons, List.length_nil]
    unfold mrAC
    omega
def mrBC (w C : ℕ) : ℕ := 400 * (w + C + 2)
theorem mr_body (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s : St NR) (hs : MrS n c0 P s) (hreg : RegOK w s) (hh : HeadsOK x s) (i j : ℕ)
    (hi : s.reg mrI = i) (hj : s.reg mrJ = j) (hin : i < n) (hjn : j < n) :
    Terminates x w (mrBodyP L) s (fun s' => s'.out = s.out ++ mrF x c0 n P i j ∧
      (∀ q : Reg, q.val < 51 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ RegOK w s' ∧ HeadsOK x s')
      (mrBC w c0.length) := by
  have hb := hc.hb
  have hxl : x.length + 1 ≤ c0.length := by rw [hc.hlen]; have := hb.hV; nlinarith
  have hp : n + 2 + i * n + j ≤ x.length := by rw [hc.hlen]; nlinarith
  have hw : 1 ≤ w := by
    have := hb.hA 1 (by omega)
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at this
    · exact h
  obtain ⟨s1, t1, e1, ⟨p1, f1, c1, o1, r1, h1⟩, ht1⟩ := mr_pos L hL hc s hs hreg hh i j hi hj hin hjn
  obtain ⟨s2, t2, e2, ⟨d2, ⟨f2, c2, o2⟩, r2, -⟩, ht2⟩ := hL.readIn x w mrD mrT 64 s1 (by norm_num)
    (mr_noscr64 52 (by norm_num)) (mr_noscr64 51 (by norm_num)) r1 hw h1.1 (by rw [p1]; omega)
  have hh2 := Exec.heads e2 h1.1 h1.2
  have f12 : ∀ q : Reg, q.val < 51 → s2.reg q = s.reg q := fun q hq => by
    rw [f2 q (by
      rintro (h | h)
      · subst h; exact absurd hq (by unfold mrD; decide)
      · unfold Scr at h; omega), f1 q hq]
  have hs2 : MrS n c0 P s2 := mr_S_of hs (fun q hq => f12 q (by omega)) (c2.trans c1)
  have hi2 : s2.reg mrI = i := by rw [f12 _ (by unfold mrI; decide)]; exact hi
  have hj2 : s2.reg mrJ = j := by rw [f12 _ (by unfold mrJ; decide)]; exact hj
  rw [p1] at d2 ht2
  have hih : s1.ih ≤ x.length + 1 := h1.1
  simp only [mrPosSL, List.length_cons, List.length_nil] at ht1
  by_cases hadj : inBit x (n + 2 + i * n + j) = true
  · have hd : (Cond.zero mrD).eval x s2 = false := by simp [Cond.eval, d2, hadj]
    obtain ⟨s3, t3, e3, ⟨o3, f3, c3, r3, h3⟩, ht3⟩ := mr_adj L hL hc s2 hs2 r2 hh2 i j hi2 hj2 hin hjn
    refine ⟨s3, _, Exec.seq e1 (Exec.seq e2 (Exec.iteF hd e3)), ⟨?_, fun q hq => ?_, ?_, r3, h3⟩, ?_⟩
    · rw [o3, o2, o1]; simp [mrF, hadj]
    · rw [f3 q hq, f12 q hq]
    · rw [c3, c2, c1]
    · unfold mrBC; unfold mrAC at ht3; omega
  · have hd : (Cond.zero mrD).eval x s2 = true := by simp [Cond.eval, d2, hadj]
    have e3 := mr_emits (x := x) (w := w) mrZeroBits s2
    refine ⟨_, _, Exec.seq e1 (Exec.seq e2 (Exec.iteT hd e3)), ⟨?_, fun q hq => ?_, ?_, r2, hh2⟩, ?_⟩
    · show s2.out ++ mrZeroBits = _
      rw [o2, o1]; simp [mrF, mrEnt, hadj]
    · exact f12 q hq
    · show s2.cat = s.cat
      rw [c2, c1]
    · simp only [mrZeroBits, List.length_cons, List.length_nil]
      unfold mrBC; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem mr_inner (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s0 : St NR) (hs0 : MrS n c0 P s0) (hreg : RegOK w s0) (hh : HeadsOK x s0) (i : ℕ)
    (hi : s0.reg mrI = i) (hin : i < n) :
    Terminates x w (mrInnerP L) s0 (fun s' =>
      s'.out = s0.out ++ (List.range n).flatMap (fun j => mrF x c0 n P i j) ∧
      (∀ q : Reg, q.val < 51 → q ≠ mrJ → s'.reg q = s0.reg q) ∧ s'.cat = s0.cat ∧ RegOK w s' ∧
      HeadsOK x s') (1 + (n + 1) * (mrBC w c0.length + 2)) := by
  have hRN : s0.reg RN = n := hs0.2.1.1
  have hb := hc.hb
  have hnw : n < 2 ^ w := hb.hA _ (by have := hb.hV; nlinarith)
  have hNJ : RN ≠ mrJ := by decide
  have hIJ : mrI ≠ mrJ := by decide
  unfold mrInnerP
  refine Terminates.seq (B₂ := (n + 1) * (mrBC w c0.length + 2))
    (Terminates.op' (Q := fun s' => s' = (Op.clr mrJ).sem x w s0) rfl) (fun s1 hs1 => ?_)
  subst hs1
  let I : ℕ → St NR → Prop := fun k s =>
    s.out = s0.out ++ (List.range k).flatMap (fun j => mrF x c0 n P i j) ∧
    (∀ q : Reg, q.val < 51 → q ≠ mrJ → s.reg q = s0.reg q) ∧ s.cat = s0.cat ∧
    (∀ q, q ≠ mrJ → s.reg q < 2 ^ w) ∧ HeadsOK x s
  have key := Terminates.forUp (x := x) (w := w) (i := mrJ) (n := RN) (body := mrBodyP L) I n
    (mrBC w c0.length) hnw
    (fun k s v ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun q hq hqJ => by rw [setReg_reg_ne _ _ hqJ]; exact h2 q hq hqJ,
      h3, fun q hqJ => by rw [setReg_reg_ne _ _ hqJ]; exact h4 q hqJ, h5⟩)
    (fun k s hk ⟨h1, h2, h3, h4, h5⟩ hsk hsn => by
      have hr : RegOK w s := fun q => by
        by_cases hq : q = mrJ
        · rw [hq, hsk]; omega
        · exact h4 q hq
      have hS : MrS n c0 P s := by
        refine mr_S_of hs0 (fun q hq => h2 q (by omega) ?_) h3
        rintro rfl; exact absurd hq (by unfold mrJ; decide)
      have hi' : s.reg mrI = i := by rw [h2 _ (by unfold mrI; decide) hIJ]; exact hi
      refine (mr_body L hL hc s hS hr h5 i k hi' hsk hin hk).mono ?_ le_rfl
      rintro s' ⟨o, f, c, r, h⟩
      refine ⟨⟨?_, fun q hq hqJ => (f q hq).trans (h2 q hq hqJ), c.trans h3, fun q _ => r q, h⟩, ?_, ?_⟩
      · rw [o, h1, mr_flatMap_succ, List.append_assoc]
      · rw [f _ (by unfold mrJ; decide)]; exact hsk
      · rw [f _ (by unfold RN; decide)]; exact hsn)
    0 ((Op.clr mrJ).sem x w s0) (Nat.zero_le _)
    ⟨by simp [Op.sem, setReg], fun q _ hqJ => setReg_reg_ne _ _ hqJ, rfl,
      fun q hqJ => by rw [show (Op.clr mrJ).sem x w s0 = setReg s0 mrJ 0 from rfl, setReg_reg_ne _ _ hqJ]; exact hreg q,
      hh⟩
    (by simp [Op.sem]) (by rw [show (Op.clr mrJ).sem x w s0 = setReg s0 mrJ 0 from rfl, setReg_reg_ne _ _ hNJ]; exact hRN)
  refine key.mono ?_ (le_of_eq (by rw [Nat.sub_zero]))
  rintro s' ⟨⟨h1, h2, h3, h4, h5⟩, hJ, -⟩
  refine ⟨h1, h2, h3, fun q => ?_, h5⟩
  by_cases hq : q = mrJ
  · rw [hq, hJ]; exact hnw
  · exact h4 q hq
def mrEC (n w C : ℕ) : ℕ := 1 + (n + 1) * (1 + (n + 1) * (mrBC w C + 2) + 2)
theorem mr_emitAll (L : LibOps) (hL : LibOK L) {n : ℕ} {c0 : List Bool} {P : OPar} (hc : MrCtx x w n c0 P)
    (s0 : St NR) (hs0 : MrS n c0 P s0) (hreg : RegOK w s0) (hh : HeadsOK x s0) :
    Terminates x w (mrEmitP L) s0 (fun s' => s'.out = s0.out ++ mrRows x c0 n P n ∧
      (∀ q : Reg, q.val < 49 → s'.reg q = s0.reg q) ∧ s'.cat = s0.cat ∧ RegOK w s' ∧
      HeadsOK x s') (mrEC n w c0.length) := by
  have hRN : s0.reg RN = n := hs0.2.1.1
  have hb := hc.hb
  have hnw : n < 2 ^ w := hb.hA _ (by have := hb.hV; nlinarith)
  have hNI : RN ≠ mrI := by decide
  unfold mrEmitP mrEC
  refine Terminates.seq (B₂ := (n + 1) * (1 + (n + 1) * (mrBC w c0.length + 2) + 2))
    (Terminates.op' (Q := fun s' => s' = (Op.clr mrI).sem x w s0) rfl) (fun s1 hs1 => ?_)
  subst hs1
  let I : ℕ → St NR → Prop := fun k s =>
    s.out = s0.out ++ mrRows x c0 n P k ∧
    (∀ q : Reg, q.val < 49 → s.reg q = s0.reg q) ∧ s.cat = s0.cat ∧
    (∀ q, q ≠ mrI → s.reg q < 2 ^ w) ∧ HeadsOK x s
  have hlow : ∀ q : Reg, q.val < 49 → q ≠ mrI := by
    rintro q hq rfl; exact absurd hq (by unfold mrI; decide)
  have key := Terminates.forUp (x := x) (w := w) (i := mrI) (n := RN) (body := mrInnerP L) I n
    (1 + (n + 1) * (mrBC w c0.length + 2)) hnw
    (fun k s v ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun q hq => by rw [setReg_reg_ne _ _ (hlow q hq)]; exact h2 q hq,
      h3, fun q hqI => by rw [setReg_reg_ne _ _ hqI]; exact h4 q hqI, h5⟩)
    (fun k s hk ⟨h1, h2, h3, h4, h5⟩ hsk hsn => by
      have hr : RegOK w s := fun q => by
        by_cases hq : q = mrI
        · rw [hq, hsk]; omega
        · exact h4 q hq
      have hS : MrS n c0 P s := mr_S_of hs0 h2 h3
      refine (mr_inner L hL hc s hS hr h5 k hsk hk).mono ?_ le_rfl
      rintro s' ⟨o, f, c, r, h⟩
      refine ⟨⟨?_, fun q hq => (f q (by omega) (by rintro rfl; exact absurd hq (by unfold mrJ; decide))).trans (h2 q hq),
        c.trans h3, fun q _ => r q, h⟩, ?_, ?_⟩
      · rw [o, h1, mr_rows_succ, List.append_assoc]
      · rw [f _ (by unfold mrI; decide) (by decide)]; exact hsk
      · rw [f _ (by unfold RN; decide) (by decide)]; exact hsn)
    0 ((Op.clr mrI).sem x w s0) (Nat.zero_le _)
    ⟨by simp [Op.sem, setReg, mrRows], fun q hq => setReg_reg_ne _ _ (hlow q hq), rfl,
      fun q hqI => by rw [show (Op.clr mrI).sem x w s0 = setReg s0 mrI 0 from rfl, setReg_reg_ne _ _ hqI]; exact hreg q,
      hh⟩
    (by simp [Op.sem]) (by rw [show (Op.clr mrI).sem x w s0 = setReg s0 mrI 0 from rfl, setReg_reg_ne _ _ hNI]; exact hRN)
  refine key.mono ?_ (le_of_eq (by rw [Nat.sub_zero]))
  rintro s' ⟨⟨h1, h2, h3, h4, h5⟩, hJ, -⟩
  refine ⟨h1, h2, h3, fun q => ?_, h5⟩
  by_cases hq : q = mrI
  · rw [hq, hJ]; exact hnw
  · exact h4 q hq
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem mr_gBounds (n C w : ℕ) (hn : 1 ≤ n) (hW : WideOK n C w) (hU : gU n ≤ C) : GBounds n w C := by
  have hb := gBounds_of n C w hn hW hU
  have hESZ : gK n + 1 ≤ gESZ n := by
    unfold gESZ
    have : 1 ≤ 64 * (gN2 n + 3) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have eU : gU n = gEB n + gESZ n := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have hlg1 : 1 ≤ gLg n := by unfold gLg; omega
  have hV : 4 * n * n + 4 * n + 4 < 2 ^ gLg n := by
    unfold gLg; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hlgb : 2 ^ gLg n ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB; omega)
  have eN2 : gN2 n = 2 * n := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  have hN2 : 2 ≤ gN2 n := by omega
  have hS1 : 1 ≤ gS n := by rw [eS]; nlinarith
  have hBS1 : 1 ≤ gBS n := by rw [eBS]; nlinarith
  have hgs1 : 1 ≤ gs n := by omega
  have hNP' : gN2 n * 2 ^ gB n + 1 ≤ gs n * (gN2 n * 2 ^ gB n + 1) := Nat.le_mul_of_pos_left _ hgs1
  have hP' : 2 ^ gB n ≤ gN2 n * 2 ^ gB n := Nat.le_mul_of_pos_left _ (by omega)
  have hgs' : gs n ≤ gs n * (gN2 n * 2 ^ gB n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h17 : 17 * gLg n ≤ gN2 n * (gLg n + 2 * gB n) := by
    have : gLg n + 2 * gB n = 17 * gLg n := by omega
    rw [this]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS' : gS n ≤ gS n * gBS n := Nat.le_mul_of_pos_right _ hBS1
  have hBS' : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  have hBB : gB n ≤ gBS n := by rw [eBS]; exact Nat.le_mul_of_pos_left _ hS1
  have h4 : 4 * (n * n) = 4 * n * n := by ring
  refine ⟨fun a ha => hb.hA a (by omega), fun a b ha hb' => hb.hM a b (by omega) (by omega), hn, hlg1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
def mraMainP (L : LibOps) (P1 : P1Ops) : Prog NR :=
  .seq (slProg L preA) (.seq (P1.fwd 64) (.seq (mrEmitP L) (P1.restore 64)))
def mraMainCost (n L C w : ℕ) : ℕ :=
  preA.length * (20 * (w + 2)) + (pc n L C w 40 + (mrEC n w C + pc n L C w 40))
theorem mraMain_ok (L : LibOps) (hL : LibOK L) (P1 : P1Ops) (hP1 : P1OK P1) (hPf : PfFacts)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hx : x = graphBits G) (s : St NR) (hs : StdPre x w n s)
    (hout : s.out = []) :
    Terminates x w (mraMainP L P1) s (fun s' => s'.cat = s.cat ∧ maximumRankRelation x s'.out)
      (mraMainCost n x.length s.cat.length w) := by
  have hs0 := hs
  obtain ⟨hn, hlen, hgl, hreg, hheads, hU, hW⟩ := hs0
  have hb := gBounds_of n s.cat.length w hn hW hU
  have hA := hb.hA
  have hp0 : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  unfold mraMainP mraMainCost
  refine Terminates.seq (slProg_ok L hL preA s s.reg (fun _ _ => rfl) ?_ hreg hheads.1 hheads.2)
    fun s1 h1 => ?_
  · simp [preA, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff,
      scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0]
    exact hreg _
  obtain ⟨e1, c1, o1, r1, k1h, k1c⟩ := h1
  have k1 : HeadsOK x s1 := ⟨k1h, k1c⟩
  have g1 : ∀ q : Reg, q.val < 16 → s1.reg q = s.reg q := by
    intro q hq
    rw [e1 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [preA, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have v1 : s1.reg RDd = 0 ∧ s1.reg RDim = n ∧ s1.reg P1Base = 0 := by
    have hRN := hgl.1
    simp only [RN] at hRN
    refine ⟨?_, ?_, ?_⟩ <;> (rw [e1 _ (by unfold Scr; decide)]; simp [preA, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hRN])
  have std1 : StdPre x w n s1 := stdPre_of hs g1 r1 k1 (by rw [c1])
  refine Terminates.seq (Terminates.bnd (hP1.ok x w n G 0 0 64 s1 hx std1 v1.1 (by rw [v1.2.1]; rfl) (by omega)
    v1.2.2 (by unfold p1Size gEB; omega) (by norm_num) (by norm_num)) (le_of_eq (by rw [c1])))
    fun s2 h2 => ?_
  obtain ⟨hpost2, hrest2⟩ := h2
  obtain ⟨hr2, hrank2, hsw2, hsp2, hfld2, hval2, hlen2, hcat2, hfr2, hbase2, hout2, hreg2, hheads2⟩ := hpost2
  set P := p1Src s2 { opar s1 with pe := 0, zf := 0, mf := 0 } with hPdef
  have g2 : ∀ q : Reg, q.val < 16 → s2.reg q = s1.reg q := fun q hq =>
    hfr2 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have hl2 : s2.cat.length = s.cat.length := by rw [hlen2, c1]
  have hctx : MrCtx x w n s2.cat P := by
    have hbC := mr_gBounds n s2.cat.length w hn (by rw [hl2]; exact hW) (by rw [hl2]; exact hU)
    refine ⟨hn, hlen, hbC, ?_, hsw2, hsp2, rfl, fun e he => ?_⟩
    · by_contra hcon
      push Not at hcon
      have h1 : 2 ^ w ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (le_trans hcon hsw2)
      have h2 := hbC.hA (2 ^ gB n) hbC.hP
      omega
    · have := (hfld2 e he).2
      have hp : p1Size n ≤ gEB n := by unfold p1Size gEB; omega
      have : gEB n ≤ gU n := by unfold gU; omega
      rw [hl2]; omega
  have hS2 : MrS n s2.cat P s2 :=
    ⟨rfl, globals_of hgl (fun q hq => (g2 q hq).trans (g1 q hq)), rfl, rfl, rfl, rfl⟩
  refine Terminates.seq (Terminates.bnd (mr_emitAll L hL hctx s2 hS2 hreg2 hheads2)
    (le_of_eq (by rw [hl2]))) fun s3 h3 => ?_
  obtain ⟨o3, f3, c3, r3, k3⟩ := h3
  have std3 : StdPre x w n s3 :=
    stdPre_of hs (fun q hq => (f3 q (by omega)).trans ((g2 q hq).trans (g1 q hq))) r3 k3
      (by rw [c3, hl2])
  have p3 : ∀ q : Reg, P1Reg q → s3.reg q = s2.reg q := fun q hq => f3 q (by unfold P1Reg at hq; omega)
  refine (Terminates.bnd (hrest2 s3 std3 p3 (by rw [c3]) (fun i _ _ => by rw [c3]))
    (le_of_eq (by rw [c1]))).mono (fun s4 h4 => ?_) le_rfl
  obtain ⟨hlen4, hcat4, hfr4, hout4, hreg4, hheads4⟩ := h4
  refine ⟨?_, ?_⟩
  · apply list_ext_getD (by rw [hlen4, c3, hlen2, c1])
    intro i
    rw [hcat4 i]
    split_ifs with hi
    · rw [c1]
    · rw [c3, hcat2 i (by omega), c1]
  · have hpos : ∀ i j, i < n → j < n → 1 ≤ aV s2.cat (gN2 n) P i j := fun i j hi hj =>
      (hval2 i j (by omega) (by omega)).1
    have hN : P.N = n := v1.2.1
    have hd : P.d = 0 := v1.1
    have hrk : (tutteEval G (mrA G s2.cat P)).rank = 2 * matchingNumber G := by
      rw [← mr_M1_rank G s2.cat P hN hd rfl rfl, ← hx, hrank2, matchingNumber_dummyG_zero]
    refine ⟨n, G, mrA G s2.cat P, hx, ?_, mr_rank_eq_generic hPf G _ hrk⟩
    rw [hout4, o3, hout2, o1, hout, List.nil_append, mr_matrixBits G s2.cat P hpos, hx]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem mr_ec_le (n w C Z : ℕ) (h1 : n + 1 ≤ Z) (h2 : w + C + 2 ≤ Z) : mrEC n w C ≤ 1000 * Z ^ 3 := by
  unfold mrEC mrBC
  have hZ : 1 ≤ Z := by omega
  have a1 : 400 * (w + C + 2) + 2 ≤ 400 * Z + 2 := by omega
  have a2 : (n + 1) * (400 * (w + C + 2) + 2) ≤ Z * (400 * Z + 2) := Nat.mul_le_mul h1 a1
  have a3 : (n + 1) * (1 + (n + 1) * (400 * (w + C + 2) + 2) + 2) ≤ Z * (1 + Z * (400 * Z + 2) + 2) :=
    Nat.mul_le_mul h1 (by omega)
  have b1 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  have b2 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have b3 : Z ≤ Z ^ 2 := by nlinarith
  have e : Z * (1 + Z * (400 * Z + 2) + 2) = 400 * Z ^ 3 + 2 * Z ^ 2 + 3 * Z := by ring
  omega
theorem mr_rank_zero (G : SimpleGraph (Fin 0)) (a : G.edgeSet → ℚ) :
    (tutteEval G a).rank = (genericTutte G).rank := by
  have h1 := Matrix.rank_le_card_width (tutteEval G a)
  have h2 := Matrix.rank_le_card_width (genericTutte G)
  simp only [Fintype.card_fin] at h1 h2
  omega
def mraProg (L : LibOps) (P1 : P1Ops) : Prog NR :=
  .seq (cntP RN) (.ite (.zero RN) .skip (.seq (globP L) (mraMainP L P1)))
theorem mr_algorithm_exists (L : LibOps) (P1 : P1Ops) (hL : LibOK L) (hP1 : P1OK P1) (hPf : PfFacts) :
    ∃ (P : Prog 512) (c Ct k : ℕ) (p : Polynomial ℕ), 1 ≤ c ∧
      ∀ x, graphDomain x → ∀ τ : List Bool, τ.length = p.eval x.length →
        ∃ (s' : St 512) (t : ℕ), Exec x (c * logBudget x.length) P (initSt x τ) s' t ∧
          s'.cat = τ ∧ maximumRankRelation x s'.out ∧ t ≤ Ct * (x.length + 2) ^ k := by
  refine ⟨mraProg L P1, 593, 4000, 4000, (Polynomial.X + 2) ^ 72, by norm_num, ?_⟩
  rintro x ⟨n, G, hx⟩ τ hτ
  rw [poly_eval] at hτ
  set w := 593 * logBudget x.length with hwdef
  have hlenx : x.length = n + 1 + n * n := by rw [hx, graphBits_length]
  have hx2 : x[n]? = some false := by rw [hx]; exact graphBits_get_n G
  have hx1 : ∀ k, k < n → x[k]? = some true := fun k hk => by rw [hx]; exact graphBits_get_lt G k hk
  have hRN0 : (initSt x τ : St NR).reg RN = 0 := by simp [initSt, RN, rg]
  have hX1 : 1 ≤ (x.length + 2) ^ 4000 := Nat.one_le_pow _ _ (by omega)
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · 
    subst hn0
    have hc := cnt_exec (w := w) RN 0 hx1 hx2 (Nat.pos_of_ne_zero (by positivity)) (initSt x τ) rfl hRN0
    refine ⟨_, _, .seq hc (.iteT (by simp [Cond.eval]) (.skip _)), rfl, ?_, by omega⟩
    show maximumRankRelation x []
    refine ⟨0, G, fun _ => 0, hx, ?_, mr_rank_zero G _⟩
    simp [matrixBits, vertexPairs]
  · obtain ⟨hU, hW, hpc⟩ := width_bounds n hn
    simp only [← hlenx] at hU hW hpc
    have hw' : 593 * (Nat.log 2 (x.length + 2) + 1) = w := rfl
    rw [hw', ← hτ] at hW hpc
    rw [← hτ] at hU
    have hb := gBounds_of n τ.length w hn hW hU
    have hA := hb.hA
    have hnB : n < 2 ^ w := hA _ (by have := hb.hV; omega)
    have hc := cnt_exec (w := w) RN n hx1 hx2 hnB (initSt x τ) rfl hRN0
    set sc : St NR := { setReg (initSt x τ) RN n with ih := n + 1 } with hsc
    have hregc : RegOK w sc := by
      intro q
      simp only [hsc, setReg, initSt]
      by_cases h : q = RN
      · subst h; simpa using hnB
      · rw [Function.update_of_ne h]
        split_ifs
        · apply hA
          have : x.length + 2 ≤ τ.length := by
            rw [hτ]; exact Nat.le_self_pow (by norm_num) _
          exact le_trans this (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)))
        · exact Nat.pos_of_ne_zero (by positivity)
    have hhc : HeadsOK x sc :=
      ⟨show n + 1 ≤ x.length + 1 by rw [hlenx]; omega, show (0 : ℕ) ≤ τ.length from Nat.zero_le _⟩
    have hRNc : sc.reg RN = n := by simp [hsc]
    obtain ⟨s1, t1, he1, ⟨hg1, hc1, ho1, hr1, hh1⟩, ht1⟩ := glob_ok L hL hb sc hRNc hregc hhc
    have hc1' : s1.cat = τ := by rw [hc1, hsc]; rfl
    have ho1' : s1.out = [] := by rw [ho1, hsc]; rfl
    have hstd : StdPre x w n s1 := ⟨hn, hlenx, hg1, hr1, hh1, by rw [hc1']; exact hU, by rw [hc1']; exact hW⟩
    obtain ⟨s2, t2, he2, ⟨hc2, hm2⟩, ht2⟩ := mraMain_ok L hL P1 hP1 hPf G hx s1 hstd ho1'
    refine ⟨s2, _, .seq hc (.iteF (by simp [Cond.eval, hsc, hn.ne']) (.seq he1 he2)),
      by rw [hc2, hc1'], hm2, ?_⟩
    rw [hc1'] at ht2
    have hb1 := hpc 1
    have hb3 := hpc 3
    have hb40 := hpc 40
    set Y := (x.length + 2) ^ 80 with hY
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
    have e3 : (x.length + 2) ^ (80 * 3) = Y ^ 3 := by rw [hY, ← pow_mul]
    have e40 : (x.length + 2) ^ (80 * 40) = Y ^ 40 := by rw [hY, ← pow_mul]
    rw [e3] at hb3; rw [e40] at hb40
    have hYY : Y ≤ Y ^ 50 := Nat.le_self_pow (by norm_num) Y
    have hY3 : Y ^ 3 ≤ Y ^ 50 := Nat.pow_le_pow_right hY1 (by norm_num)
    have hY40 : Y ^ 40 ≤ Y ^ 50 := Nat.pow_le_pow_right hY1 (by norm_num)
    have hk : (x.length + 2) ^ 4000 = Y ^ 50 := by rw [hY, ← pow_mul]
    rw [hk]
    have hnx0 : n ≤ x.length := by rw [hlenx]; omega
    have hP0 : gB n < 2 ^ gB n := Nat.lt_two_pow_self
    have hZ1 : n + 1 ≤ 2 ^ gB n + x.length + τ.length + gK n + w + 16 := by omega
    have hZ2 : w + τ.length + 2 ≤ 2 ^ gB n + x.length + τ.length + gK n + w + 16 := by omega
    have hec := mr_ec_le n w τ.length (2 ^ gB n + x.length + τ.length + gK n + w + 16) hZ1 hZ2
    have hpc3 : pc n x.length τ.length w 3 = (2 ^ gB n + x.length + τ.length + gK n + w + 16) ^ 3 := rfl
    rw [← hpc3] at hec
    replace hb1 : 2 ^ gB n + x.length + τ.length + gK n + w + 16 ≤ Y := by
      have := hb1; simp only [pc, pow_one, Nat.mul_one] at this; exact this
    have hlgb : gLg n ≤ gB n := by unfold gB; omega
    have hb2 : gB n < 2 ^ gB n := Nat.lt_two_pow_self
    unfold mraMainCost at ht2
    unfold globCost at ht1
    simp only [preA, List.length_cons, List.length_nil] at ht2
    have hnx : n ≤ x.length := by omega
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem mra_final : InCLP graphDomain maximumRankRelation :=
  sz_main_of_gen graphDomain maximumRankRelation compileCorrect
    (mr_algorithm_exists zfL zfP1 libOK zfP1_ok pfFacts)
end CatalyticMatching.Impl
end


