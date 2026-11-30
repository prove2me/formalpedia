-- Prove2me | Definitions.hex_0c.hex_2a.Def_CS494X_EVa
-- name    : CS494X_EVa
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:49:24.007052+00:00
-- url     : https://prove2.me/theorems/0c2aa032-008b-52e7-a1bf-3552c4500641
-- title:
--   Catalytic sorting machine library, part EVa
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_8c.hex_b1.Def_CS494X_E1
import Mathlib

section
set_option autoImplicit false
namespace CS494S
namespace EV
structure Descs where
  sz : Prog
  nd : Prog
  ed : Prog
  inp : Prog
  out : Prog
def skip : Prog := .op (.copy 111 111)
def seqs : List Prog → Prog
  | [] => skip
  | [p] => p
  | p :: ps => .seq p (seqs ps)
def incs (d : Wd) : ℕ → Prog
  | 0 => skip
  | c + 1 => .seq (incs d c) (.op (.inc d))
def setc (d : Wd) (c : ℕ) : Prog := .seq (.op (.zero d)) (incs d c)
def shrV (d a k : Wd) : Prog := seqs [
  .op (.add 110 20 k), .op (.setDA 110), .op (.loadD 109),
  .op (.setDA 20), .op (.loadD 108),
  .op (.setDA 110), .op (.zero 111), .op (.storeD 111),
  .op (.setDA 20), .op (.storeD a),
  .op (.setDA 110), .op (.loadD 111),
  .op (.storeD 109), .op (.setDA 20), .op (.storeD 108), .op (.copy d 111)]
def shlV (d a k : Wd) : Prog := seqs [
  .op (.add 110 20 k), .op (.setDA 110), .op (.loadD 109),
  .op (.setDA 20), .op (.loadD 108),
  .op (.zero 111), .op (.storeD 111),
  .op (.setDA 110), .op (.storeD a),
  .op (.setDA 20), .op (.loadD 111),
  .op (.setDA 110), .op (.storeD 109), .op (.setDA 20), .op (.storeD 108), .op (.copy d 111)]
def popc (d a : Wd) : Prog := seqs [
  .op (.copy 48 a), .op (.zero 49), setc 50 1, .op (.lt 54 49 64),
  .loop 54 (seqs [
    setc 51 1, shlV 51 51 50, .op (.dec 51),
    .op (.add 52 50 50), .op (.copy 53 49), .op (.inc 53), .op (.lt 55 53 64),
    .loop 55 (seqs [shlV 56 51 52, .op (.bor 51 51 56), .op (.add 52 52 52), .op (.inc 53),
      .op (.lt 55 53 64)]),
    .op (.band 56 48 51), shrV 48 48 50, .op (.band 48 48 51), .op (.add 48 48 56),
    .op (.add 50 50 50), .op (.inc 49), .op (.lt 54 49 64)]),
  .op (.copy d 48)]
def blkAddr (d lw iw : Wd) : Prog := seqs [
  .op (.add 110 20 17), .op (.setDA 110), .op (.loadD 109), .op (.setDA 20), .op (.loadD 108),
  .op (.zero 111), .op (.storeD 111), .op (.setDA 110), .op (.storeD lw), .op (.setDA 20),
  .op (.loadD 111), .op (.setDA 110), .op (.storeD 109), .op (.setDA 20), .op (.storeD 108),
  .op (.add 111 111 iw),
  .op (.add 110 20 66), .op (.setDA 110), .op (.loadD 109), .op (.setDA 20), .op (.loadD 108),
  .op (.zero 110), .op (.storeD 110), .op (.add 110 20 66), .op (.setDA 110), .op (.storeD 111),
  .op (.setDA 20), .op (.loadD 111), .op (.setDA 110), .op (.storeD 109), .op (.setDA 20),
  .op (.storeD 108),
  .op (.add 111 111 67), .op (.copy d 111)]
def outPlaneAddr : Prog := seqs [shlV 98 95 64, .op (.add 98 98 78)]
def hlpPlaneAddr : Prog := seqs [.op (.copy 98 96), .op (.inc 98), shlV 98 98 65,
  .op (.add 98 98 95), shlV 98 98 64, .op (.add 98 98 78)]
def bcast (d b : Wd) : Prog := seqs [.op (.eqz d b), .op (.dec d)]
def maskV (d v : Wd) : Prog := seqs [
  .op (.band 105 v 107), bcast 106 105, .op (.bxor 106 106 68), .op (.bxor 105 90 106),
  .op (.shr 106 v), .op (.band 106 106 107), bcast d 106, .op (.bxor d d 68),
  .op (.bxor d 91 d), .op (.band d d 105)]
def horner (body : Prog) : Prog := seqs [
  .op (.zero 101), .op (.copy 95 19), shlV 98 19 64, .op (.add 98 98 89), .op (.nez 94 95),
  .loop 94 (seqs [.op (.dec 95), .op (.sub 98 98 69), .op (.setDA 98), .op (.loadD 99), body,
    .op (.add 101 101 101), .op (.add 101 101 100), .op (.nez 94 95)]),
  .op (.add 90 90 101)]
def laneBit : Prog := seqs [shrV 100 99 87, .op (.band 100 100 107)]
def itemEdge : Prog :=
  .ite 88
    (.ite 86 (horner (popc 100 99)) (horner laneBit))
    (seqs [.op (.setDA 89), .op (.loadD 99), .op (.add 90 90 99)])
def vecEdge : Prog := seqs [
  .ite 88
    (.ite 86
      (seqs [.op (.setDA 89), .op (.loadD 99), popc 101 99, .op (.add 98 89 69), .op (.setDA 98),
        .op (.loadD 99), popc 102 99, .op (.add 102 102 102), .op (.add 101 101 102),
        .op (.band 102 101 107), bcast 99 102, .op (.shr 102 101), .op (.band 102 102 107),
        bcast 100 102])
      (seqs [.op (.shr 101 86),
        .ite 101
          (seqs [.op (.setDA 89), .op (.loadD 99), laneBit, bcast 101 100,
            .op (.add 98 89 69), .op (.setDA 98), .op (.loadD 99), laneBit, bcast 102 100,
            .op (.copy 99 101), .op (.copy 100 102)])
          (seqs [.op (.setDA 89), .op (.loadD 99), .op (.add 98 89 69), .op (.setDA 98),
            .op (.loadD 100)])]))
    (seqs [.op (.setDA 89), .op (.loadD 101), .op (.band 102 101 107), bcast 99 102,
      .op (.shr 102 101), .op (.band 102 102 107), bcast 100 102]),
  .op (.band 101 90 99), .op (.bxor 90 90 99), .op (.bxor 91 91 100), .op (.bxor 91 91 101)]
def computeIdx (ds : Descs) : Prog := seqs [
  .op (.zero 90), .op (.zero 91), .op (.zero 84), .op (.lt 93 84 80),
  .loop 93 (seqs [.op (.copy 40 70), .op (.copy 41 76), .op (.copy 42 84), ds.ed,
    .op (.copy 85 43), .op (.copy 86 44), .op (.copy 87 45),
    .op (.copy 40 71), .op (.copy 41 85), ds.nd, .op (.copy 88 43), blkAddr 89 71 85,
    .ite 79 vecEdge itemEdge, .op (.inc 84), .op (.lt 93 84 80)]),
  .ite 79
    (seqs [.op (.lt 99 107 81), bcast 100 99, .op (.band 90 90 100),
      .op (.shr 99 81), .op (.shr 99 99), .op (.nez 99 99), bcast 100 99, .op (.band 91 91 100)])
    (.op (.band 90 90 103))]
inductive Kind where
  | I | III | V
  deriving DecidableEq
def itemIV (add : Bool) : Prog := seqs [
  .op (.add 98 90 104), shlV 98 98 64, .op (.add 98 98 20), .op (.add 98 98 69),
  .op (.add 98 98 69), .op (.add 98 98 69), .op (.add 98 98 69),
  .op (.setDA 98), .op (.loadD 99), .op (.add 98 78 69), .op (.setDA 98), .op (.loadD 100),
  .op (.add 99 99 100), .op (.setDA 78), .op (.loadD 100),
  .op (if add then .add 100 100 99 else .sub 100 100 99), .op (.storeD 100)]
def itemIII (pos : Bool) : Prog := seqs [
  .op (.add 98 78 69), .op (.setDA 98), .op (.loadD 99),
  .op (if pos then .add 99 99 83 else .sub 99 99 83), .op (.storeD 99),
  .op (.add 100 90 81), .op (.sub 100 100 82), .op (.band 100 100 103),
  .op (.add 100 100 104), shlV 100 100 64, .op (.add 100 100 20), .op (.add 100 100 69),
  .op (.add 100 100 69), .op (.add 100 100 69), .op (.add 100 100 69), .op (.setDA 100),
  .op (.loadD 99),
  .ite 83 (.op (if pos then .dec 99 else .inc 99)) (.op (if pos then .inc 99 else .dec 99)),
  .op (.storeD 99)]
def incPlanes (pos : Bool) (addr : Prog) : Prog := seqs [
  .op (.zero 95), .op (.lt 93 95 19),
  .loop 93 (seqs [addr, .op (.setDA 98), .op (.loadD 100),
    (if pos then .op (.band 101 100 97) else seqs [.op (.bxor 101 100 68), .op (.band 101 101 97)]),
    .op (.bxor 100 100 97), .op (.copy 97 101), .op (.storeD 100),
    .op (.inc 95), .op (.lt 93 95 19)])]
def vecIV (add : Bool) : Prog := seqs [
  .op (.zero 95), (if add then .op (.zero 97) else .op (.copy 97 68)), .op (.lt 93 95 19),
  .loop 93 (seqs [
    .op (.zero 102), .op (.zero 96), .op (.lt 94 96 81),
    .loop 94 (seqs [maskV 99 96, hlpPlaneAddr, .op (.setDA 98), .op (.loadD 100),
      .op (.band 100 100 99), .op (.bor 102 102 100), .op (.inc 96), .op (.lt 94 96 81)]),
    (if add then skip else .op (.bxor 102 102 68)),
    outPlaneAddr, .op (.setDA 98), .op (.loadD 100),
    .op (.bxor 101 100 102), .op (.band 104 100 102), .op (.bxor 100 101 97),
    .op (.band 101 101 97), .op (.bor 97 104 101), .op (.storeD 100),
    .op (.inc 95), .op (.lt 93 95 19)])]
def vecIII (pos : Bool) : Prog := seqs [
  .op (.zero 96), .op (.lt 94 96 81),
  .loop 94 (seqs [.op (.add 104 96 82), .op (.band 104 104 103), maskV 99 104,
    .ite 83 (.op (.bxor 99 99 68)) skip, .op (.copy 97 99),
    incPlanes pos hlpPlaneAddr, .op (.inc 96), .op (.lt 94 96 81)])]
def action (k : Kind) (pos : Bool) : Prog :=
  match k with
  | .I => .ite 79 (vecIV (!pos)) (itemIV (!pos))
  | .V => .ite 79 (vecIV pos) (itemIV pos)
  | .III => .ite 79 (vecIII pos) (itemIII pos)
def processNode (ds : Descs) (k : Kind) (pos : Bool) : Prog := seqs [
  .op (.copy 40 70), .op (.copy 41 76), ds.nd,
  .op (.copy 79 43), .op (.copy 80 44), .op (.copy 81 45), .op (.copy 82 46), .op (.copy 83 47),
  .op (.copy 104 48), .op (.copy 103 81), .op (.dec 103),
  computeIdx ds, blkAddr 78 70 76, action k pos]
def stepProg (ds : Descs) (k : Kind) (pos : Bool) : Prog := seqs [
  .op (.copy 40 70), ds.sz, .op (.copy 77 43), .op (.zero 76), .op (.lt 92 76 77),
  .loop 92 (seqs [processNode ds k pos, .op (.inc 76), .op (.lt 92 76 77)])]
def inNode (ds : Descs) (pos : Bool) : Prog := seqs [
  .op (.zero 40), .op (.copy 41 76), ds.nd, .op (.copy 79 43), ds.inp, .op (.copy 99 43),
  blkAddr 78 40 76,
  .ite 79 (seqs [.op (.copy 97 99), incPlanes pos outPlaneAddr])
    (seqs [.op (.setDA 78), .op (.loadD 100),
      .op (if pos then .add 100 100 99 else .sub 100 100 99), .op (.storeD 100)])]
def stepInProg (ds : Descs) (pos : Bool) : Prog := seqs [
  .op (.zero 40), ds.sz, .op (.copy 77 43), .op (.zero 76), .op (.lt 92 76 77),
  .loop 92 (seqs [inNode ds pos, .op (.inc 76), .op (.lt 92 76 77)])]
def frameC (bwd : Bool) (ph : ℕ) : ℕ := (if bwd then 4 else 0) + ph
def callChild (ds : Descs) (cb : Bool) : Prog :=
  seqs [.op (.eqz 75 71),
    .ite 75 (stepInProg ds (!cb))
      (seqs [.op (.push (frameC cb 0)), .op (.copy 70 71), .op (.inc 72)])]
def phase0 (ds : Descs) (bwd : Bool) : Prog :=
  seqs [stepProg ds (if bwd then .V else .I) (!bwd), .op (.push (frameC bwd 1)),
    callChild ds false]
def phase1 (ds : Descs) (bwd : Bool) : Prog :=
  seqs [stepProg ds .III (!bwd), .op (.push (frameC bwd 2)), callChild ds true]
def phase2 (ds : Descs) (bwd : Bool) : Prog :=
  seqs [stepProg ds (if bwd then .I else .V) (!bwd), .op (.inc 70), .op (.dec 72)]
def dispatch (ds : Descs) (bwd : Bool) : Prog :=
  seqs [.op (.copy 75 74), .ite 75 (phase1 ds bwd)
    (seqs [.op (.shr 75 75), .ite 75 (phase2 ds bwd) (phase0 ds bwd)])]
def loopBody (ds : Descs) : Prog :=
  seqs [.op (.pop 74), .op (.copy 71 70), .op (.dec 71),
    .op (.copy 75 74), .op (.shr 75 75), .op (.shr 75 75),
    .ite 75 (dispatch ds true) (dispatch ds false), .op (.nez 75 72)]
def runA (ds : Descs) (bwd : Bool) : Prog :=
  seqs [.op (.eqz 75 73),
    .ite 75 (stepInProg ds (!bwd))
      (seqs [.op (.copy 70 73), .op (.push (frameC bwd 0)), setc 72 1, .op (.nez 75 72),
        .loop 75 (loopBody ds)])]
def evSetup : Prog := seqs [
  .op (.zero 68), .op (.dec 68), setc 107 1,
  .op (.zero 64), setc 69 1, shrV 99 68 69, .op (.nez 92 99),
  .loop 92 (seqs [.op (.add 69 69 69), .op (.inc 64), shrV 99 68 69, .op (.nez 92 99)]),
  .op (.zero 65), setc 99 1, .op (.lt 92 99 19),
  .loop 92 (seqs [.op (.add 99 99 99), .op (.inc 65), .op (.lt 92 99 19)]),
  .op (.add 66 65 64), .op (.inc 66), .op (.inc 66), .op (.inc 66),
  shlV 67 18 64, .op (.add 67 67 69), .op (.add 67 67 69), .op (.add 67 67 69),
  .op (.add 67 67 69), .op (.add 67 67 20)]
def outPass (ds : Descs) : Prog := seqs [
  .op (.copy 40 16), ds.sz, .op (.copy 77 43), .op (.zero 76), .op (.lt 92 76 77),
  .loop 92 (seqs [.op (.copy 41 76), ds.out,
    .op (.copy 99 43), .op (.copy 100 44), .op (.copy 101 45), .op (.copy 102 46),
    .ite 99 (seqs [blkAddr 78 16 76, .op (.setDA 78), .op (.loadD 104), shrV 104 104 101,
        .op (.sub 105 102 101), setc 106 1, shlV 106 106 105, .op (.dec 106),
        .op (.band 104 104 106), .op (.setDA 100), .op (.loadD 105), .op (.bxor 105 105 104),
        .op (.storeD 105)]) skip,
    .op (.inc 76), .op (.lt 92 76 77)])]
def mainProg (ds : Descs) : Prog :=
  seqs [evSetup, outPass ds, .op (.copy 73 16), runA ds false, outPass ds, runA ds true]
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.EVA
open CS494S CS494S.EV
variable {x : List Bool} {W S : ℕ}
@[simp] theorem set_w (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
def isStk : Op → Bool
  | .push _ => true
  | .pop _ => true
  | _ => false
theorem valid_of {o : Op} (h : isStk o = false) (st : St) : o.Valid S st := by
  cases o <;> simp_all [isStk, Op.Valid]
def applyAll (x : List Bool) (W : ℕ) : List Op → St → St
  | [], st => st
  | o :: os, st => applyAll x W os (o.apply x W st)
@[simp] theorem applyAll_nil (st : St) : applyAll x W [] st = st := rfl
@[simp] theorem applyAll_cons (o : Op) (os : List Op) (st : St) :
    applyAll x W (o :: os) st = applyAll x W os (o.apply x W st) := rfl
theorem run_seqs (os : List Op) (h : os.all (fun o => !isStk o) = true) (hne : os ≠ [])
    (st : St) :
    Run x W S (seqs (os.map Prog.op)) st (applyAll x W os st) (os.length * opCost W S) := by
  induction os generalizing st with
  | nil => exact absurd rfl hne
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases os with
    | nil =>
      simpa [seqs] using Run.op (x := x) (W := W) (S := S) (st := st) (valid_of h.1 st)
    | cons o' os' =>
      have h1 := Run.op (x := x) (W := W) (S := S) (st := st) (valid_of h.1 st)
      have h2 := ih h.2 (by simp) (o.apply x W st)
      have e : (o :: o' :: os').length * opCost W S =
          opCost W S + (o' :: os').length * opCost W S := by
        simp only [List.length_cons]; ring
      rw [e]
      exact Run.seq h1 h2
theorem rdBits_succ (l : List Bool) (a K : ℕ) :
    rdBits l a (K + 1) = rdBits l a K + (l.getD (a + K) false).toNat * 2 ^ K := by
  simp [rdBits, Finset.sum_range_succ]
theorem rdBits_lt (l : List Bool) (a K : ℕ) : rdBits l a K < 2 ^ K := by
  induction K with
  | zero => simp [rdBits]
  | succ K ih =>
    rw [rdBits_succ, pow_succ]
    have : (l.getD (a + K) false).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem rdBits_testBit (l : List Bool) (a K t : ℕ) :
    (rdBits l a K).testBit t = (decide (t < K) && l.getD (a + t) false) := by
  induction K with
  | zero => simp [rdBits]
  | succ K ih =>
    rw [rdBits_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (rdBits_lt l a K)]
    split_ifs with h
    · rw [ih]; simp [h, show t < K + 1 by omega]
    · rcases Nat.lt_or_ge t (K + 1) with h2 | h2
      · have : t = K := by omega
        subst this
        cases l.getD (a + t) false <;> simp
      · have h3 : t - K ≠ 0 := by omega
        cases hb : l.getD (a + K) false <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem wrBits_length (l : List Bool) (a K v : ℕ) : (wrBits l a K v).length = l.length := by
  simp [wrBits]
theorem wrBits_getD (l : List Bool) (a K v p : ℕ) :
    (wrBits l a K v).getD p false =
      if p < l.length ∧ a ≤ p ∧ p < a + K then v.testBit (p - a) else l.getD p false := by
  simp only [wrBits, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases h1 : p < l.length
  · rw [List.getElem?_eq_getElem h1]
    by_cases h2 : a ≤ p ∧ p < a + K <;> simp [h1, h2]
  · rw [List.getElem?_eq_none (by omega)]
    simp [h1]
theorem list_ext_getD {l l' : List Bool} (hl : l.length = l'.length)
    (h : ∀ p, p < l.length → l.getD p false = l'.getD p false) : l = l' := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := h n h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this
theorem rdBits_wrBits_same (l : List Bool) (a K v : ℕ) (h : a + K ≤ l.length) :
    rdBits (wrBits l a K v) a K = v % 2 ^ K := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rdBits_testBit, Nat.testBit_mod_two_pow, wrBits_getD]
  by_cases ht : t < K
  · simp [ht, show a + t < l.length by omega]
  · simp [ht]
theorem wrBits_rdBits (l : List Bool) (a K : ℕ) : wrBits l a K (rdBits l a K) = l := by
  apply list_ext_getD (wrBits_length _ _ _ _)
  intro p hp
  rw [wrBits_getD]
  split_ifs with h
  · rw [rdBits_testBit]; simp [show p - a < K by omega, show a + (p - a) = p by omega]
  · rfl
theorem testBit_lt_pow {v W t : ℕ} (hv : v < 2 ^ W) (ht : W ≤ t) : v.testBit t = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) ht))
theorem sub_mod_eq {a b W : ℕ} (hab : b ≤ a) (ha : a < 2 ^ W) :
    (a + (2 ^ W - b)) % 2 ^ W = a - b := by
  have : a + (2 ^ W - b) = (a - b) + 2 ^ W := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem dec_mod {v W : ℕ} (h1 : 1 ≤ v) (h2 : v < 2 ^ W) : (v + (2 ^ W - 1)) % 2 ^ W = v - 1 :=
  sub_mod_eq h1 h2
end CS494S.EVA
namespace CS494S.EVA
open CS494S CS494S.EV
variable {x : List Bool} {W S : ℕ}
def Fw (x : List Bool) (W S : ℕ) (p : Prog) (st : St) (Q : St → Prop) (c : ℕ) : Prop :=
  ∃ st' c', Run x W S p st st' c' ∧ Q st' ∧ c' ≤ c
theorem fw_op (o : Op) {st : St} {Q : St → Prop} (hv : isStk o = false)
    (hQ : Q (o.apply x W st)) : Fw x W S (.op o) st Q (opCost W S) :=
  ⟨_, _, Run.op (valid_of hv st), hQ, le_rfl⟩
theorem fw_seq {p q : Prog} {st : St} {Q1 Q2 : St → Prop} {c1 c2 : ℕ}
    (h1 : Fw x W S p st Q1 c1) (h2 : ∀ s, Q1 s → Fw x W S q s Q2 c2) :
    Fw x W S (.seq p q) st Q2 (c1 + c2) := by
  obtain ⟨s1, a1, r1, q1, l1⟩ := h1
  obtain ⟨s2, a2, r2, q2, l2⟩ := h2 s1 q1
  exact ⟨s2, a1 + a2, Run.seq r1 r2, q2, by omega⟩
theorem fw_mono {p : Prog} {st : St} {Q Q' : St → Prop} {c c' : ℕ} (h : Fw x W S p st Q c)
    (hQ : ∀ s, Q s → Q' s) (hc : c ≤ c') : Fw x W S p st Q' c' := by
  obtain ⟨s1, a1, r1, q1, l1⟩ := h
  exact ⟨s1, a1, r1, hQ _ q1, by omega⟩
theorem fw_spec {p : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (h : Spec x W S p pre post cost) {st : St} (hp : pre st) :
    Fw x W S p st (post st) (cost st) := h st hp
theorem fw_loop {k : Wd} {p : Prog} {st : St} (Inv : St → Prop) (μ : St → ℕ) (cb : ℕ)
    (hI : Inv st)
    (body : ∀ s, Inv s → s.w k % 2 = 1 → Fw x W S p s (fun s' => Inv s' ∧ μ s' < μ s) cb) :
    Fw x W S (.loop k p) st (fun s' => Inv s' ∧ s'.w k % 2 = 0) ((μ st + 1) * (cb + ctlCost)) := by
  have H : ∀ n s, Inv s → μ s ≤ n → Fw x W S (.loop k p) s
      (fun s' => Inv s' ∧ s'.w k % 2 = 0) ((μ s + 1) * (cb + ctlCost)) := by
    intro n
    induction n with
    | zero =>
      intro s hi hμ
      rcases Nat.mod_two_eq_zero_or_one (s.w k) with hb | hb
      · exact ⟨s, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
      · obtain ⟨_, _, _, ⟨_, hlt⟩, _⟩ := body s hi hb
        omega
    | succ n ih =>
      intro s hi hμ
      rcases Nat.mod_two_eq_zero_or_one (s.w k) with hb | hb
      · exact ⟨s, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
      · obtain ⟨s1, c1, hr, ⟨hi1, hlt⟩, hc1⟩ := body s hi hb
        obtain ⟨s2, c2, hr2, hp2, hc2⟩ := ih s1 hi1 (by omega)
        refine ⟨s2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hp2, ?_⟩
        have : (μ s1 + 1) * (cb + ctlCost) ≤ μ s * (cb + ctlCost) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
  exact H _ st hI le_rfl
theorem fw_ite {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c : ℕ}
    (hp : st.w k % 2 = 1 → Fw x W S p st Q c) (hq : st.w k % 2 = 0 → Fw x W S q st Q c) :
    Fw x W S (.ite k p q) st Q (c + ctlCost) := by
  rcases Nat.mod_two_eq_zero_or_one (st.w k) with h0 | h1
  · obtain ⟨s, a, r, hQ, hc⟩ := hq h0
    exact ⟨s, a + ctlCost, Run.iteF h0 r, hQ, by omega⟩
  · obtain ⟨s, a, r, hQ, hc⟩ := hp h1
    exact ⟨s, a + ctlCost, Run.iteT h1 r, hQ, by omega⟩
theorem fw_to_spec {p : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    (h : ∀ st, pre st → Fw x W S p st (post st) (cost st)) : Spec x W S p pre post cost := h
theorem fw_setc1 (d : Wd) (hd : d ≠ 111) {st : St} (hW : 1 ≤ W) :
    Fw x W S (setc d 1) st (fun s => s = st.set d 1) (3 * opCost W S) := by
  have h1 : (1 : ℕ) % 2 ^ W = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have e : 3 * opCost W S = opCost W S + (opCost W S + opCost W S) := by ring
  rw [e]
  refine fw_seq (Q1 := fun s => s = st.set d 0) (fw_op (.zero d) rfl rfl) ?_
  rintro _ rfl
  refine fw_seq (Q1 := fun s => s = st.set d 0) (fw_op (.copy 111 111) rfl ?_) ?_
  · cases st; simp [Op.apply, St.set]
  · rintro _ rfl
    refine fw_op (.inc d) rfl ?_
    cases st; simp [Op.apply, St.set, h1]
end CS494S.EVA
namespace CS494S.EVA
open CS494S CS494S.EV
def okBnd : Op → Bool
  | .getIA _ => false
  | .getDA _ => false
  | .pop _ => false
  | _ => true
theorem bnd_apply {x : List Bool} {W : ℕ} (hW : 1 ≤ W) (o : Op) (ho : okBnd o = true) (st : St)
    (hb : ∀ i, st.w i < 2 ^ W) : ∀ i, (o.apply x W st).w i < 2 ^ W := by
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hp : 0 < 2 ^ W := by positivity
  intro i
  cases o <;> simp only [okBnd] at ho <;> simp only [Op.apply, set_w] <;>
    (try split_ifs) <;> (try exact hb i) <;> (try exact Nat.mod_lt _ hp) <;> (try omega)
  all_goals first
    | exact rdBits_lt _ _ _
    | exact lt_of_le_of_lt (Nat.div_le_self _ _) (hb _)
    | exact Nat.and_lt_two_pow _ (hb _)
    | exact Nat.or_lt_two_pow (hb _) (hb _)
    | exact Nat.xor_lt_two_pow (hb _) (hb _)
    | exact hb _
    | exact absurd ho (by simp)
    | skip
end CS494S.EVA
namespace CS494S.EVA
open CS494S CS494S.EV
theorem fw_ops {x : List Bool} {W S : ℕ} (os : List Op) (h : os.all (fun o => !isStk o) = true)
    (hne : os ≠ []) (st : St) :
    Fw x W S (seqs (os.map Prog.op)) st (fun s => s = applyAll x W os st)
      (os.length * opCost W S) :=
  ⟨_, _, run_seqs os h hne st, rfl, le_rfl⟩
theorem fw_op' {x : List Bool} {W S : ℕ} (o : Op) (hv : isStk o = false) (st : St) :
    Fw x W S (.op o) st (fun s => s = o.apply x W st) (opCost W S) :=
  fw_op o hv rfl
end CS494S.EVA
end

section
set_option autoImplicit false
namespace CS494S.EVA
open CS494S CS494S.EV
variable {x : List Bool} {W S : ℕ}
theorem shr_tape (D : List Bool) (b k A : ℕ) (hA : A < 2 ^ W) (hl : b + k + W ≤ D.length) :
    rdBits (wrBits (wrBits D (b + k) W 0) b W A) (b + k) W = A >>> k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rdBits_testBit, Nat.testBit_shiftRight, wrBits_getD, wrBits_length, wrBits_getD]
  by_cases ht : t < W
  · by_cases h2 : k + t < W
    · simp [ht, show b + k + t < D.length by omega, show b ≤ b + k + t by omega,
        show b + k + t < b + W by omega, show b + k + t - b = k + t by omega]
    · simp [ht, show b + k + t < D.length by omega, show ¬ (b + k + t < b + W) by omega,
        show b + k + t - (b + k) = t by omega]
      rw [testBit_lt_pow hA (by omega)]
  · simp [ht]
    rw [testBit_lt_pow hA (by omega)]
theorem shl_tape (D : List Bool) (b k A : ℕ) (hl : b + k + W ≤ D.length) :
    rdBits (wrBits (wrBits D b W 0) (b + k) W A) b W = (A <<< k) % 2 ^ W := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rdBits_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, wrBits_getD,
    wrBits_length, wrBits_getD]
  by_cases ht : t < W
  · by_cases h2 : k ≤ t
    · simp [ht, h2, show b + t < D.length by omega, show b + k ≤ b + t by omega,
        show b + t < b + k + W by omega, show b + t - (b + k) = t - k by omega]
    · simp [ht, h2, show b + t < D.length by omega, show ¬ (b + k ≤ b + t) by omega]
  · simp [ht]
theorem restore_tape (D D2 : List Bool) (b k : ℕ) (hl : D2.length = D.length)
    (h : ∀ p, ¬ (b ≤ p ∧ p < b + W) → ¬ (b + k ≤ p ∧ p < b + k + W) →
      D2.getD p false = D.getD p false) :
    wrBits (wrBits D2 (b + k) W (rdBits D (b + k) W)) b W (rdBits D b W) = D := by
  apply list_ext_getD (by rw [wrBits_length, wrBits_length, hl])
  intro p hp
  rw [wrBits_length, wrBits_length] at hp
  rw [wrBits_getD, wrBits_length, wrBits_getD]
  by_cases h1 : b ≤ p ∧ p < b + W
  · simp only [hp, h1, and_self, if_true, rdBits_testBit]
    simp [show p - b < W by omega, show b + (p - b) = p by omega]
  · simp only [hp, h1, and_false, if_false, true_and]
    by_cases h2 : b + k ≤ p ∧ p < b + k + W
    · simp only [h2, and_self, if_true, rdBits_testBit]
      simp [show p - (b + k) < W by omega, show b + k + (p - (b + k)) = p by omega]
    · simp only [h2, if_false]
      exact h p h1 h2
theorem agree_two (D : List Bool) (b k u v : ℕ) (p : ℕ) (h1 : ¬ (b ≤ p ∧ p < b + W))
    (h2 : ¬ (b + k ≤ p ∧ p < b + k + W)) :
    (wrBits (wrBits D (b + k) W u) b W v).getD p false = D.getD p false ∧
    (wrBits (wrBits D b W u) (b + k) W v).getD p false = D.getD p false := by
  constructor
  · rw [wrBits_getD, wrBits_getD]; simp [h1, h2]
  · rw [wrBits_getD, wrBits_getD]; simp [h1, h2]
end CS494S.EVA
namespace CS494S.EVA
open CS494S CS494S.EV
theorem shr_restore (W : ℕ) (D : List Bool) (b k u v : ℕ) :
    wrBits (wrBits (wrBits (wrBits D (b + k) W u) b W v) (b + k) W (rdBits D (b + k) W)) b W
      (rdBits D b W) = D :=
  restore_tape (W := W) _ _ _ _ (by rw [wrBits_length, wrBits_length])
    (fun p h1 h2 => (agree_two _ _ _ _ _ p h1 h2).1)
theorem shl_restore (W : ℕ) (D : List Bool) (b k u v : ℕ) :
    wrBits (wrBits (wrBits (wrBits D b W u) (b + k) W v) (b + k) W (rdBits D (b + k) W)) b W
      (rdBits D b W) = D :=
  restore_tape (W := W) _ _ _ _ (by rw [wrBits_length, wrBits_length])
    (fun p h1 h2 => (agree_two _ _ _ _ _ p h1 h2).2)
theorem ne_of_val {i j : Wd} (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Fin.val e)
end CS494S.EVA
namespace CS494S.EV
open CS494S.EVA
section
variable (x : List Bool) (W S : ℕ)
theorem shrV_ok (d a k : Wd) (hd : d.val < 108) (ha : a.val < 108) (hk : k.val < 108) :
    Spec x W S (shrV d a k)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w k + W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = st.w a >>> st.w k ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 16 * opCost W S) := by
  intro st ⟨hb, hlen, hlt⟩
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (os := [.add 110 20 k, .setDA 110,
      .loadD 109, .setDA 20, .loadD 108, .setDA 110, .zero 111, .storeD 111, .setDA 20,
      .storeD a, .setDA 110, .loadD 111, .storeD 109, .setDA 20, .storeD 108, .copy d 111])
      rfl (by simp) st, ?_, le_rfl⟩
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  have ha1 : a ≠ 108 := ne_of_val (by omega)
  have ha2 : a ≠ 109 := ne_of_val (by omega)
  have ha3 : a ≠ 110 := ne_of_val (by omega)
  have ha4 : a ≠ 111 := ne_of_val (by omega)
  simp [applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shr_restore]
  refine ⟨shr_tape _ _ _ _ (hb a) (by omega), ?_, ?_⟩
  · intro i hi hi'
    have e1 : i ≠ 108 := ne_of_val (by omega)
    have e2 : i ≠ 109 := ne_of_val (by omega)
    have e3 : i ≠ 110 := ne_of_val (by omega)
    have e4 : i ≠ 111 := ne_of_val (by omega)
    simp [hi, e1, e2, e3, e4]
  · intro i
    split_ifs <;> first | exact rdBits_lt _ _ _ | exact hb _ | omega
theorem shlV_ok (d a k : Wd) (hd : d.val < 108) (ha : a.val < 108) (hk : k.val < 108) :
    Spec x W S (shlV d a k)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w k + W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = (st.w a <<< st.w k) % 2 ^ W ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 16 * opCost W S) := by
  intro st ⟨hb, hlen, hlt⟩
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (os := [.add 110 20 k, .setDA 110,
      .loadD 109, .setDA 20, .loadD 108, .zero 111, .storeD 111, .setDA 110, .storeD a,
      .setDA 20, .loadD 111, .setDA 110, .storeD 109, .setDA 20, .storeD 108, .copy d 111])
      rfl (by simp) st, ?_, le_rfl⟩
  have hm : (st.w 20 + st.w k) % 2 ^ W = st.w 20 + st.w k := Nat.mod_eq_of_lt (by omega)
  have ha1 : a ≠ 108 := ne_of_val (by omega)
  have ha2 : a ≠ 109 := ne_of_val (by omega)
  have ha3 : a ≠ 110 := ne_of_val (by omega)
  have ha4 : a ≠ 111 := ne_of_val (by omega)
  simp [applyAll_cons, applyAll_nil, Op.apply, hm, ha1, ha2, ha3, ha4, shl_restore]
  refine ⟨shl_tape _ _ _ _ (by omega), ?_, ?_⟩
  · intro i hi hi'
    have e1 : i ≠ 108 := ne_of_val (by omega)
    have e2 : i ≠ 109 := ne_of_val (by omega)
    have e3 : i ≠ 110 := ne_of_val (by omega)
    have e4 : i ≠ 111 := ne_of_val (by omega)
    simp [hi, e1, e2, e3, e4]
  · intro i
    split_ifs <;> first | exact rdBits_lt _ _ _ | exact hb _ | omega
def blkOps (d lw iw : Wd) : List Op := [
    .add 110 20 17, .setDA 110, .loadD 109, .setDA 20, .loadD 108,
    .zero 111, .storeD 111, .setDA 110, .storeD lw, .setDA 20,
    .loadD 111, .setDA 110, .storeD 109, .setDA 20, .storeD 108,
    .add 111 111 iw,
    .add 110 20 66, .setDA 110, .loadD 109, .setDA 20, .loadD 108,
    .zero 110, .storeD 110, .add 110 20 66, .setDA 110, .storeD 111,
    .setDA 20, .loadD 111, .setDA 110, .storeD 109, .setDA 20,
    .storeD 108,
    .add 111 111 67, .copy d 111]
theorem blkAddr_eq (d lw iw : Wd) : blkAddr d lw iw = seqs ((blkOps d lw iw).map Prog.op) := rfl
theorem blkAddr_ok (d lw iw : Wd) (hd : d.val < 108) (hlw : lw.val < 108)
    (hiw : iw.val < 108) :
    Spec x W S (blkAddr d lw iw)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w 17 + W ≤ st.dirty.length ∧
        st.w 20 + st.w 66 + W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ W ∧
        st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 < 2 ^ W)
      (fun st st' => st'.w d = st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 40 * opCost W S) := by
  intro st ⟨hb, hl1, hl2, hlt, hv⟩
  rw [blkAddr_eq]
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (blkOps d lw iw) rfl (by simp [blkOps]) st,
    ?_, Nat.mul_le_mul_right _ (by simp [blkOps])⟩
  have hm1 : (st.w 20 + st.w 17) % 2 ^ W = st.w 20 + st.w 17 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (st.w 20 + st.w 66) % 2 ^ W = st.w 20 + st.w 66 := Nat.mod_eq_of_lt (by omega)
  have T1 : ∀ A, rdBits (wrBits (wrBits st.dirty (st.w 20) W 0) (st.w 20 + st.w 17) W A)
      (st.w 20) W = (A <<< st.w 17) % 2 ^ W := fun A => shl_tape _ _ _ _ (by omega)
  have T2 : ∀ A, rdBits (wrBits (wrBits st.dirty (st.w 20) W 0) (st.w 20 + st.w 66) W A)
      (st.w 20) W = (A <<< st.w 66) % 2 ^ W := fun A => shl_tape _ _ _ _ (by omega)
  have p1 : 1 ≤ 2 ^ st.w 66 := Nat.one_le_two_pow
  have e1 : (st.w lw <<< st.w 17) % 2 ^ W = st.w lw * 2 ^ st.w 17 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; nlinarith
  have e2 : (st.w lw * 2 ^ st.w 17 + st.w iw) % 2 ^ W = st.w lw * 2 ^ st.w 17 + st.w iw := by
    rw [Nat.mod_eq_of_lt]; nlinarith
  have e3 : ((st.w lw * 2 ^ st.w 17 + st.w iw) <<< st.w 66) % 2 ^ W =
      (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; omega
  have hl1 : lw ≠ 108 := ne_of_val (by omega)
  have hl2 : lw ≠ 109 := ne_of_val (by omega)
  have hl3 : lw ≠ 110 := ne_of_val (by omega)
  have hl4 : lw ≠ 111 := ne_of_val (by omega)
  have hi1 : iw ≠ 108 := ne_of_val (by omega)
  have hi2 : iw ≠ 109 := ne_of_val (by omega)
  have hi3 : iw ≠ 110 := ne_of_val (by omega)
  have hi4 : iw ≠ 111 := ne_of_val (by omega)
  simp [blkOps, applyAll_cons, applyAll_nil, Op.apply, hm1, hm2, hl1, hl2, hl3, hl4, hi1, hi2, hi3, hi4,
    shl_restore, T1, T2, e1, e2, e3]
  refine ⟨by rw [Nat.mod_eq_of_lt (by omega)]; ring, ?_, ?_⟩
  · intro i hi hi'
    have f1 : i ≠ 108 := ne_of_val (by omega)
    have f2 : i ≠ 109 := ne_of_val (by omega)
    have f3 : i ≠ 110 := ne_of_val (by omega)
    have f4 : i ≠ 111 := ne_of_val (by omega)
    simp [hi, f1, f2, f3, f4]
  · intro i
    split_ifs <;> first | exact rdBits_lt _ _ _ | exact hb _ | omega
end
end CS494S.EV
end

section
set_option autoImplicit false
namespace CS494S.EVA
def pcnt (W n : ℕ) : ℕ := ∑ s ∈ Finset.range W, (n.testBit s).toNat
def dmap (B : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℕ :=
  if h : y = 0 ∨ B = 0 then 0 else g (y % 2 ^ B) + 2 ^ B * dmap B g (y / 2 ^ B)
termination_by y
decreasing_by
  have : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  exact Nat.div_lt_self (by omega) this
theorem dmap_eq {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg : g 0 = 0) (y : ℕ) :
    dmap B g y = g (y % 2 ^ B) + 2 ^ B * dmap B g (y / 2 ^ B) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [dmap]; simp [hg, dmap]
  · rw [dmap, dif_neg (by omega)]
theorem dmap_zero (B : ℕ) (g : ℕ → ℕ) : dmap B g 0 = 0 := by rw [dmap]; simp
theorem dmap_of_lt {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg : g 0 = 0) {y : ℕ} (hy : y < 2 ^ B) :
    dmap B g y = g y := by
  rw [dmap_eq hB g hg, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hy, dmap_zero]; ring
theorem dmap_congr {B : ℕ} (hB : 0 < B) (g g' : ℕ → ℕ) (hg : g 0 = 0) (hg' : g' 0 = 0)
    (h : ∀ d, d < 2 ^ B → g d = g' d) (y : ℕ) : dmap B g y = dmap B g' y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · rw [dmap_eq hB g hg, dmap_eq hB g' hg', h _ (Nat.mod_lt _ (by positivity)),
        ih _ (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))]
theorem dmap_add {B : ℕ} (hB : 0 < B) (g1 g2 : ℕ → ℕ) (h1 : g1 0 = 0) (h2 : g2 0 = 0) (y : ℕ) :
    dmap B (fun d => g1 d + g2 d) y = dmap B g1 y + dmap B g2 y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · rw [dmap_eq hB _ (by simp [h1, h2]), dmap_eq hB g1 h1, dmap_eq hB g2 h2,
        ih _ (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))]
      ring
theorem dmap_comp {B : ℕ} (hB : 0 < B) (g h : ℕ → ℕ) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg : ∀ d, d < 2 ^ B → g d < 2 ^ B) (y : ℕ) :
    dmap B h (dmap B g y) = dmap B (fun d => h (g d)) y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · have hp : 0 < 2 ^ B := by positivity
      have hr := hg _ (Nat.mod_lt y hp)
      rw [dmap_eq hB g hg0 y, dmap_eq hB (fun d => h (g d)) (by simp [hg0, hh0]) y,
        dmap_eq hB h hh0 (g (y % 2 ^ B) + 2 ^ B * dmap B g (y / 2 ^ B))]
      have e1 : (g (y % 2 ^ B) + 2 ^ B * dmap B g (y / 2 ^ B)) % 2 ^ B = g (y % 2 ^ B) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have e2 : (g (y % 2 ^ B) + 2 ^ B * dmap B g (y / 2 ^ B)) / 2 ^ B =
          dmap B g (y / 2 ^ B) := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
      rw [e1, e2, ih _ (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))]
theorem dmap_regroup {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg0 : g 0 = 0) (y : ℕ) :
    dmap B g y = dmap (2 * B) (fun d => g (d % 2 ^ B) + 2 ^ B * g (d / 2 ^ B)) y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · have hp : 0 < 2 ^ B := by positivity
      have e2 : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [two_mul, pow_add]
      rw [dmap_eq (B := 2 * B) (by omega) _ (by simp [hg0]) y, dmap_eq hB g hg0 y,
        dmap_eq hB g hg0 (y / 2 ^ B),
        ← ih (y / 2 ^ (2 * B)) (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))]
      rw [e2, Nat.div_div_eq_div_mul, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
      ring
theorem dmap_le {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hg : ∀ d, d < 2 ^ B → g d ≤ d) (y : ℕ) : dmap B g y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · have hp : 0 < 2 ^ B := by positivity
      rw [dmap_eq hB g hg0]
      have h1 := hg _ (Nat.mod_lt y hp)
      have h2 := ih (y / 2 ^ B) (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))
      have := Nat.mod_add_div y (2 ^ B)
      nlinarith
theorem dmap_testBit {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hg : ∀ d, d < 2 ^ B → g d < 2 ^ B) (y p : ℕ) :
    (dmap B g y).testBit p = (g (y / 2 ^ (B * (p / B)) % 2 ^ B)).testBit (p % B) := by
  induction y using Nat.strong_induction_on generalizing p with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero, hg0]
    · have hp : 0 < 2 ^ B := by positivity
      rw [dmap_eq hB g hg0, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hg _ (Nat.mod_lt y hp))]
      by_cases hpB : p < B
      · rw [if_pos hpB, Nat.div_eq_of_lt hpB, Nat.mod_eq_of_lt hpB]; simp
      · rw [if_neg hpB, ih (y / 2 ^ B) (Nat.div_lt_self hy (Nat.one_lt_two_pow (by omega)))]
        obtain ⟨q, rfl⟩ : ∃ q, p = q + B := ⟨p - B, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_div_right q hB, Nat.add_mod_right,
          Nat.div_div_eq_div_mul, ← pow_add]
        congr 4
        ring
theorem pcnt_zero (B : ℕ) : pcnt B 0 = 0 := by simp [pcnt]
theorem pcnt_le_self (B d : ℕ) : pcnt B d ≤ B := by
  unfold pcnt
  calc ∑ s ∈ Finset.range B, (d.testBit s).toNat ≤ ∑ s ∈ Finset.range B, 1 :=
        Finset.sum_le_sum (fun s _ => Bool.toNat_le _)
    _ = B := by simp
theorem pcnt_lt_pow (B d : ℕ) : pcnt B d < 2 ^ B :=
  lt_of_le_of_lt (pcnt_le_self B d) Nat.lt_two_pow_self
theorem pcnt_split (B d : ℕ) : pcnt (2 * B) d = pcnt B (d % 2 ^ B) + pcnt B (d / 2 ^ B) := by
  unfold pcnt
  rw [two_mul, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.mp hs]
  · apply Finset.sum_congr rfl
    intro s _
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
theorem mod_two_pow_succ' (d B : ℕ) :
    d % 2 ^ (B + 1) = d % 2 ^ B + (d.testBit B).toNat * 2 ^ B := by
  have hlt : d % 2 ^ B < 2 ^ B := Nat.mod_lt _ (by positivity)
  rw [show d % 2 ^ B + (d.testBit B).toNat * 2 ^ B = 2 ^ B * (d.testBit B).toNat + d % 2 ^ B by
    ring]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy t B with h | rfl | h
  · simp [h, show t < B + 1 by omega]
  · cases d.testBit t <;> simp
  · simp only [show ¬ t < B + 1 by omega, show ¬ t < B by omega, decide_false, Bool.false_and,
      if_false]
    cases d.testBit B <;> simp [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (show t - B ≠ 0 by omega))]
theorem pcnt_le_mod (B d : ℕ) : pcnt B d ≤ d % 2 ^ B := by
  induction B with
  | zero => simp [pcnt]
  | succ B ih =>
    rw [mod_two_pow_succ']
    unfold pcnt at ih ⊢
    rw [Finset.sum_range_succ]
    have : (d.testBit B).toNat ≤ (d.testBit B).toNat * 2 ^ B := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      nlinarith
    omega
theorem pcnt_high (B d : ℕ) (hd : d < 2 ^ B) (W : ℕ) (hW : B ≤ W) : pcnt W d = pcnt B d := by
  unfold pcnt
  rw [← Nat.add_sub_cancel' hW, Finset.sum_range_add]
  simp only [add_eq_left]
  apply Finset.sum_eq_zero
  intro s _
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  rfl
def Pst (j a : ℕ) : ℕ := dmap (2 ^ j) (pcnt (2 ^ j)) a
theorem dmap_one_id (y : ℕ) : dmap 1 (fun d => d) y = y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [dmap_zero]
    · rw [dmap_eq one_pos _ rfl, ih _ (Nat.div_lt_self hy (by norm_num))]
      simpa using Nat.mod_add_div y 2
theorem Pst_zero (a : ℕ) : Pst 0 a = a := by
  unfold Pst
  simp only [pow_zero]
  rw [dmap_congr one_pos _ (fun d => d) (pcnt_zero 1) rfl, dmap_one_id]
  intro d hd
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl <;> simp [pcnt]
theorem Pst_le (j a : ℕ) : Pst j a ≤ a :=
  dmap_le (by positivity) _ (pcnt_zero _)
    (fun d _ => le_trans (pcnt_le_mod _ d) (Nat.mod_le _ _)) a
theorem tb_hi {y W q : ℕ} (hy : y < 2 ^ W) (hq : W ≤ q) : y.testBit q = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hq))
theorem swar_dmap {W B y m : ℕ} (hB : 0 < B) (hy : y < 2 ^ W)
    (hm : ∀ p, m.testBit p = (decide (p < W) && decide (p % (2 * B) < B))) :
    (y &&& m) + ((y >>> B) &&& m) = dmap (2 * B) (fun d => d % 2 ^ B + d / 2 ^ B) y := by
  have h2B : 0 < 2 * B := by omega
  have hP : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [two_mul, pow_add]
  rw [dmap_add h2B (fun d => d % 2 ^ B) (fun d => d / 2 ^ B) (by simp) (by simp)]
  congr 1
  · apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_land, hm, dmap_testBit h2B _ (by simp)
      (fun d hd => lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hp := Nat.mod_lt p h2B
    have e : p % (2 * B) + 2 * B * (p / (2 * B)) = p := Nat.mod_add_div p (2 * B)
    by_cases h1 : p % (2 * B) < B
    · simp only [h1, hp, decide_true, Bool.true_and, Bool.and_true]
      rw [e]
      by_cases hpW : p < W
      · simp [hpW]
      · simp [hpW, tb_hi hy (show W ≤ p by omega)]
    · simp [h1]
  · apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_land, hm, Nat.testBit_shiftRight, dmap_testBit h2B _ (by simp)
      (fun d hd => lt_of_le_of_lt (Nat.div_le_self _ _) hd)]
    rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have e : p % (2 * B) + 2 * B * (p / (2 * B)) = p := Nat.mod_add_div p (2 * B)
    by_cases h1 : p % (2 * B) < B
    · have h3 : p % (2 * B) + B < 2 * B := by omega
      simp only [h1, h3, decide_true, Bool.true_and, Bool.and_true]
      rw [show p % (2 * B) + B + 2 * B * (p / (2 * B)) = B + p by omega]
      by_cases hpW : p < W
      · simp [hpW]
      · simp [hpW, tb_hi hy (show W ≤ B + p by omega)]
    · simp only [h1, decide_false, Bool.and_false]
      have : ¬ (p % (2 * B) + B < 2 * B) := by omega
      simp [this]
theorem Pst_succ {W j a m : ℕ} (ha : a < 2 ^ W)
    (hm : ∀ p, m.testBit p = (decide (p < W) && decide (p % (2 * 2 ^ j) < 2 ^ j))) :
    (Pst j a &&& m) + ((Pst j a >>> 2 ^ j) &&& m) = Pst (j + 1) a := by
  set B := 2 ^ j with hBdef
  have hB : 0 < B := by positivity
  have h2B : 0 < 2 * B := by omega
  rw [swar_dmap hB (lt_of_le_of_lt (Pst_le j a) ha) hm]
  unfold Pst
  rw [← hBdef, dmap_regroup hB _ (pcnt_zero _)]
  rw [dmap_comp h2B _ _ (by simp [pcnt_zero]) (by simp)]
  · rw [show 2 ^ (j + 1) = 2 * B by rw [pow_succ]; ring]
    apply dmap_congr h2B _ _ (by simp [pcnt_zero]) (pcnt_zero _)
    intro d _
    have h1 := pcnt_lt_pow B (d % 2 ^ B)
    have h2 := pcnt_lt_pow B (d / 2 ^ B)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt h1, zero_add, pcnt_split]
  · intro d _
    have h1 := pcnt_lt_pow B (d % 2 ^ B)
    have h2 := pcnt_lt_pow B (d / 2 ^ B)
    have hP : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [two_mul, pow_add]
    rw [hP]; nlinarith
theorem Pst_final {W J a : ℕ} (ha : a < 2 ^ W) (hJ : W ≤ 2 ^ J) : Pst J a = pcnt W a := by
  unfold Pst
  have hlt : a < 2 ^ 2 ^ J := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hJ)
  rw [dmap_of_lt (by positivity) _ (pcnt_zero _) hlt]
  exact pcnt_high W a ha _ hJ
def MaskP (W j t m : ℕ) : Prop :=
  ∀ p, m.testBit p = (decide (p < W) && decide (p < 2 ^ t) && decide (p % 2 ^ (j + 1) < 2 ^ j))
theorem maskP_init {W j : ℕ} (h : 2 ^ j < W) :
    MaskP W j (j + 1) (((1 <<< 2 ^ j) % 2 ^ W + (2 ^ W - 1)) % 2 ^ W) := by
  have hlt : 2 ^ 2 ^ j < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) h
  have h1' : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hlt,
    show (2 ^ 2 ^ j + (2 ^ W - 1)) % 2 ^ W = 2 ^ 2 ^ j - 1 by
      rw [show 2 ^ 2 ^ j + (2 ^ W - 1) = (2 ^ 2 ^ j - 1) + 2 ^ W by
        have : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
        have : 1 ≤ 2 ^ W := Nat.one_le_two_pow
        omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  intro p
  rw [Nat.testBit_two_pow_sub_one]
  have hj : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  by_cases h1 : p < 2 ^ j
  · have : p % 2 ^ (j + 1) = p := Nat.mod_eq_of_lt (by omega)
    simp [h1, this, show p < W by omega, show p < 2 ^ (j + 1) by omega]
  · by_cases h2 : p < 2 ^ (j + 1)
    · have : p % 2 ^ (j + 1) = p := Nat.mod_eq_of_lt h2
      simp [h1, this]
    · simp [h1, h2]
theorem maskP_step {W j t m : ℕ} (hm : MaskP W j t m) (ht : j + 1 ≤ t) :
    MaskP W j (t + 1) (m ||| (m <<< 2 ^ t) % 2 ^ W) := by
  intro p
  rw [Nat.testBit_lor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hm]
  have hd : 2 ^ (j + 1) ∣ 2 ^ t := pow_dvd_pow 2 ht
  have hts : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  by_cases hp : p < 2 ^ t
  · simp only [hp, show p < 2 ^ (t + 1) by omega, show ¬ (2 ^ t ≤ p) by omega, decide_true,
      decide_false, Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false]
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 ^ t + q := ⟨p - 2 ^ t, by omega⟩
    have e : (2 ^ t + q) % 2 ^ (j + 1) = q % 2 ^ (j + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    rw [hm]
    simp only [hp, show 2 ^ t ≤ 2 ^ t + q by omega, Nat.add_sub_cancel_left, e, decide_false,
      decide_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]
    by_cases hq : q < 2 ^ t
    · simp [hq, show 2 ^ t + q < 2 ^ (t + 1) by omega]
      by_cases hw : 2 ^ t + q < W
      · simp [hw, show q < W by omega]
      · simp [hw]
    · simp [hq, show ¬ (2 ^ t + q < 2 ^ (t + 1)) by omega]
theorem maskP_final {W j J m : ℕ} (hm : MaskP W j J m) (hJ : W ≤ 2 ^ J) :
    ∀ p, m.testBit p = (decide (p < W) && decide (p % (2 * 2 ^ j) < 2 ^ j)) := by
  intro p
  rw [hm, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring]
  by_cases hp : p < W
  · simp [hp, show p < 2 ^ J by omega]
  · simp [hp]
theorem maskP_lt {W j t m : ℕ} (hm : MaskP W j t m) : m < 2 ^ W := by
  apply Nat.lt_pow_two_of_testBit
  intro p hp
  rw [hm]; simp [show ¬ p < W by omega]
end CS494S.EVA
end

section
set_option autoImplicit false
namespace CS494S.EVA
open CS494S CS494S.EV
section
variable {x : List Bool} {W S : ℕ}
structure PFr (W : ℕ) (st0 s : St) : Prop where
  keep : ∀ i : Wd, ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → s.w i = st0.w i
  dirty : s.dirty = st0.dirty
  ia : s.ia = st0.ia
  stk : s.stk = st0.stk
  bnd : ∀ i, s.w i < 2 ^ W
theorem PFr.op {st0 s : St} (h : PFr W st0 s) (hW : 1 ≤ W) (o : Op) (ho : okBnd o = true)
    (hk : ∀ i : Wd, ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → (o.apply x W s).w i = s.w i)
    (hd : (o.apply x W s).dirty = s.dirty) (hi : (o.apply x W s).ia = s.ia)
    (hs : (o.apply x W s).stk = s.stk) : PFr W st0 (o.apply x W s) :=
  ⟨fun i hi' => (hk i hi').trans (h.keep i hi'), hd.trans h.dirty, hi.trans h.ia,
    hs.trans h.stk, bnd_apply hW o ho s h.bnd⟩
theorem scr_ne {i : Wd} (h : ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val)) (j : ℕ) (hj : 48 ≤ j)
    (hj2 : j < 57) (hjW : j < 112) : i ≠ ⟨j, hjW⟩ := by
  intro e; subst e; simp at h; omega
theorem PFr.set {st0 s : St} (h : PFr W st0 s) (d : Wd) (hd : 48 ≤ d.val ∧ d.val < 57) (v : ℕ)
    (hv : v < 2 ^ W) : PFr W st0 (s.set d v) := by
  refine ⟨fun i hi => ?_, h.dirty, h.ia, h.stk, fun i => ?_⟩
  · have : i ≠ d := by intro e; subst e; exact hi (Or.inl hd)
    simp [this, h.keep i hi]
  · by_cases e : i = d
    · simp [e, hv]
    · simp [e, h.bnd i]
theorem PFr.of {st0 s s' : St} (h : PFr W st0 s)
    (hk : ∀ i : Wd, ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → s'.w i = s.w i)
    (hd : s'.dirty = s.dirty) (hi : s'.ia = s.ia) (hs : s'.stk = s.stk)
    (hb : ∀ i, s'.w i < 2 ^ W) : PFr W st0 s' :=
  ⟨fun i hi' => (hk i hi').trans (h.keep i hi'), hd.trans h.dirty, hi.trans h.ia,
    hs.trans h.stk, hb⟩
theorem scr_vals {i : Wd} (h : ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val)) :
    i ≠ 48 ∧ i ≠ 49 ∧ i ≠ 50 ∧ i ≠ 51 ∧ i ≠ 52 ∧ i ≠ 53 ∧ i ≠ 54 ∧ i ≠ 55 ∧ i ≠ 56 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at h)
theorem bnd_applyAll {x : List Bool} (hW : 1 ≤ W) (os : List Op) (ho : os.all okBnd = true)
    (st : St) (hb : ∀ i, st.w i < 2 ^ W) : ∀ i, (applyAll x W os st).w i < 2 ^ W := by
  induction os generalizing st with
  | nil => exact hb
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ho
    exact ih ho.2 _ (bnd_apply hW o ho.1 st hb)
theorem pow_WB_lt {W : ℕ} (hW : 1 ≤ W) : 2 ^ Nat.clog 2 W < 2 * W := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 W) with h | h
  · rw [h]; omega
  · have := Nat.pow_lt_of_lt_clog (b := 2) (x := W) (y := Nat.clog 2 W - 1) (by omega)
    rw [show Nat.clog 2 W = Nat.clog 2 W - 1 + 1 by omega, pow_succ]; omega
theorem two_mul_le_pow {W : ℕ} (hW : 1 ≤ W) : 2 * W ≤ 2 ^ W := by
  induction W with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [pow_succ]; have := ih hn; omega
theorem clog_le_log {W : ℕ} : Nat.clog 2 W ≤ Nat.log 2 W + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) W).le
structure IInv (W WB j A : ℕ) (st0 s : St) : Prop where
  fr : PFr W st0 s
  w48 : s.w 48 = Pst j A
  w49 : s.w 49 = j
  w50 : s.w 50 = 2 ^ j
  t_ge : j + 1 ≤ s.w 53
  t_le : s.w 53 ≤ WB
  w52 : s.w 52 = 2 ^ s.w 53
  w51 : MaskP W j (s.w 53) (s.w 51)
  w55 : s.w 55 = if s.w 53 < WB then 1 else 0
structure OInv (W WB A : ℕ) (st0 s : St) : Prop where
  fr : PFr W st0 s
  j_le : s.w 49 ≤ WB
  w48 : s.w 48 = Pst (s.w 49) A
  w50 : s.w 50 = 2 ^ s.w 49
  w54 : s.w 54 = if s.w 49 < WB then 1 else 0
theorem lt_op_val (a b : ℕ) : (if a < b then 1 else 0 : ℕ) % 2 = 1 ↔ a < b := by
  split_ifs with h <;> simp [h]
theorem inner_body {st0 : St} {WB j A : ℕ} (hW : 1 ≤ W) (hWB : W ≤ 2 ^ WB)
    (hWB2 : 2 ^ WB < 2 ^ W) (hWBc : WB = Nat.clog 2 W) (h64 : st0.w 64 = WB) (hj : 2 ^ j < W)
    (hlen : st0.w 20 + 3 * W ≤ st0.dirty.length) (hlt : st0.dirty.length < 2 ^ W)
    (s : St) (hs : IInv W WB j A st0 s) (hc : s.w 55 % 2 = 1) :
    Fw x W S (seqs [shlV 56 51 52, .op (.bor 51 51 56), .op (.add 52 52 52), .op (.inc 53),
        .op (.lt 55 53 64)]) s
      (fun s' => IInv W WB j A st0 s' ∧ WB - s'.w 53 < WB - s.w 53) (20 * opCost W S) := by
  have ht : s.w 53 < WB := by
    rw [hs.w55] at hc; split_ifs at hc with h <;> simp_all
  have hT : 2 ^ s.w 53 < W := Nat.pow_lt_of_lt_clog (hWBc ▸ ht)
  have k20 : s.w 20 = st0.w 20 := hs.fr.keep 20 (by decide)
  have k64 : s.w 64 = st0.w 64 := hs.fr.keep 64 (by decide)
  have e20 : (16 + 4) * opCost W S = 16 * opCost W S + 4 * opCost W S := by ring
  rw [show 20 * opCost W S = 16 * opCost W S + 4 * opCost W S by ring]
  refine fw_seq (fw_spec (shlV_ok x W S 56 51 52 (by decide) (by decide) (by decide))
    ⟨hs.fr.bnd, by rw [k20, hs.w52, hs.fr.dirty]; omega, by rw [hs.fr.dirty]; exact hlt⟩) ?_
  rintro s1 ⟨h1v, h1k, h1d, h1i, h1s, h1b⟩
  have fr1 : PFr W st0 s1 := ⟨fun i hi => by
      by_cases hi2 : i.val < 108
      · rw [h1k i (scr_ne hi 56 (by omega) (by omega) (by omega)) hi2]; exact hs.fr.keep i hi
      · exact absurd (Or.inr (by omega)) hi,
    h1d.trans hs.fr.dirty, h1i.trans hs.fr.ia, h1s.trans hs.fr.stk, h1b⟩
  refine fw_mono (fw_ops [.bor 51 51 56, .add 52 52 52, .inc 53, .lt 55 53 64] rfl (by simp) s1)
    ?_ (by simp)
  rintro _ rfl
  have g51 : s1.w 51 = s.w 51 := h1k 51 (by decide) (by decide)
  have g52 : s1.w 52 = s.w 52 := h1k 52 (by decide) (by decide)
  have g53 : s1.w 53 = s.w 53 := h1k 53 (by decide) (by decide)
  have g48 : s1.w 48 = s.w 48 := h1k 48 (by decide) (by decide)
  have g49 : s1.w 49 = s.w 49 := h1k 49 (by decide) (by decide)
  have g50 : s1.w 50 = s.w 50 := h1k 50 (by decide) (by decide)
  have g64 : s1.w 64 = s.w 64 := h1k 64 (by decide) (by decide)
  have hpow : 2 ^ (s.w 53 + 1) < 2 ^ W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hWB2
  have hm2 : (2 ^ s.w 53 + 2 ^ s.w 53) % 2 ^ W = 2 ^ (s.w 53 + 1) := by
    rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hpow; omega), pow_succ]; ring
  have hm3 : (s.w 53 + 1) % 2 ^ W = s.w 53 + 1 :=
    Nat.mod_eq_of_lt ((Nat.lt_two_pow_self).trans hpow)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine fr1.of (fun i hi => ?_) rfl rfl rfl (bnd_applyAll hW _ rfl _ fr1.bnd)
    obtain ⟨_, _, _, a1, a2, a3, _, a5, _⟩ := scr_vals hi
    simp [applyAll, Op.apply, a1, a2, a3, a5]
  · simp [applyAll, Op.apply, g48, hs.w48]
  · simp [applyAll, Op.apply, g49, hs.w49]
  · simp [applyAll, Op.apply, g50, hs.w50]
  · simp [applyAll, Op.apply, g53, hm3]; have := hs.t_ge; omega
  · simp [applyAll, Op.apply, g53, hm3]; omega
  · simp [applyAll, Op.apply, g52, g53, hm3, hs.w52, hm2]
  · simp only [applyAll, Op.apply, set_w]
    simp [g53, hm3, g51]
    rw [h1v, hs.w52]
    exact maskP_step hs.w51 hs.t_ge
  · simp [applyAll, Op.apply, g53, hm3, g64, k64, h64]
  · simp [applyAll, Op.apply, g53, hm3]; omega
theorem outer_body {st0 : St} {WB A : ℕ} (hW : 1 ≤ W) (hWB : W ≤ 2 ^ WB)
    (hWB2 : 2 ^ WB < 2 ^ W) (hWBc : WB = Nat.clog 2 W) (h64 : st0.w 64 = WB) (hA : A < 2 ^ W)
    (hlen : st0.w 20 + 3 * W ≤ st0.dirty.length) (hlt : st0.dirty.length < 2 ^ W)
    (s : St) (hs : OInv W WB A st0 s) (hc : s.w 54 % 2 = 1) :
    Fw x W S (seqs [
      setc 51 1, shlV 51 51 50, .op (.dec 51),
      .op (.add 52 50 50), .op (.copy 53 49), .op (.inc 53), .op (.lt 55 53 64),
      .loop 55 (seqs [shlV 56 51 52, .op (.bor 51 51 56), .op (.add 52 52 52), .op (.inc 53),
        .op (.lt 55 53 64)]),
      .op (.band 56 48 51), shrV 48 48 50, .op (.band 48 48 51), .op (.add 48 48 56),
      .op (.add 50 50 50), .op (.inc 49), .op (.lt 54 49 64)]) s
      (fun s' => OInv W WB A st0 s' ∧ WB - s'.w 49 < WB - s.w 49)
      (46 * opCost W S + (WB + 1) * (20 * opCost W S + ctlCost)) := by
  set j := s.w 49 with hjdef
  have hjW : j < WB := by
    rw [hs.w54] at hc; split_ifs at hc with h <;> simp_all
  have hj : 2 ^ j < W := Nat.pow_lt_of_lt_clog (hWBc ▸ hjW)
  have hpj : 2 ^ (j + 1) < 2 ^ W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hWB2
  have hj1 : j + 1 < 2 ^ W := (Nat.lt_two_pow_self).trans hpj
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have k20 : s.w 20 = st0.w 20 := hs.fr.keep 20 (by decide)
  have k64 : s.w 64 = st0.w 64 := hs.fr.keep 64 (by decide)
  refine fw_mono (c := 3 * opCost W S + (16 * opCost W S + (opCost W S + (opCost W S +
    (opCost W S + (opCost W S + (opCost W S + ((WB + 1) * (20 * opCost W S + ctlCost) +
    (opCost W S + (16 * opCost W S + 5 * opCost W S)))))))))) ?_ (fun _ h => h)
    (le_of_eq (by ring))
  refine fw_seq (fw_setc1 51 (by decide) hW) ?_
  rintro _ rfl
  refine fw_seq (fw_spec (shlV_ok x W S 51 51 50 (by decide) (by decide) (by decide))
    ⟨fun i => by by_cases e : i = 51 <;> simp [← hjdef, e, hs.fr.bnd i, h1W],
     by simp [← hjdef, k20, hs.w50, hs.fr.dirty]; have := hj; omega, by simp [← hjdef, hs.fr.dirty]; exact hlt⟩) ?_
  rintro s2 ⟨h2v, h2k, h2d, h2i, h2s, h2b⟩
  simp only [set_w, if_true, show (50 : Wd) ≠ 51 by decide, if_false] at h2v
  rw [hs.w50] at h2v
  have e2 : ∀ i : Wd, i ≠ 51 → i.val < 108 → s2.w i = s.w i := fun i hi hi2 => by
    rw [h2k i hi hi2]; simp [← hjdef, hi]
  have fr2 : PFr W st0 s2 := hs.fr.of (fun i hi => by
      by_cases hi2 : i.val < 108
      · exact e2 i (scr_vals hi).2.2.2.1 hi2
      · exact absurd (Or.inr (by omega)) hi) h2d h2i h2s h2b
  refine fw_seq (fw_op' (.dec 51) rfl s2) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.add 52 50 50) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.copy 53 49) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.inc 53) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.lt 55 53 64) rfl _) ?_
  rintro _ rfl
  set s3 := applyAll x W [.dec 51, .add 52 50 50, .copy 53 49, .inc 53, .lt 55 53 64] s2
    with hs3
  have hs3' : s3 = Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W (Op.apply x W s2
      (.dec 51)) (.add 52 50 50)) (.copy 53 49)) (.inc 53)) (.lt 55 53 64) := rfl
  rw [← hs3']
  have g48 : s2.w 48 = s.w 48 := e2 48 (by decide) (by decide)
  have g49 : s2.w 49 = s.w 49 := e2 49 (by decide) (by decide)
  have g50 : s2.w 50 = s.w 50 := e2 50 (by decide) (by decide)
  have g64 : s2.w 64 = s.w 64 := e2 64 (by decide) (by decide)
  have hI3 : IInv W WB j A st0 s3 := by
    have hm2 : (2 ^ j + 2 ^ j) % 2 ^ W = 2 ^ (j + 1) := by
      rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hpj; omega), pow_succ]; ring
    refine ⟨fr2.of (fun i hi => ?_) rfl rfl rfl (bnd_applyAll hW _ rfl _ h2b), ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · obtain ⟨_, _, _, a1, a2, a3, _, a5, _⟩ := scr_vals hi
      simp [← hjdef, hs3, applyAll, Op.apply, a1, a2, a3, a5]
    · simp [← hjdef, hs3, applyAll, Op.apply, g48, hs.w48]
    · simp [← hjdef, hs3, applyAll, Op.apply, g49]
    · simp [← hjdef, hs3, applyAll, Op.apply, g50, hs.w50]
    · simp [← hjdef, hs3, applyAll, Op.apply, g49, Nat.mod_eq_of_lt hj1]
    · simp [← hjdef, hs3, applyAll, Op.apply, g49, Nat.mod_eq_of_lt hj1]; omega
    · simp [← hjdef, hs3, applyAll, Op.apply, g49, g50, hs.w50, Nat.mod_eq_of_lt hj1, hm2]
    · simp [← hjdef, hs3, applyAll, Op.apply, g49, Nat.mod_eq_of_lt hj1, h2v]
      have hmi := maskP_init hj
      rwa [Nat.mod_eq_of_lt (a := 1 <<< 2 ^ j) (by
        rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hj)] at hmi
    · simp [← hjdef, hs3, applyAll, Op.apply, g49, g64, k64, h64, Nat.mod_eq_of_lt hj1]
  refine fw_seq (fw_mono (fw_loop (IInv W WB j A st0) (fun s' => WB - s'.w 53) (20 * opCost W S)
    hI3 (fun s' hs' hc' => inner_body hW hWB hWB2 hWBc h64 hj hlen hlt s' hs' hc'))
    (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))) ?_
  rintro s4 ⟨hI4, hc4⟩
  have ht4 : s4.w 53 = WB := by
    have := hI4.t_le
    rw [hI4.w55] at hc4; split_ifs at hc4 with h <;> first | omega | simp at hc4
  have hm : ∀ p, (s4.w 51).testBit p = (decide (p < W) && decide (p % (2 * 2 ^ j) < 2 ^ j)) :=
    maskP_final (ht4 ▸ hI4.w51) (ht4 ▸ hWB)
  refine fw_seq (fw_op' (.band 56 48 51) rfl s4) ?_
  rintro _ rfl
  set s5 := Op.apply x W s4 (.band 56 48 51) with hs5
  have fr5 : PFr W st0 s5 := hI4.fr.of (fun i hi => by
      simp [← hjdef, hs5, Op.apply, (scr_vals hi).2.2.2.2.2.2.2.2]) rfl rfl rfl
    (bnd_apply hW _ rfl _ hI4.fr.bnd)
  have k20' : s5.w 20 = st0.w 20 := fr5.keep 20 (by decide)
  refine fw_seq (fw_spec (shrV_ok x W S 48 48 50 (by decide) (by decide) (by decide))
    ⟨fr5.bnd, by
      have : s5.w 50 = 2 ^ j := by simp [← hjdef, hs5, Op.apply, hI4.w50]
      rw [k20', this, fr5.dirty]; omega, by rw [fr5.dirty]; exact hlt⟩) ?_
  rintro s6 ⟨h6v, h6k, h6d, h6i, h6s, h6b⟩
  have fr6 : PFr W st0 s6 := fr5.of (fun i hi => by
      by_cases hi2 : i.val < 108
      · exact h6k i (scr_vals hi).1 hi2
      · exact absurd (Or.inr (by omega)) hi) h6d h6i h6s h6b
  refine fw_mono (fw_ops [.band 48 48 51, .add 48 48 56, .add 50 50 50, .inc 49, .lt 54 49 64]
    rfl (by simp) s6) ?_ (by simp)
  rintro _ rfl
  have f51 : s6.w 51 = s4.w 51 := by rw [h6k 51 (by decide) (by decide)]; simp [← hjdef, hs5, Op.apply]
  have f56 : s6.w 56 = s4.w 48 &&& s4.w 51 := by
    rw [h6k 56 (by decide) (by decide)]; simp [← hjdef, hs5, Op.apply]
  have f48 : s6.w 48 = s4.w 48 >>> 2 ^ j := by
    rw [h6v]; simp [← hjdef, hs5, Op.apply, hI4.w50]
  have f49 : s6.w 49 = j := by rw [h6k 49 (by decide) (by decide)]; simp [← hjdef, hs5, Op.apply, hI4.w49]
  have f50 : s6.w 50 = 2 ^ j := by
    rw [h6k 50 (by decide) (by decide)]; simp [← hjdef, hs5, Op.apply, hI4.w50]
  have f64 : s6.w 64 = WB := by rw [fr6.keep 64 (by decide), h64]
  have hP := Pst_succ (W := W) (j := j) (a := A) (m := s4.w 51) hA hm
  have hPlt : Pst (j + 1) A < 2 ^ W := lt_of_le_of_lt (Pst_le _ _) hA
  have hm2 : (2 ^ j + 2 ^ j) % 2 ^ W = 2 ^ (j + 1) := by
    rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hpj; omega), pow_succ]; ring
  refine ⟨⟨fr6.of (fun i hi => ?_) rfl rfl rfl (bnd_applyAll hW _ rfl _ h6b), ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨a0, a1, a2, _, _, _, a6, _, _⟩ := scr_vals hi
    simp [← hjdef, applyAll, Op.apply, a0, a1, a2, a6]
  · simp [← hjdef, applyAll, Op.apply, f49, Nat.mod_eq_of_lt hj1]; omega
  · simp only [applyAll, Op.apply, set_w]
    simp [← hjdef, f49, Nat.mod_eq_of_lt hj1, f48, f51, f56, hI4.w48]
    rw [Nat.add_comm, hP, Nat.mod_eq_of_lt hPlt]
  · simp [← hjdef, applyAll, Op.apply, f49, f50, Nat.mod_eq_of_lt hj1, hm2]
  · simp [← hjdef, applyAll, Op.apply, f49, f64, Nat.mod_eq_of_lt hj1]
  · simp [← hjdef, applyAll, Op.apply, f49, Nat.mod_eq_of_lt hj1]; omega
theorem popc_cost (m n u c : ℕ) (hmn : m ≤ n) (hm : 1 ≤ m) :
    u + (u + (3 * u + (u + (m * ((46 * u + m * (20 * u + c)) + c) + u)))) ≤
      100 * n ^ 2 * (u + c) := by
  have h1 : 1 ≤ n := le_trans hm hmn
  have h2 : m * m ≤ n * n := Nat.mul_le_mul hmn hmn
  have h3 : m ≤ n * n := le_trans hmn (by nlinarith)
  have h4 : 1 ≤ n * n := by nlinarith
  have e : m * ((46 * u + m * (20 * u + c)) + c) = 46 * (m * u) + 20 * (m * m * u) +
      m * m * c + m * c := by ring
  rw [e, sq]
  have a1 : m * u ≤ n * n * u := Nat.mul_le_mul_right _ h3
  have a2 : m * m * u ≤ n * n * u := Nat.mul_le_mul_right _ h2
  have a3 : m * m * c ≤ n * n * c := Nat.mul_le_mul_right _ h2
  have a4 : m * c ≤ n * n * c := Nat.mul_le_mul_right _ h3
  have a5 : u ≤ n * n * u := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith
theorem popc_ok (d a : Wd) (hd : d.val < 108) (hd' : ¬ (48 ≤ d.val ∧ d.val < 57))
    (ha : a.val < 108) (ha' : ¬ (48 ≤ a.val ∧ a.val < 57)) :
    Spec x W S (popc d a)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 64 = Nat.clog 2 W ∧ 1 ≤ W ∧
        st.w 20 + 3 * W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = pcnt W (st.w a) ∧
        (∀ i : Wd, i ≠ d → ¬ ((48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val) → st'.w i = st.w i) ∧
        st'.dirty = st.dirty ∧ st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 100 * (Nat.log 2 W + 2) ^ 2 * (opCost W S + ctlCost)) := by
  rintro st ⟨hb, h64, hW, hlen, hlt⟩
  have hWB : W ≤ 2 ^ Nat.clog 2 W := Nat.le_pow_clog (by norm_num) W
  have hWB2 : 2 ^ Nat.clog 2 W < 2 ^ W := lt_of_lt_of_le (pow_WB_lt hW) (two_mul_le_pow hW)
  have hA : st.w a < 2 ^ W := hb a
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have haS : ¬ ((48 ≤ a.val ∧ a.val < 57) ∨ 108 ≤ a.val) := by omega
  have hdS : ¬ ((48 ≤ d.val ∧ d.val < 57) ∨ 108 ≤ d.val) := by omega
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := scr_vals haS
  refine fw_mono (c := opCost W S + (opCost W S + (3 * opCost W S + (opCost W S +
    ((Nat.clog 2 W + 1) * ((46 * opCost W S + (Nat.clog 2 W + 1) * (20 * opCost W S + ctlCost))
      + ctlCost) + opCost W S))))) ?_ (fun _ h => h)
    (popc_cost _ _ _ _ (by have := clog_le_log (W := W); omega) (by omega))
  refine fw_seq (fw_op' (.copy 48 a) rfl st) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.zero 49) rfl _) ?_
  rintro _ rfl
  refine fw_seq (fw_setc1 50 (by decide) hW) ?_
  rintro _ rfl
  refine fw_seq (fw_op' (.lt 54 49 64) rfl _) ?_
  rintro _ rfl
  set s4 := Op.apply x W (((Op.apply x W (Op.apply x W st (.copy 48 a)) (.zero 49))).set 50 1)
    (.lt 54 49 64) with hs4
  have hb4 : ∀ i, s4.w i < 2 ^ W := by
    intro i; simp only [hs4, Op.apply, set_w]
    split_ifs <;> first | omega | exact hb i | skip
  have hI4 : OInv W (Nat.clog 2 W) (st.w a) st s4 := by
    refine ⟨⟨fun i hi => ?_, rfl, rfl, rfl, hb4⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b0, b1, b2, _, _, _, b6, _, _⟩ := scr_vals hi
      simp [hs4, Op.apply, b0, b1, b2, b6]
    · simp [hs4, Op.apply]
    · simp [hs4, Op.apply, a0, Pst_zero]
    · simp [hs4, Op.apply]
    · simp [hs4, Op.apply, h64]
  refine fw_seq (fw_mono (fw_loop (OInv W (Nat.clog 2 W) (st.w a) st) (fun s' => Nat.clog 2 W - s'.w 49)
    (46 * opCost W S + (Nat.clog 2 W + 1) * (20 * opCost W S + ctlCost)) hI4
    (fun s' hs' hc' => outer_body hW hWB hWB2 rfl h64 hA hlen hlt s' hs' hc'))
    (fun _ h => h) (Nat.mul_le_mul_right _ (by omega))) ?_
  rintro s5 ⟨hI5, hc5⟩
  have hj5 : s5.w 49 = Nat.clog 2 W := by
    have := hI5.j_le
    rw [hI5.w54] at hc5; split_ifs at hc5 with h <;> first | omega | simp at hc5
  refine fw_op (.copy d 48) rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Op.apply, hI5.w48, hj5, Pst_final hA hWB]
  · intro i hi hs
    simp [Op.apply, hi, hI5.fr.keep i hs]
  · simp [Op.apply, hI5.fr.dirty]
  · simp [Op.apply, hI5.fr.ia]
  · simp [Op.apply, hI5.fr.stk]
  · exact bnd_apply hW _ rfl _ hI5.fr.bnd
end
end CS494S.EVA
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open CS494S.EVA
def popcnt (W n : ℕ) : ℕ := ∑ s ∈ Finset.range W, (n.testBit s).toNat
section
variable (x : List Bool) (W S : ℕ)
theorem shrV_spec (d a k : Wd) (hd : d.val < 108) (ha : a.val < 108) (hk : k.val < 108) :
    Spec x W S (shrV d a k)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w k + W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = st.w a >>> st.w k ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 16 * opCost W S) :=
  shrV_ok x W S d a k hd ha hk
theorem shlV_spec (d a k : Wd) (hd : d.val < 108) (ha : a.val < 108) (hk : k.val < 108) :
    Spec x W S (shlV d a k)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w k + W ≤ st.dirty.length ∧
        st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = (st.w a <<< st.w k) % 2 ^ W ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 16 * opCost W S) :=
  shlV_ok x W S d a k hd ha hk
def PopScr (i : Wd) : Prop := (48 ≤ i.val ∧ i.val < 57) ∨ 108 ≤ i.val
theorem popc_spec (d a : Wd) (hd : d.val < 108) (hd' : ¬ (48 ≤ d.val ∧ d.val < 57))
    (ha : a.val < 108) (ha' : ¬ (48 ≤ a.val ∧ a.val < 57)) :
    Spec x W S (popc d a)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 64 = Nat.clog 2 W ∧ 1 ≤ W ∧
        st.w 20 + 3 * W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ W)
      (fun st st' => st'.w d = popcnt W (st.w a) ∧
        (∀ i : Wd, i ≠ d → ¬ PopScr i → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 100 * (Nat.log 2 W + 2) ^ 2 * (opCost W S + ctlCost)) := by
  exact popc_ok (x := x) (W := W) (S := S) d a hd hd' ha ha'
theorem blkAddr_spec (d lw iw : Wd) (hd : d.val < 108) (hlw : lw.val < 108)
    (hiw : iw.val < 108) (hne : d ≠ iw) :
    Spec x W S (blkAddr d lw iw)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w 20 + st.w 17 + W ≤ st.dirty.length ∧
        st.w 20 + st.w 66 + W ≤ st.dirty.length ∧ st.dirty.length < 2 ^ W ∧
        st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 < 2 ^ W)
      (fun st st' => st'.w d = st.w 67 + (st.w lw * 2 ^ st.w 17 + st.w iw) * 2 ^ st.w 66 ∧
        (∀ i : Wd, i ≠ d → i.val < 108 → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 40 * opCost W S) := by
  exact blkAddr_ok x W S d lw iw hd hlw hiw
theorem bcast_spec (d b : Wd) :
    Spec x W S (bcast d b)
      (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w b ≤ 1)
      (fun st st' => st'.w d = (if st.w b = 1 then 2 ^ W - 1 else 0) ∧
        (∀ i : Wd, i ≠ d → st'.w i = st.w i) ∧ st'.dirty = st.dirty ∧ st'.da = st.da ∧
        st'.ia = st.ia ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
      (fun _ => 2 * opCost W S) := by
  intro st ⟨hb, h1⟩
  refine ⟨_, _, run_seqs (x := x) (W := W) (S := S) (os := [.eqz d b, .dec d]) rfl (by simp) st,
    ?_, le_rfl⟩
  have hW : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  simp only [applyAll_cons, applyAll_nil, Op.apply, set_w, set_dirty, set_da, set_ia, set_stk,
    if_true]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
    · simp [h]; rw [show 1 + (2 ^ W - 1) = 2 ^ W by omega, Nat.mod_self]
    · simp [h]
  · intro i hi; simp [hi]
  · simp only [true_and]
    intro i
    by_cases hi : i = d
    · simp [hi]; exact Nat.mod_lt _ (by positivity)
    · simp [hi]; exact hb i
end
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
open CatalyticSorting494.Sorting
inductive MN where
  | out (ℓ i s : ℕ)
  | hv (ℓ i v s : ℕ)
  | g (ℓ i : ℕ)
deriving DecidableEq
abbrev MRegs := MN → ℤ
def MN.node : MN → ℕ × ℕ
  | .out ℓ i _ => (ℓ, i)
  | .hv ℓ i _ _ => (ℓ, i)
  | .g ℓ i => (ℓ, i)
section
variable (C : VC)
def toRegs (μ : MRegs) : Regs := fun r =>
  match r with
  | .out ℓ i s => μ (.out ℓ i s)
  | .hlp ℓ i v s =>
      if C.vec ℓ i = false ∧ s = 0 ∧ v < C.md ℓ i then μ (.hv ℓ i v s) + μ (.g ℓ i)
      else μ (.hv ℓ i v s)
def mI (σ : ℤ) (ℓ : ℕ) (μ : MRegs) : MRegs := fun n =>
  match n with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then
        μ n - σ * toRegs C μ (.hlp ℓ i (C.idx (toRegs C μ) ℓ i s) s)
      else μ n
  | _ => μ n
def mV (σ : ℤ) (ℓ : ℕ) (μ : MRegs) : MRegs := fun n =>
  match n with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then
        μ n + σ * toRegs C μ (.hlp ℓ i (C.idx (toRegs C μ) ℓ i s) s)
      else μ n
  | _ => μ n
def mIII (σ : ℤ) (ℓ : ℕ) (μ : MRegs) : MRegs := fun n =>
  match n with
  | .out _ _ _ => μ n
  | .hv ℓ' i v s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true ∧ v < C.md ℓ i then
        (if C.vec ℓ i then
          μ n + σ * (if C.tbl ℓ i ((C.idx (toRegs C μ) ℓ i s + C.md ℓ i - v) % C.md ℓ i)
            then 1 else 0)
        else if v = (C.idx (toRegs C μ) ℓ i s + C.md ℓ i - C.ex ℓ i) % C.md ℓ i then
          μ n + σ * ((!C.pol ℓ i).toNat - (C.pol ℓ i).toNat : ℤ)
        else μ n)
      else μ n
  | .g ℓ' i =>
      if ℓ' = ℓ ∧ i < C.size ℓ ∧ C.vec ℓ i = false then μ n + σ * ((C.pol ℓ i).toNat : ℤ)
      else μ n
def mIn (σ : ℤ) (iv : ℕ → ℕ → Bool) (μ : MRegs) : MRegs := fun n =>
  match n with
  | .out ℓ' i s =>
      if ℓ' = 0 ∧ C.Live 0 i s = true then μ n + σ * (if iv i s then 1 else 0) else μ n
  | _ => μ n
def mcook (iv : ℕ → ℕ → Bool) : ℕ → Bool → MRegs → MRegs
  | 0, false => mIn C 1 iv
  | 0, true => mIn C (-1) iv
  | ℓ + 1, false => fun μ =>
      mV C 1 (ℓ + 1) (mcook iv ℓ true (mIII C 1 (ℓ + 1) (mcook iv ℓ false (mI C 1 (ℓ + 1) μ))))
  | ℓ + 1, true => fun μ =>
      mI C (-1) (ℓ + 1) (mcook iv ℓ true (mIII C (-1) (ℓ + 1) (mcook iv ℓ false
        (mV C (-1) (ℓ + 1) μ))))
def sg (pos : Bool) : ℤ := if pos then 1 else -1
def mstep (k : Kind) (pos : Bool) (ℓ : ℕ) : MRegs → MRegs :=
  match k with
  | .I => mI C (sg pos) ℓ
  | .III => mIII C (sg pos) ℓ
  | .V => mV C (sg pos) ℓ
def mnode (k : Kind) (pos : Bool) (ℓ i : ℕ) (μ : MRegs) : MRegs := fun n =>
  if n.node = (ℓ, i) then mstep C k pos ℓ μ n else μ n
def modOf (W κ : ℕ) : MN → ℕ
  | .out ℓ i _ => if C.vec ℓ i then 2 ^ κ else 2 ^ W
  | .hv ℓ i _ _ => if C.vec ℓ i then 2 ^ κ else 2 ^ W
  | .g _ _ => 2 ^ W
def MCong (W κ : ℕ) (μ μ' : MRegs) : Prop :=
  ∀ n, μ n ≡ μ' n [ZMOD (modOf C W κ n : ℤ)]
end
structure Lay where
  W : ℕ
  κ : ℕ
  LS : ℕ
  WB : ℕ
  KB : ℕ
  SB : ℕ
  R0 : ℕ
  D : ℕ
  HB : ℕ
  hp : ℕ → ℕ → ℕ
def Lay.blk (L : Lay) (ℓ i : ℕ) : ℕ := L.R0 + (ℓ * 2 ^ L.LS + i) * 2 ^ L.SB
def Lay.slot (L : Lay) (ℓ i t : ℕ) : ℕ := L.blk ℓ i + t * 2 ^ L.WB
def planeVal (Dt : List Bool) (a WB κ s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range κ, (Dt.getD (a + j * 2 ^ WB + s) false).toNat * 2 ^ j
def Lay.heap (L : Lay) (ℓ i v : ℕ) : ℕ := L.HB + (L.hp ℓ i + v) * 2 ^ L.WB
def Slot (C : VC) (L : Lay) (ℓ i t : ℕ) : Prop :=
  if C.vec ℓ i then t < L.κ ∨ (1 ≤ ℓ ∧ ∃ v j, v < C.md ℓ i ∧ j < L.κ ∧ t = (v + 1) * 2 ^ L.KB + j)
  else t = 0 ∨ (1 ≤ ℓ ∧ t = 1)
def RegCell (C : VC) (L : Lay) (p : ℕ) : Prop :=
  (∃ ℓ i t, ℓ ≤ L.D ∧ i < C.size ℓ ∧ Slot C L ℓ i t ∧ L.slot ℓ i t ≤ p ∧ p < L.slot ℓ i t + L.W) ∨
  (∃ ℓ i v, 1 ≤ ℓ ∧ ℓ ≤ L.D ∧ i < C.size ℓ ∧ C.vec ℓ i = false ∧ v < C.md ℓ i ∧
    L.heap ℓ i v ≤ p ∧ p < L.heap ℓ i v + L.W)
def Frame (C : VC) (L : Lay) (Dt Dt' : List Bool) : Prop :=
  Dt'.length = Dt.length ∧ ∀ p, ¬ RegCell C L p → Dt'.getD p false = Dt.getD p false
def decodeM (C : VC) (L : Lay) (Dt : List Bool) : MRegs := fun n =>
  match n with
  | .out ℓ i s =>
      if ℓ ≤ L.D ∧ C.Live ℓ i s = true then
        (if C.vec ℓ i then (planeVal Dt (L.blk ℓ i) L.WB L.κ s : ℤ)
         else (rdBits Dt (L.blk ℓ i) L.W : ℤ))
      else 0
  | .hv ℓ i v s =>
      if 1 ≤ ℓ ∧ ℓ ≤ L.D ∧ C.Live ℓ i s = true ∧ v < C.md ℓ i then
        (if C.vec ℓ i then (planeVal Dt (L.slot ℓ i ((v + 1) * 2 ^ L.KB)) L.WB L.κ s : ℤ)
         else (rdBits Dt (L.heap ℓ i v) L.W : ℤ))
      else 0
  | .g ℓ i =>
      if 1 ≤ ℓ ∧ ℓ ≤ L.D ∧ i < C.size ℓ ∧ C.vec ℓ i = false then
        (rdBits Dt (L.slot ℓ i 1) L.W : ℤ)
      else 0
structure EP where
  x : List Bool
  W : ℕ
  S : ℕ
  Inv : St → Prop
  C : VC
  iv : ℕ → ℕ → Bool
  LS : ℕ
  HP : ℕ
  κ : ℕ
  base : ℕ
  cD : ℕ
  E : ℕ
  len : ℕ
  ds : Descs
  hp : ℕ → ℕ → ℕ
namespace EP
variable (P : EP)
def WB : ℕ := Nat.clog 2 P.W
def KB : ℕ := Nat.clog 2 P.κ
def SB : ℕ := P.WB + P.KB + 3
def HB : ℕ := P.base + 4 * 2 ^ P.WB
def R0 : ℕ := P.HB + P.HP * 2 ^ P.WB
def D : ℕ := P.C.depth
def lay : Lay := ⟨P.W, P.κ, P.LS, P.WB, P.KB, P.SB, P.R0, P.C.depth, P.HB, P.hp⟩
def dec (Dt : List Bool) : MRegs := decodeM P.C P.lay Dt
def cong (μ μ' : MRegs) : Prop := MCong P.C P.W P.κ μ μ'
def frame (Dt Dt' : List Bool) : Prop := Frame P.C P.lay Dt Dt'
def stepC : ℕ := opCost P.W P.S + ctlCost
def stepBound : ℕ :=
  10 ^ 4 * (P.E + 1) * (P.cD + (P.κ + 1) * (Nat.log 2 P.W + 2) ^ 2 * P.stepC)
end EP
structure EHyp (P : EP) : Prop where
  inv_stable : ∀ st st' : St, (∀ i : Wd, i.val < 40 → st'.w i = st.w i) →
    st'.dirty.length = st.dirty.length → P.Inv st → P.Inv st'
  F_eq : P.C.F = P.W
  wf : P.C.WF
  size_le : ∀ ℓ, ℓ ≤ P.C.depth → P.C.size ℓ ≤ 2 ^ P.LS
  hp_le : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ P.C.depth → i < P.C.size ℓ → P.C.vec ℓ i = false →
    P.hp ℓ i + P.C.md ℓ i ≤ P.HP
  hp_disj : ∀ ℓ i ℓ' i' v v', 1 ≤ ℓ → ℓ ≤ P.C.depth → i < P.C.size ℓ → P.C.vec ℓ i = false →
    1 ≤ ℓ' → ℓ' ≤ P.C.depth → i' < P.C.size ℓ' → P.C.vec ℓ' i' = false → v < P.C.md ℓ i →
    v' < P.C.md ℓ' i' → P.hp ℓ i + v = P.hp ℓ' i' + v' → ℓ = ℓ' ∧ i = i'
  md_dvdW : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ P.C.depth → i < P.C.size ℓ → P.C.md ℓ i ∣ 2 ^ P.W
  md_dvdV : ∀ ℓ i k, 1 ≤ ℓ → ℓ ≤ P.C.depth → i < P.C.size ℓ → k < P.C.fanin ℓ i →
    P.C.vec (ℓ - 1) (P.C.src ℓ i k) = true → P.C.md ℓ i ∣ 2 ^ P.κ
  κ_le : 1 ≤ P.κ ∧ P.κ ≤ P.W
  vec_md : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ P.C.depth → i < P.C.size ℓ → P.C.vec ℓ i = true →
    P.C.md ℓ i ≤ 4
  work : ∀ ℓ, ℓ ≤ P.C.depth → levelWork P.C ℓ ≤ P.E
  depth_S : P.C.depth + 8 ≤ P.S
  space : P.base + evalSpace P.W P.C.depth P.LS P.HP P.κ ≤ P.len
  len_lt : P.len < 2 ^ P.W
  dSize : Desc P.x P.W P.S P.Inv P.ds.sz (fun st => st.w 40 ≤ P.C.depth)
    (fun st st' => st'.w 43 = P.C.size (st.w 40)) P.cD
  dNode : Desc P.x P.W P.S P.Inv P.ds.nd
    (fun st => st.w 40 ≤ P.C.depth ∧ st.w 41 < P.C.size (st.w 40))
    (fun st st' => st'.w 43 = (P.C.vec (st.w 40) (st.w 41)).toNat ∧
      (1 ≤ st.w 40 → st'.w 44 = P.C.fanin (st.w 40) (st.w 41) ∧
        st'.w 45 = P.C.md (st.w 40) (st.w 41) ∧ st'.w 46 = P.C.ex (st.w 40) (st.w 41) ∧
        st'.w 47 = (P.C.pol (st.w 40) (st.w 41)).toNat ∧
        (P.C.vec (st.w 40) (st.w 41) = false → st'.w 48 = P.hp (st.w 40) (st.w 41)))) P.cD
  dEdge : Desc P.x P.W P.S P.Inv P.ds.ed (fun st => 1 ≤ st.w 40 ∧ st.w 40 ≤ P.C.depth ∧
      st.w 41 < P.C.size (st.w 40) ∧ st.w 42 < P.C.fanin (st.w 40) (st.w 41))
    (fun st st' => st'.w 43 = P.C.src (st.w 40) (st.w 41) (st.w 42) ∧
      st'.w 44 = selCode (P.C.sel (st.w 40) (st.w 41) (st.w 42)) ∧
      st'.w 45 = selLane (P.C.sel (st.w 40) (st.w 41) (st.w 42))) P.cD
  dIn : Desc P.x P.W P.S P.Inv P.ds.inp (fun st => st.w 41 < P.C.size 0)
    (fun st st' => st'.w 43 = ∑ s ∈ Finset.range (P.C.lanes 0 (st.w 41)),
      (P.iv (st.w 41) s).toNat * 2 ^ s) P.cD
structure ECtx (P : EP) (st : St) : Prop where
  inv : P.Inv st
  bound : ∀ i, st.w i < 2 ^ P.W
  dlen : st.dirty.length = P.len
  w16 : st.w 16 = P.C.depth
  w17 : st.w 17 = P.LS
  w18 : st.w 18 = P.HP
  w19 : st.w 19 = P.κ
  w20 : st.w 20 = P.base
  w64 : st.w 64 = P.WB
  w65 : st.w 65 = P.KB
  w66 : st.w 66 = P.SB
  w67 : st.w 67 = P.R0
  w68 : st.w 68 = 2 ^ P.W - 1
  w69 : st.w 69 = 2 ^ P.WB
  w107 : st.w 107 = 1
def KeepStep (st st' : St) : Prop :=
  ∀ i : Wd, (i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 76) ∨ i.val = 107) → st'.w i = st.w i
def StepPostE (P : EP) (f : MRegs → MRegs) (st st' : St) : Prop :=
  P.cong (P.dec st'.dirty) (f (P.dec st.dirty)) ∧ P.frame st.dirty st'.dirty ∧ ECtx P st' ∧
    KeepStep st st' ∧ st'.stk = st.stk
def HStepE (P : EP) : Prop := ∀ (k : Kind) (pos : Bool),
  Spec P.x P.W P.S (stepProg P.ds k pos)
    (fun st => ECtx P st ∧ 1 ≤ st.w 70 ∧ st.w 70 ≤ P.C.depth ∧ st.w 71 + 1 = st.w 70)
    (fun st st' => StepPostE P (mstep P.C k pos (st.w 70)) st st')
    (fun _ => P.stepBound)
def HInE (P : EP) : Prop := ∀ (pos : Bool),
  Spec P.x P.W P.S (stepInProg P.ds pos)
    (fun st => ECtx P st)
    (fun st st' => StepPostE P (mIn P.C (sg pos) P.iv) st st')
    (fun _ => P.stepBound)
def Keep (M : Wd → Prop) (st st' : St) : Prop := ∀ i, M i → st'.w i = st.w i
def NodeW (P : EP) (ℓ i : ℕ) (st : St) : Prop :=
  st.w 70 = ℓ ∧ st.w 71 = ℓ - 1 ∧ st.w 76 = i ∧ st.w 79 = (P.C.vec ℓ i).toNat ∧
    st.w 80 = P.C.fanin ℓ i ∧ st.w 81 = P.C.md ℓ i ∧ st.w 82 = P.C.ex ℓ i ∧
    st.w 83 = (P.C.pol ℓ i).toNat ∧ st.w 103 = P.C.md ℓ i - 1 ∧
    (P.C.vec ℓ i = false → st.w 104 = P.hp ℓ i)
def IdxW (P : EP) (μ : MRegs) (ℓ i : ℕ) (st : St) : Prop :=
  if P.C.vec ℓ i then
    ∀ s, s < P.W → ((st.w 90).testBit s).toNat + 2 * ((st.w 91).testBit s).toNat =
      P.C.idx (toRegs P.C μ) ℓ i s
  else st.w 90 = P.C.idx (toRegs P.C μ) ℓ i 0
open Classical in
noncomputable def outPar (P : EP) (om : OutMap) (Dt : List Bool) (p : ℕ) : Bool :=
  decide (∃ i s, i < P.C.size P.C.depth ∧ om.act i = true ∧ om.lo i ≤ s ∧ s < om.hi i ∧
    om.a i + (s - om.lo i) = p ∧ P.dec Dt (.out P.C.depth i s) % 2 = 1)
end EV
end CS494S
end


