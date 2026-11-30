-- Prove2me | Definitions.hex_d9.hex_cc.Def_CS494X_EVh
-- name    : CS494X_EVh
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:18:20.187705+00:00
-- url     : https://prove2.me/theorems/d9ccbd88-b650-5ddb-be50-ae858231b4d4
-- title:
--   Catalytic sorting machine library, part EVh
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

import Definitions.hex_2e.hex_d2.Def_CS494X_EVg

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
abbrev WI (j : Wd) : Prop :=
  j.val = 94 ∨ j.val = 96 ∨ j.val = 98 ∨ j.val = 99 ∨ j.val = 100 ∨ j.val = 102 ∨ j.val = 105 ∨
    j.val = 106
def InvI (ℓ i : ℕ) (idx : ℕ → ℕ) (so s : St) : Prop :=
  KS P s ∧ s.w 96 ≤ P.C.md ℓ i ∧ s.w 94 = (if s.w 96 < P.C.md ℓ i then 1 else 0) ∧
    (∀ j : Wd, j.val < 108 → ¬ WI j → s.w j = so.w j) ∧ s.dirty = so.dirty ∧ s.stk = so.stk ∧
    ∀ l, l < P.W → (s.w 102).testBit l =
      (decide (idx l < s.w 96) && (P.dec so.dirty (.hv ℓ i (idx l) l)).toNat.testBit (so.w 95))
theorem vin_body (h : EHyp P) (ℓ i A : ℕ) (hV : VNode P ℓ i A) (idx : ℕ → ℕ) (so : St)
    (h78 : so.w 78 = A) (h81 : so.w 81 = P.C.md ℓ i) (h95 : so.w 95 < P.κ)
    (hidx : ∀ l, l < P.W → ((so.w 90).testBit l).toNat + 2 * ((so.w 91).testBit l).toNat = idx l)
    (s : St) (hI : InvI P ℓ i idx so s) (h94 : s.w 94 % 2 = 1) :
    RT P.x P.W P.S (seqs [maskV 99 96, hlpPlaneAddr, .op (.setDA 98), .op (.loadD 100),
      .op (.band 100 100 99), .op (.bor 102 102 100), .op (.inc 96), .op (.lt 94 96 81)]) s
      (fun s' => InvI P ℓ i idx so s' ∧ P.C.md ℓ i - s'.w 96 < P.C.md ℓ i - s.w 96)
      (54 * opCost P.W P.S) := by
  obtain ⟨hk, hv, h94', hkeep, hd, hstk, h102⟩ := hI
  set v := s.w 96 with hvdef
  have hvm : v < P.C.md ℓ i := by
    by_contra hc; rw [h94', if_neg hc] at h94; simp at h94
  have hW1 := W_pos P h
  have hlen := h.len_lt
  have fx : ∀ j : Wd, j.val < 108 → ¬ WI j → s.w j = so.w j := hkeep
  refine RT.prgB (maskV_rt P h 96 (Or.inl rfl) s hk) ?_ (by omega)
  rintro s1 ⟨h99, hw1, hd1, hda1, hstk1, hb1⟩
  have hk1 : KS P s1 := KS.mk' P hk hb1 (by rw [hd1]) (fun j hj => hw1 j
    (by intro e; subst e; revert hj; decide) (by intro e; subst e; revert hj; decide)
    (by intro e; subst e; revert hj; decide))
  have hpow : 0 < 2 ^ P.WB := by positivity
  have hbnd : A + ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ P.len := by
    have : ((v + 1) * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≤ (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by
        have := hV.md_le; omega)) _)
    have := hV.bnd; omega
  have h4 : 4 < 2 ^ P.W := by
    have := hV.bnd
    have : 4 * 2 ^ P.KB ≥ 4 := by have : 1 ≤ 2 ^ P.KB := Nat.one_le_two_pow; omega
    have : (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB ≥ 4 * 2 ^ P.KB + P.κ := Nat.le_mul_of_pos_right _ hpow
    omega
  have h78' : s1.w 78 = A := by
    rw [hw1 78 (by decide) (by decide) (by decide), fx 78 (by decide) (by decide), h78]
  have h96' : s1.w 96 = v := hw1 96 (by decide) (by decide) (by decide)
  have h95' : s1.w 95 = so.w 95 := by
    rw [hw1 95 (by decide) (by decide) (by decide), fx 95 (by decide) (by decide)]
  set j := so.w 95 with hjdef
  have hR := hV.hlp v hvm
  refine RT.prgB (hlpPlaneAddr_ok P h s1 A v h78' h96' hbnd s1 hk1 (fun _ _ => rfl)
    (by rw [h95']; exact h95)) ?_ (by omega)
  rintro s2 ⟨h98, hd2, hw2, hstk2, hb2⟩
  rw [h95'] at h98
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega))
    (by omega)) (by omega)
  set s3 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
    (Op.apply P.x P.W (Op.apply P.x P.W s2 (.setDA 98)) (.loadD 100)) (.band 100 100 99))
    (.bor 102 102 100)) (.inc 96)) (.lt 94 96 81) with hs3
  have hD : s2.dirty = so.dirty := by rw [hd2, hd1, hd]
  have hdl : so.dirty.length = P.len := by rw [← hd]; exact hk.dlen
  have e96 : s3.w 96 = v + 1 := by
    have : s2.w 96 = v := by rw [hw2 96 (by decide) (by decide), h96']
    simp [hs3, Op.apply, set_w, this]; exact Nat.mod_eq_of_lt (by have := hV.md_le; omega)
  have e81 : s2.w 81 = P.C.md ℓ i := by
    rw [hw2 81 (by decide) (by decide), hw1 81 (by decide) (by decide) (by decide),
      fx 81 (by decide) (by decide), h81]
  have e94 : s3.w 94 = if v + 1 < P.C.md ℓ i then 1 else 0 := by
    rw [← e96]; simp [hs3, Op.apply, set_w, e81]
  have w3 : ∀ j' : Wd, j'.val < 108 → ¬ WI j' → s3.w j' = so.w j' := by
    intro j' hj hn
    have a : j' ≠ 94 ∧ j' ≠ 96 ∧ j' ≠ 98 ∧ j' ≠ 99 ∧ j' ≠ 100 ∧ j' ≠ 102 ∧ j' ≠ 105 ∧
        j' ≠ 106 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hn; decide)
    simp only [hs3, Op.apply, set_w, if_neg a.1, if_neg a.2.1, if_neg a.2.2.2.2.1,
      if_neg a.2.2.2.2.2.1]
    rw [hw2 j' a.2.2.1 hj, hw1 j' a.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2]
    exact fx j' hj hn
  refine ⟨⟨KS.mk' P hk1 ?_ (by simp [hs3, Op.apply, hd2]) (fun j' hj' => ?_), by rw [e96]; omega,
    by rw [e94, e96], w3, by simp [hs3, Op.apply, hD], by simp [hs3, Op.apply, hstk2, hstk1, hstk],
    fun l hl => ?_⟩, by rw [e96]; omega⟩
  · exact apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
      (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb2)))))
  · have a : j' ≠ 94 ∧ j' ≠ 96 ∧ j' ≠ 98 ∧ j' ≠ 100 ∧ j' ≠ 102 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hj'; decide)
    simp only [hs3, Op.apply, set_w, if_neg a.1, if_neg a.2.1, if_neg a.2.2.2.1,
      if_neg a.2.2.2.2]
    exact hw2 j' a.2.2.1 (by revert hj'; decide +revert)
  · 
    have e102 : s3.w 102 = s.w 102 ||| (rdBits so.dirty (A + ((v + 1) * 2 ^ P.KB + j) * 2 ^ P.WB) P.W
        &&& s1.w 99) := by
      have a : s2.w 102 = s.w 102 := by
        rw [hw2 102 (by decide) (by decide), hw1 102 (by decide) (by decide) (by decide)]
      have b : s2.w 99 = s1.w 99 := hw2 99 (by decide) (by decide)
      simp [hs3, Op.apply, set_w, a, b, h98, hD]
    have h90 : s.w 90 = so.w 90 := fx 90 (by decide) (by decide)
    have h91 : s.w 91 = so.w 91 := fx 91 (by decide) (by decide)
    have hm := h99 l hl
    rw [h90, h91, mask_idx _ _ _ _ (lt_of_lt_of_le hvm hV.md_le) (hidx l hl)] at hm
    rw [e102, Nat.testBit_or, Nat.testBit_and, hm, h102 l hl, e96,
      PReg.testBit_read P hR so.dirty hdl j h95 l hl]
    rw [← hjdef]
    by_cases e : idx l = v
    · rw [e]; simp
    · have : (idx l < v + 1) ↔ (idx l < v) := by omega
      simp [e, this]
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
abbrev W4 (j : Wd) : Prop :=
  j.val = 93 ∨ j.val = 94 ∨ j.val = 95 ∨ j.val = 96 ∨ j.val = 97 ∨ j.val = 98 ∨ j.val = 99 ∨
    j.val = 100 ∨ j.val = 101 ∨ j.val = 102 ∨ j.val = 104 ∨ j.val = 105 ∨ j.val = 106
section
variable (ℓ i : ℕ) (add : Bool) (idx : ℕ → ℕ) (st0 : St)
def Av (l t : ℕ) : Bool := (P.dec st0.dirty (.out ℓ i l)).toNat.testBit t
def Bv (l t : ℕ) : Bool :=
  if add then (P.dec st0.dirty (.hv ℓ i (idx l) l)).toNat.testBit t
  else !(P.dec st0.dirty (.hv ℓ i (idx l) l)).toNat.testBit t
def Inv4 (s : St) : Prop :=
  KS P s ∧ s.w 95 ≤ P.κ ∧ s.w 93 = (if s.w 95 < P.κ then 1 else 0) ∧
    (∀ j : Wd, j.val < 108 → ¬ W4 j → s.w j = st0.w j) ∧ s.stk = st0.stk ∧
    P.frame st0.dirty s.dirty ∧
    (∀ n, (∀ l, l < P.W → n ≠ .out ℓ i l) → P.dec s.dirty n = P.dec st0.dirty n) ∧
    (∀ l, l < P.W → ∀ t, (P.dec s.dirty (.out ℓ i l)).toNat.testBit t =
      if t < s.w 95 then
        (Av P ℓ i st0 l t ^^ Bv P ℓ i add idx st0 l t ^^
          rip (Av P ℓ i st0 l) (Bv P ℓ i add idx st0 l) (!add) t)
      else Av P ℓ i st0 l t) ∧
    (∀ l, l < P.W → (s.w 97).testBit l =
      rip (Av P ℓ i st0 l) (Bv P ℓ i add idx st0 l) (!add) (s.w 95))
end
theorem negsel_rt (add : Bool) (s : St) :
    RT P.x P.W P.S (if add then skip else .op (.bxor 102 102 68)) s (fun s' =>
      s'.w 102 = (if add then s.w 102 else s.w 102 ^^^ s.w 68) ∧
      (∀ j : Wd, j ≠ 102 → s'.w j = s.w j) ∧ s'.dirty = s.dirty ∧ s'.da = s.da ∧
      s'.stk = s.stk) (opCost P.W P.S) := by
  cases add
  · refine RT.op (by trivial) ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [Op.apply, set_w]
    · intro j a; simp [Op.apply, set_w, a]
  · refine RT.op (by trivial) ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [Op.apply, set_w]
    · intro j a; simp [Op.apply, set_w]; intro e; subst e; rfl
def c4 (P : EP) : ℕ := 31 * opCost P.W P.S + 5 * (54 * opCost P.W P.S + ctlCost)
theorem vout_body (h : EHyp P) (ℓ i A : ℕ) (hV : VNode P ℓ i A) (add : Bool) (idx : ℕ → ℕ)
    (st0 : St) (h78 : st0.w 78 = A) (h81 : st0.w 81 = P.C.md ℓ i)
    (hidx : ∀ l, l < P.W → ((st0.w 90).testBit l).toNat + 2 * ((st0.w 91).testBit l).toNat = idx l)
    (hidl : ∀ l, l < P.W → idx l < P.C.md ℓ i)
    (s : St) (hI : Inv4 P ℓ i add idx st0 s) (h93 : s.w 93 % 2 = 1) :
    RT P.x P.W P.S (seqs [
      .op (.zero 102), .op (.zero 96), .op (.lt 94 96 81),
      .loop 94 (seqs [maskV 99 96, hlpPlaneAddr, .op (.setDA 98), .op (.loadD 100),
        .op (.band 100 100 99), .op (.bor 102 102 100), .op (.inc 96), .op (.lt 94 96 81)]),
      (if add then skip else .op (.bxor 102 102 68)),
      outPlaneAddr, .op (.setDA 98), .op (.loadD 100),
      .op (.bxor 101 100 102), .op (.band 104 100 102), .op (.bxor 100 101 97),
      .op (.band 101 101 97), .op (.bor 97 104 101), .op (.storeD 100),
      .op (.inc 95), .op (.lt 93 95 19)]) s
      (fun s' => Inv4 P ℓ i add idx st0 s' ∧ P.κ - s'.w 95 < P.κ - s.w 95) (c4 P) := by
  obtain ⟨hk, hj, h93', hkeep, hstk, hfr, hoth, hlane, hcar⟩ := hI
  set j := s.w 95 with hjdef
  have hjk : j < P.κ := by
    by_contra hc; rw [h93', if_neg hc] at h93; simp at h93
  have hW1 := W_pos P h
  have hκW := h.κ_le.2
  have hlen := h.len_lt
  have fx : ∀ x : Wd, x.val < 108 → ¬ W4 x → s.w x = st0.w x := hkeep
  have hdl : s.dirty.length = P.len := hk.dlen
  unfold c4
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) ?_ (by omega)) (by omega))
    (by omega)
  set s1 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W s (.zero 102)) (.zero 96))
    (.lt 94 96 81) with hs1
  have w1 : ∀ x : Wd, x ≠ 94 → x ≠ 96 → x ≠ 102 → s1.w x = s.w x := by
    intro x a b c; simp [hs1, Op.apply, set_w, a, b, c]
  have hk1 : KS P s1 := KS.mk' P hk (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
    (apply_bnd hW1 _ rfl _ hk.bound))) (by simp [hs1, Op.apply]) (fun x hx => w1 x
    (by intro e; subst e; revert hx; decide) (by intro e; subst e; revert hx; decide)
    (by intro e; subst e; revert hx; decide))
  have e96 : s1.w 96 = 0 := by simp [hs1, Op.apply, set_w]
  have e81 : s1.w 81 = P.C.md ℓ i := by
    rw [w1 81 (by decide) (by decide) (by decide), fx 81 (by decide) (by decide), h81]
  have e94 : s1.w 94 = if 0 < P.C.md ℓ i then 1 else 0 := by
    rw [← e81]; simp [hs1, Op.apply, set_w]
  have e102 : s1.w 102 = 0 := by simp [hs1, Op.apply, set_w]
  have hd1 : s1.dirty = s.dirty := by simp [hs1, Op.apply]
  have h95_1 : s1.w 95 = j := w1 95 (by decide) (by decide) (by decide)
  have h78_1 : s1.w 78 = A := by
    rw [w1 78 (by decide) (by decide) (by decide), fx 78 (by decide) (by decide), h78]
  have hidx1 : ∀ l, l < P.W →
      ((s1.w 90).testBit l).toNat + 2 * ((s1.w 91).testBit l).toNat = idx l := by
    intro l hl
    rw [w1 90 (by decide) (by decide) (by decide), w1 91 (by decide) (by decide) (by decide),
      fx 90 (by decide) (by decide), fx 91 (by decide) (by decide)]
    exact hidx l hl
  have hI1 : InvI P ℓ i idx s1 s1 := ⟨hk1, by rw [e96]; omega, by rw [e94, e96], fun _ _ _ => rfl,
    rfl, rfl, fun l _ => by rw [e102, e96]; simp⟩
  have hmd := hV.md_le
  refine RT.prgB (RT.mono (RT.loop (InvI P ℓ i idx s1) (fun s => P.C.md ℓ i - s.w 96) _
    (fun s hI h94 => vin_body P h ℓ i A hV idx s1 h78_1 e81 (by rw [h95_1]; exact hjk) hidx1 s hI h94)
    s1 hI1) (fun _ h => h) (c' := 5 * (54 * opCost P.W P.S + ctlCost))
    (Nat.mul_le_mul_right _ (by simp only [e96]; omega))) ?_ (by omega)
  rintro s2 ⟨⟨hk2, hv2, h94', hw2, hd2, hstk2, h102⟩, h94⟩
  have hmd2 : s2.w 96 = P.C.md ℓ i := by
    by_contra hc; rw [h94', if_pos (by omega)] at h94; simp at h94
  have hsel : ∀ l, l < P.W → (s2.w 102).testBit l =
      (P.dec st0.dirty (.hv ℓ i (idx l) l)).toNat.testBit j := by
    intro l hl
    rw [h102 l hl, hmd2, decide_eq_true (hidl l hl), Bool.true_and, hd1, h95_1,
      hoth _ (fun l' _ e => by cases e)]
  refine RT.prgB (negsel_rt P add s2) ?_ (by omega)
  rintro s3 ⟨h102b, hw3, hd3, hda3, hstk3⟩
  have w3 : ∀ x : Wd, x.val < 108 → ¬ W4 x → s3.w x = s.w x := by
    intro x hx hn
    rw [hw3 x (by intro e; subst e; revert hn; decide), hw2 x hx (by revert hn; decide +revert),
      w1 x (by intro e; subst e; revert hn; decide) (by intro e; subst e; revert hn; decide)
      (by intro e; subst e; revert hn; decide)]
  have hb3 : ∀ x, s3.w x < 2 ^ P.W := by
    intro x
    by_cases e : x = 102
    · subst e; rw [h102b]; split_ifs
      · exact hk2.bound _
      · exact Nat.xor_lt_two_pow (hk2.bound _) (hk2.bound _)
    · rw [hw3 x e]; exact hk2.bound x
  have hk3 : KS P s3 := KS.mk' P hk hb3 (by rw [hd3, hd2, hd1]) (fun x hx => w3 x
    (by revert hx; decide +revert) (by revert hx; decide +revert))
  have hBv : ∀ l, l < P.W → (s3.w 102).testBit l = Bv P ℓ i add idx st0 l j := by
    intro l hl
    have h68 : s2.w 68 = 2 ^ P.W - 1 := hk2.w68
    rw [h102b]; unfold Bv
    cases add
    · simp only [Bool.false_eq_true, if_false, Nat.testBit_xor, hsel l hl, h68,
        testBit_ones _ _ hl, Bool.xor_true]
    · simp only [if_true, hsel l hl]
  have h95_3 : s3.w 95 = j := by rw [hw3 95 (by decide), hw2 95 (by decide) (by decide), h95_1]
  have h78_3 : s3.w 78 = A := by rw [w3 78 (by decide) (by decide), fx 78 (by decide) (by decide), h78]
  have hA : A + P.κ * 2 ^ P.WB ≤ P.len := by
    have := hV.bnd
    have : P.κ * 2 ^ P.WB ≤ (4 * 2 ^ P.KB + P.κ) * 2 ^ P.WB := Nat.mul_le_mul_right _ (by omega)
    omega
  refine RT.prgB (outPlaneAddr_ok P h s3 A h78_3 hA s3 hk3 (fun _ _ => rfl)
    (by rw [h95_3]; exact hjk)) ?_ (by omega)
  rintro s4 ⟨h98, hd4, hw4, hstk4, hb4⟩
  rw [h95_3] at h98
  refine RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial) (RT.opB (by trivial)
    (RT.opB (by trivial) (RT.opL (by trivial) ?_ (by omega)) (by omega)) (by omega)) (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  set s5 := Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
    (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W (Op.apply P.x P.W
    (Op.apply P.x P.W s4 (.setDA 98)) (.loadD 100)) (.bxor 101 100 102)) (.band 104 100 102))
    (.bxor 100 101 97)) (.band 101 101 97)) (.bor 97 104 101)) (.storeD 100)) (.inc 95))
    (.lt 93 95 19) with hs5
  have hD4 : s4.dirty = s.dirty := by rw [hd4, hd3, hd2, hd1]
  have hb102 : s4.w 102 = s3.w 102 := hw4 102 (by decide) (by decide)
  have hc97 : s4.w 97 = s.w 97 := by
    rw [hw4 97 (by decide) (by decide), hw3 97 (by decide), hw2 97 (by decide) (by decide),
      w1 97 (by decide) (by decide) (by decide)]
  have e5d : s5.dirty = wrBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W
      ((rdBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W ^^^ s4.w 102) ^^^ s4.w 97) := by
    simp only [hs5, Op.apply, set_w, set_dirty, set_da, if_pos rfl, hD4, h98]
    simp
  have e5_97 : s5.w 97 = (rdBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W &&& s4.w 102) |||
      ((rdBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W ^^^ s4.w 102) &&& s4.w 97) := by
    simp only [hs5, Op.apply, set_w, set_dirty, set_da, hD4, h98]
    simp
  have h95_4 : s4.w 95 = j := by rw [hw4 95 (by decide) (by decide), h95_3]
  have hj1 : j + 1 < 2 ^ P.W := lt_of_le_of_lt (by omega : j + 1 ≤ P.W) Nat.lt_two_pow_self
  have e5_95 : s5.w 95 = j + 1 := by
    simp [hs5, Op.apply, set_w, h95_4]; exact Nat.mod_eq_of_lt hj1
  have h19 : s4.w 19 = P.κ := by rw [hw4 19 (by decide) (by decide)]; exact hk3.w19
  have e5_93 : s5.w 93 = if j + 1 < P.κ then 1 else 0 := by
    simp [hs5, Op.apply, set_w, h95_4, h19, Nat.mod_eq_of_lt hj1]
  have w5 : ∀ x : Wd, x.val < 108 → ¬ W4 x → s5.w x = s.w x := by
    intro x hx hn
    have a : x ≠ 93 ∧ x ≠ 95 ∧ x ≠ 97 ∧ x ≠ 100 ∧ x ≠ 101 ∧ x ≠ 104 ∧ x ≠ 98 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hn; decide)
    simp only [hs5, Op.apply, set_w, set_dirty, set_da, if_neg a.1, if_neg a.2.1, if_neg a.2.2.1,
      if_neg a.2.2.2.1, if_neg a.2.2.2.2.1, if_neg a.2.2.2.2.2.1]
    rw [hw4 x a.2.2.2.2.2.2 hx]; exact w3 x hx hn
  have hb5 : ∀ x, s5.w x < 2 ^ P.W := by
    simp only [hs5]
    exact apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
      (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _
      (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ (apply_bnd hW1 _ rfl _ hb4)))))))))
  have hR := hV.out
  have hrd : ∀ l, l < P.W →
      (rdBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W).testBit l = Av P ℓ i st0 l j := by
    intro l hl
    have := PReg.testBit_read P hR s.dirty hdl j hjk l hl
    rw [this, hlane l hl j, if_neg (lt_irrefl _)]
  have hcb : ∀ l, l < P.W → (s4.w 97).testBit l =
      rip (Av P ℓ i st0 l) (Bv P ℓ i add idx st0 l) (!add) j := by
    intro l hl; rw [hc97, hcar l hl]
  have hbb : ∀ l, l < P.W → (s4.w 102).testBit l = Bv P ℓ i add idx st0 l j := by
    intro l hl; rw [hb102, hBv l hl]
  obtain ⟨hwl, hwo, hwf⟩ := hR.write s.dirty hdl j hjk
    ((rdBits s.dirty (A + (0 * 2 ^ P.KB + j) * 2 ^ P.WB) P.W ^^^ s4.w 102) ^^^ s4.w 97)
  refine ⟨⟨KS.mk' P hk hb5 (by rw [e5d, wrBits_length']) (fun x hx => w5 x
      (by revert hx; decide +revert) (by revert hx; decide +revert)),
    by rw [e5_95]; omega, by rw [e5_93, e5_95], fun x hx hn => by rw [w5 x hx hn]; exact fx x hx hn,
    by simp [hs5, Op.apply, hstk4, hstk3, hstk2, hs1, hstk], by rw [e5d]; exact frame_trans' P hfr hwf,
    fun n hn => by rw [e5d, hwo n hn]; exact hoth n hn, fun l hl t => ?_, fun l hl => ?_⟩,
    by rw [e5_95]; omega⟩
  · rw [e5d, hwl l hl, Int.toNat_natCast, sbn_testBit, e5_95]
    by_cases ht : t = j
    · subst ht
      rw [if_pos rfl, if_pos (by omega), Nat.testBit_xor, Nat.testBit_xor, hrd l hl, hbb l hl,
        hcb l hl]
    · rw [if_neg ht, hlane l hl t]
      by_cases ht2 : t < j
      · rw [if_pos ht2, if_pos (by omega)]
      · rw [if_neg ht2, if_neg (by omega)]
  · rw [e5_97, e5_95, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
      hrd l hl, hbb l hl, hcb l hl]
    rfl
theorem neg_sum (f : ℕ → Bool) (k : ℕ) :
    (∑ t ∈ Finset.range k, (((!f t).toNat : ℕ) : ℤ) * 2 ^ t) =
      2 ^ k - 1 - ∑ t ∈ Finset.range k, (((f t).toNat : ℕ) : ℤ) * 2 ^ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    cases f k <;> simp <;> ring
theorem initc_rt (add : Bool) (s : St) :
    RT P.x P.W P.S (if add then .op (.zero 97) else .op (.copy 97 68)) s (fun s' =>
      s'.w 97 = (if add then 0 else s.w 68) ∧ (∀ j : Wd, j ≠ 97 → s'.w j = s.w j) ∧
      s'.dirty = s.dirty ∧ s'.stk = s.stk) (opCost P.W P.S) := by
  cases add
  · refine RT.op (by trivial) ⟨?_, ?_, rfl, rfl⟩
    · simp [Op.apply, set_w]
    · intro j a; simp [Op.apply, set_w, a]
  · refine RT.op (by trivial) ⟨?_, ?_, rfl, rfl⟩
    · simp [Op.apply, set_w]
    · intro j a; simp [Op.apply, set_w, a]
theorem vecIV_rt (h : EHyp P) (ℓ i A : ℕ) (hV : VNode P ℓ i A) (add : Bool) (idx : ℕ → ℕ)
    (st0 : St) (hk : KS P st0) (h78 : st0.w 78 = A) (h81 : st0.w 81 = P.C.md ℓ i)
    (hidx : ∀ l, l < P.W → ((st0.w 90).testBit l).toNat + 2 * ((st0.w 91).testBit l).toNat = idx l)
    (hidl : ∀ l, l < P.W → idx l < P.C.md ℓ i) :
    RT P.x P.W P.S (vecIV add) st0 (fun s =>
      (∀ l, l < P.W → P.dec s.dirty (.out ℓ i l) ≡
        P.dec st0.dirty (.out ℓ i l) + sg add * P.dec st0.dirty (.hv ℓ i (idx l) l)
          [ZMOD 2 ^ P.κ]) ∧
      (∀ n, (∀ l, l < P.W → n ≠ .out ℓ i l) → P.dec s.dirty n = P.dec st0.dirty n) ∧
      P.frame st0.dirty s.dirty ∧ KS P s ∧ (∀ j : Wd, j.val < 108 → ¬ W4 j → s.w j = st0.w j) ∧
      s.stk = st0.stk)
      (3 * opCost P.W P.S + (P.κ + 1) * (c4 P + ctlCost)) := by
  have hW1 := W_pos P h
  have hκW := h.κ_le.2
  unfold vecIV
  refine RT.opB (by trivial) (RT.prgB (initc_rt P add _) ?_ (by omega)) (by omega)
  rintro s1 ⟨h97, hw1, hd1, hstk1⟩
  refine RT.opB (by trivial) ?_ (by omega)
  set s2 := Op.apply P.x P.W s1 (.lt 93 95 19) with hs2
  have w2 : ∀ x : Wd, x ≠ 93 → x ≠ 95 → x ≠ 97 → s2.w x = st0.w x := by
    intro x a b c
    simp [hs2, Op.apply, set_w, a]; rw [hw1 x c]; simp [Op.apply, set_w, b]
  have e95 : s2.w 95 = 0 := by
    simp [hs2, Op.apply, set_w]; rw [hw1 95 (by decide)]; simp [Op.apply, set_w]
  have e93 : s2.w 93 = if 0 < P.κ then 1 else 0 := by
    simp [hs2, Op.apply, set_w]
    rw [hw1 95 (by decide), hw1 19 (by decide)]; simp [Op.apply, set_w, hk.w19]
  have e97 : s2.w 97 = if add then 0 else 2 ^ P.W - 1 := by
    simp [hs2, Op.apply, set_w, h97]
    split_ifs
    · rfl
    · simp [Op.apply, set_w, hk.w68]
  have hd2 : s2.dirty = st0.dirty := by simp [hs2, Op.apply, hd1]
  have hb2 : ∀ x, s2.w x < 2 ^ P.W := by
    apply apply_bnd hW1 _ rfl
    intro x
    by_cases e : x = 97
    · subst e; rw [h97]; split_ifs
      · exact Nat.two_pow_pos _
      · simp only [Op.apply, set_w]; split_ifs
        · simp
        · exact hk.bound _
    · rw [hw1 x e]; exact apply_bnd hW1 _ rfl _ hk.bound x
  have hI1 : Inv4 P ℓ i add idx st0 s2 := by
    refine ⟨KS.mk' P hk hb2 (by rw [hd2]) (fun x hx => w2 x (by intro e; subst e; revert hx; decide)
      (by intro e; subst e; revert hx; decide) (by intro e; subst e; revert hx; decide)),
      by omega, by rw [e93, e95], fun x hx hn => w2 x (by intro e; subst e; revert hn; decide)
      (by intro e; subst e; revert hn; decide) (by intro e; subst e; revert hn; decide),
      by simp [hs2, Op.apply, hstk1], by rw [hd2]; exact frame_refl' P _,
      fun n _ => by rw [hd2], fun l _ t => ?_, fun l hl => ?_⟩
    · rw [e95, hd2]; simp; rfl
    · rw [e95, e97]; simp only [rip]
      cases add
      · simp [testBit_ones _ _ hl]
      · simp
  rw [seqs_one]
  refine RT.mono (RT.loop (Inv4 P ℓ i add idx st0) (fun s => P.κ - s.w 95) _
    (fun s hI h93 => vout_body P h ℓ i A hV add idx st0 h78 h81 hidx hidl s hI h93) s2 hI1) ?_ ?_
  · rintro s ⟨⟨hk', hj, h93', hkeep, hstk, hfr, hoth, hlane, -⟩, h93⟩
    have hjk : s.w 95 = P.κ := by
      by_contra hc
      rw [h93', if_pos (by omega)] at h93; simp at h93
    refine ⟨fun l hl => ?_, hoth, hfr, hk', hkeep, hstk⟩
    have hRh := hV.hlp (idx l) (hidl l hl)
    rw [PReg.val_bits P hV.out s.dirty l, PReg.val_bits P hV.out st0.dirty l,
      PReg.val_bits P hRh st0.dirty l]
    have e : ∀ t ∈ Finset.range P.κ, ((((P.dec s.dirty (.out ℓ i l)).toNat.testBit t).toNat : ℤ) *
        2 ^ t) = (((Av P ℓ i st0 l t ^^ Bv P ℓ i add idx st0 l t ^^
          rip (Av P ℓ i st0 l) (Bv P ℓ i add idx st0 l) (!add) t).toNat : ℕ) : ℤ) * 2 ^ t := by
      intro t ht
      rw [hlane l hl t, if_pos (by rw [hjk]; exact Finset.mem_range.mp ht)]
    rw [Finset.sum_congr rfl e]
    have hr := rip_sum (Av P ℓ i st0 l) (Bv P ℓ i add idx st0 l) (!add) P.κ
    apply Int.modEq_iff_dvd.mpr
    cases add
    · have hB : (∑ t ∈ Finset.range P.κ, (((Bv P ℓ i false idx st0 l t).toNat : ℕ) : ℤ) * 2 ^ t) =
          2 ^ P.κ - 1 - ∑ t ∈ Finset.range P.κ,
            ((((P.dec st0.dirty (.hv ℓ i (idx l) l)).toNat.testBit t).toNat : ℕ) : ℤ) * 2 ^ t := by
        rw [← neg_sum]; rfl
      rw [hB] at hr
      simp only [Av] at hr ⊢
      refine ⟨((rip (Av P ℓ i st0 l) (Bv P ℓ i false idx st0 l) (!false) P.κ).toNat : ℤ) - 1, ?_⟩
      simp only [sg, Bool.false_eq_true, if_false, Bool.not_false, Bool.toNat_true] at hr ⊢
      push_cast at hr ⊢
      linarith
    · have hB : (∑ t ∈ Finset.range P.κ, (((Bv P ℓ i true idx st0 l t).toNat : ℕ) : ℤ) * 2 ^ t) =
          ∑ t ∈ Finset.range P.κ,
            ((((P.dec st0.dirty (.hv ℓ i (idx l) l)).toNat.testBit t).toNat : ℕ) : ℤ) * 2 ^ t := by
        rfl
      rw [hB] at hr
      simp only [Av] at hr ⊢
      refine ⟨((rip (Av P ℓ i st0 l) (Bv P ℓ i true idx st0 l) (!true) P.κ).toNat : ℤ), ?_⟩
      simp only [sg, if_true, Bool.not_true, Bool.toNat_false] at hr ⊢
      push_cast at hr ⊢
      linarith
  · rw [e95]; simp only [Nat.sub_zero]; omega
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
abbrev KA (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨ i.val = 107
theorem idx_lt (ρ : Regs) (ℓ i s : ℕ) (hm : 0 < P.C.md ℓ i) : P.C.idx ρ ℓ i s < P.C.md ℓ i := by
  unfold VC.idx
  have h0 : (0 : ℤ) < (P.C.md ℓ i : ℤ) := by exact_mod_cast hm
  have := Int.emod_lt_of_pos (P.C.rcount ρ ℓ i s) h0
  have h1 := Int.emod_nonneg (P.C.rcount ρ ℓ i s) h0.ne'
  omega
theorem mI_eq_mV (C : VC) (pos : Bool) (ℓ : ℕ) (μ : MRegs) :
    mI C (sg pos) ℓ μ = mV C (sg (!pos)) ℓ μ := by
  funext n
  cases n <;> cases pos <;> simp [mI, mV, sg] <;> split_ifs <;> ring
theorem vecIV_act (h : EHyp P) (add : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = true) (st : St) (hc : ECtx P st)
    (hN : NodeW P ℓ i st) (h78 : st.w 78 = P.lay.blk ℓ i) (hI : IdxW P (P.dec st.dirty) ℓ i st) :
    RT P.x P.W P.S (vecIV add) st (fun st' =>
      P.cong (P.dec st'.dirty) (fun n => if n.node = (ℓ, i) then
        mV P.C (sg add) ℓ (P.dec st.dirty) n else P.dec st.dirty n) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KA st st' ∧ st'.stk = st.stk)
      (3 * opCost P.W P.S + (P.κ + 1) * (c4 P + ctlCost)) := by
  obtain ⟨-, -, -, -, -, h81, -, -, -, -⟩ := hN
  have hV := vnode P h ℓ i h1 hℓ hi hv
  unfold IdxW at hI
  rw [if_pos hv] at hI
  set μ := P.dec st.dirty with hμ
  refine RT.mono (vecIV_rt P h ℓ i _ hV add (fun l => P.C.idx (toRegs P.C μ) ℓ i l) st
    (KS.of_ectx P hc) h78 h81 hI (fun l _ => idx_lt P _ ℓ i l hV.md_pos)) ?_ le_rfl
  rintro st' ⟨hout, hoth, hfr, hk', hkeep, hstk⟩
  have hkw : ∀ j : Wd, (j.val < 70 ∨ (64 ≤ j.val ∧ j.val < 84) ∨ j.val = 92 ∨ j.val = 103 ∨
      j.val = 107) → st'.w j = st.w j := by
    intro j hj; exact hkeep j (by omega) (by simp only [W4]; omega)
  refine ⟨fun n => ?_, hfr, ectx_of P h hc (fun j hj => hkw j (by omega)) hk'.bound
    (by rw [hk'.dlen, hc.dlen]), fun j hj => hkw j (by omega), hstk⟩
  by_cases hn : ∃ l, l < P.W ∧ n = .out ℓ i l
  · obtain ⟨l, hl, rfl⟩ := hn
    have hL : P.C.Live ℓ i l = true := (live_iff P ℓ i l).2 ⟨hi, by rw [lanes_vec P h ℓ i hv]; exact hl⟩
    simp only [MN.node, if_true, mV, hL, and_self, toRegs, hv, Bool.true_eq_false, false_and,
      if_false, modOf]
    exact hout l hl
  · push Not at hn
    rw [hoth n (fun l hl e => hn l hl e)]
    have : (if n.node = (ℓ, i) then mV P.C (sg add) ℓ μ n else μ n) = μ n := by
      split_ifs with hnd
      · cases n with
        | out ℓ' i' s =>
          simp only [MN.node, Prod.mk.injEq] at hnd
          obtain ⟨rfl, rfl⟩ := hnd
          have hs : ¬ s < P.W := fun hs => hn s hs rfl
          have hL : P.C.Live ℓ' i' s = false := by
            cases e : P.C.Live ℓ' i' s
            · rfl
            · rw [live_iff, lanes_vec P h ℓ' i' hv] at e; exact absurd e.2 hs
          simp [mV, hL]
        | hv _ _ _ _ => simp [mV]
        | g _ _ => simp [mV]
      · rfl
    dsimp only
    rw [this]
theorem modeq_iff (a v ex md : ℕ) (ha : a < md) (hv : v < md) (hex : ex < md) :
    (a + md - v) % md = ex ↔ a = (v + ex) % md := by
  have e1 : (a + md - v) % md = if v ≤ a then a - v else a + md - v := by
    split_ifs with h
    · rw [show a + md - v = (a - v) + md by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have e2 : (v + ex) % md = if v + ex < md then v + ex else v + ex - md := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]; split_ifs <;> omega
theorem vecIII_act (h : EHyp P) (pos : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = true) (st : St) (hc : ECtx P st)
    (hN : NodeW P ℓ i st) (h78 : st.w 78 = P.lay.blk ℓ i) (hI : IdxW P (P.dec st.dirty) ℓ i st) :
    RT P.x P.W P.S (vecIII pos) st (fun st' =>
      P.cong (P.dec st'.dirty) (fun n => if n.node = (ℓ, i) then
        mIII P.C (sg pos) ℓ (P.dec st.dirty) n else P.dec st.dirty n) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KA st st' ∧ st'.stk = st.stk)
      (2 * opCost P.W P.S + 5 * (c3 P + ctlCost)) := by
  obtain ⟨-, -, -, -, -, h81, h82, h83, h103, -⟩ := hN
  have hV := vnode P h ℓ i h1 hℓ hi hv
  have hex := (h.wf ℓ h1 hℓ i hi).2.1
  unfold IdxW at hI
  rw [if_pos hv] at hI
  set μ := P.dec st.dirty with hμ
  set idx := fun l => P.C.idx (toRegs P.C μ) ℓ i l with hidx
  refine RT.mono (vecIII_rt P h ℓ i _ hV pos idx st (KS.of_ectx P hc) h78 h81 h82 h83 h103 hex hI)
    ?_ le_rfl
  rintro st' ⟨hhl, hoth, hfr, hk', hkeep, hstk⟩
  have hkw : ∀ j : Wd, (j.val < 70 ∨ (64 ≤ j.val ∧ j.val < 84) ∨ j.val = 92 ∨ j.val = 103 ∨
      j.val = 107) → st'.w j = st.w j := by
    intro j hj; exact hkeep j (by omega) (by simp only [W3]; omega)
  refine ⟨fun n => ?_, hfr, ectx_of P h hc (fun j hj => hkw j (by omega)) hk'.bound
    (by rw [hk'.dlen, hc.dlen]), fun j hj => hkw j (by omega), hstk⟩
  dsimp only
  by_cases hn : ∃ v l, v < P.C.md ℓ i ∧ l < P.W ∧ n = .hv ℓ i v l
  · obtain ⟨v, l, hvm, hl, rfl⟩ := hn
    have hL : P.C.Live ℓ i l = true := (live_iff P ℓ i l).2 ⟨hi, by rw [lanes_vec P h ℓ i hv]; exact hl⟩
    simp only [MN.node, if_true, mIII, hL, and_self, true_and, hvm, hv, modOf, if_true]
    refine (hhl v l hvm hl).trans ?_
    have hil : idx l < P.C.md ℓ i := idx_lt P _ ℓ i l hV.md_pos
    have e : P.C.tbl ℓ i ((P.C.idx (toRegs P.C μ) ℓ i l + P.C.md ℓ i - v) % P.C.md ℓ i) =
        m3 P ℓ i idx v l := by
      unfold VC.tbl m3
      congr 1
      exact decide_eq_decide.mpr (modeq_iff _ _ _ _ hil hvm hex)
    rw [e]
    cases m3 P ℓ i idx v l <;> simp [hμ] <;> rfl
  · push Not at hn
    rw [hoth n (fun v l hvm hl e => hn v l hvm hl e)]
    have : (if n.node = (ℓ, i) then mIII P.C (sg pos) ℓ μ n else μ n) = μ n := by
      split_ifs with hnd
      · cases n with
        | out _ _ _ => simp [mIII]
        | hv ℓ' i' v s =>
          simp only [MN.node, Prod.mk.injEq] at hnd
          obtain ⟨rfl, rfl⟩ := hnd
          simp only [mIII]
          rw [if_neg]
          rintro ⟨-, hL, hvm⟩
          rw [live_iff, lanes_vec P h ℓ' i' hv] at hL
          exact hn v s hvm hL.2 rfl
        | g ℓ' i' =>
          simp only [MN.node, Prod.mk.injEq] at hnd
          obtain ⟨rfl, rfl⟩ := hnd
          simp [mIII, hv]
      · rfl
    rw [this]
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem heap_eq (ℓ i v : ℕ) :
    P.lay.heap ℓ i v = P.base + 4 * 2 ^ P.WB + (v + P.hp ℓ i) * 2 ^ P.WB := by
  show P.HB + (P.hp ℓ i + v) * 2 ^ P.WB = _
  unfold EP.HB; ring
theorem item_bnds (h : EHyp P) (ℓ i v : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (hvm : v < P.C.md ℓ i) :
    P.lay.heap ℓ i v + P.W ≤ P.len ∧ P.lay.blk ℓ i + 2 ^ P.WB + P.W ≤ P.len ∧
      P.lay.heap ℓ i v + P.W ≤ P.lay.blk ℓ i + 2 ^ P.WB := by
  obtain ⟨-, h2⟩ := heap_lt P h ℓ i v h1 hℓ hi hv hvm
  have h3 := (lay_bounds P h).2.2.2.2.2.2.2.2.2.2.2.2
  have h4 := slot_lt P h ℓ i 1 hℓ hi (slot_item_g P ℓ i hv h1)
  have h5 : P.R0 ≤ P.lay.blk ℓ i := by rw [blk_eq]; exact Nat.le_add_right _ _
  rw [slot_eq, one_mul] at h4
  have h3' : P.R0 ≤ P.len := le_trans (Nat.le_add_right _ _) h3
  refine ⟨by omega, h4, ?_⟩
  generalize 2 ^ P.WB = q at *
  omega
theorem itemIV_act (h : EHyp P) (add : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (st : St) (hc : ECtx P st)
    (hN : NodeW P ℓ i st) (h78 : st.w 78 = P.lay.blk ℓ i) (hI : IdxW P (P.dec st.dirty) ℓ i st) :
    RT P.x P.W P.S (itemIV add) st (fun st' =>
      P.cong (P.dec st'.dirty) (fun n => if n.node = (ℓ, i) then
        mV P.C (sg add) ℓ (P.dec st.dirty) n else P.dec st.dirty n) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KA st st' ∧ st'.stk = st.stk)
      (40 * opCost P.W P.S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h104⟩ := hN
  have h104 := h104 hv
  unfold IdxW at hI
  rw [if_neg (by simp [hv])] at hI
  set μ := P.dec st.dirty with hμ
  set a := P.C.idx (toRegs P.C μ) ℓ i 0 with ha
  have hmd := (h.wf ℓ h1 hℓ i hi).1
  have ham : a < P.C.md ℓ i := idx_lt P _ ℓ i 0 hmd
  obtain ⟨hb1, hb2, -⟩ := item_bnds P h ℓ i a h1 hℓ hi hv ham
  have hdl := hc.dlen
  refine RT.mono (itemIV_rt P h add st (KS.of_ectx P hc) _ (P.lay.heap ℓ i a) h78
    (by rw [heap_eq, hI, h104]) hb1 hb2) ?_ le_rfl
  rintro st' ⟨hd, hkeep, hstk, hk'⟩
  obtain ⟨hdec, hfr⟩ := item_write P h ℓ i 0 hℓ hi hv (slot_item_out P ℓ i hv) st.dirty hdl
    (vIV P.W add (rdBits st.dirty (P.lay.blk ℓ i) P.W) (rdBits st.dirty (P.lay.heap ℓ i a) P.W)
      (rdBits st.dirty (P.lay.blk ℓ i + 2 ^ P.WB) P.W))
  rw [slot_zero] at hdec hfr
  have hin : itemName ℓ i 0 = .out ℓ i 0 := by simp [itemName]
  rw [hin] at hdec
  have hkw : ∀ j : Wd, (j.val < 70 ∨ (64 ≤ j.val ∧ j.val < 84) ∨ j.val = 92 ∨ j.val = 103 ∨
      j.val = 107) → st'.w j = st.w j := by
    intro j hj
    exact hkeep j (by intro e; subst e; revert hj; decide) (by intro e; subst e; revert hj; decide)
      (by intro e; subst e; revert hj; decide) (by omega)
  refine ⟨fun n => ?_, by rw [hd]; exact hfr, ectx_of P h hc (fun j hj => hkw j (by omega))
    hk'.bound (by rw [hk'.dlen, hc.dlen]), fun j hj => hkw j (by omega), hstk⟩
  dsimp only
  rw [hd, hdec]
  by_cases hn : n = .out ℓ i 0
  · subst hn
    have hL : P.C.Live ℓ i 0 = true := (live_iff P ℓ i 0).2 ⟨hi, by rw [lanes_item P ℓ i hv]; omega⟩
    rw [Function.update_self]
    simp only [MN.node, if_true, mV, hL, and_self, toRegs, hv, true_and, ham, modOf,
      Bool.false_eq_true, if_false]
    have e0 := item_read P h ℓ i 0 hℓ hi hv (slot_item_out P ℓ i hv) st.dirty hdl
    have e1 := item_read P h ℓ i 1 hℓ hi hv (slot_item_g P ℓ i hv h1) st.dirty hdl
    have e2 := heap_read P h ℓ i a h1 hℓ hi hv ham st.dirty hdl
    rw [slot_zero] at e0
    rw [slot_eq, one_mul] at e1
    simp only [itemName, if_true, show (1 : ℕ) ≠ 0 by omega, if_false] at e0 e1
    refine (cast_mod_cong _ _).trans ((vIV_cong _ _ _ _ _).trans ?_)
    rw [e0, e1, e2, ← ha, if_pos ham]
    try (unfold Int.ModEq; congr 1; ring); ring
  · rw [Function.update_of_ne hn]
    have : (if n.node = (ℓ, i) then mV P.C (sg add) ℓ μ n else μ n) = μ n := by
      split_ifs with hnd
      · cases n with
        | out ℓ' i' s =>
          simp only [MN.node, Prod.mk.injEq] at hnd
          obtain ⟨rfl, rfl⟩ := hnd
          have hs : s ≠ 0 := fun e => hn (by rw [e])
          have hL : P.C.Live ℓ' i' s = false := by
            cases e : P.C.Live ℓ' i' s
            · rfl
            · rw [live_iff, lanes_item P ℓ' i' hv] at e; omega
          simp [mV, hL]
        | hv _ _ _ _ => simp [mV]
        | g _ _ => simp [mV]
      · rfl
    rw [this]
theorem itemIII_act (h : EHyp P) (pos : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.C.depth)
    (hi : i < P.C.size ℓ) (hv : P.C.vec ℓ i = false) (st : St) (hc : ECtx P st)
    (hN : NodeW P ℓ i st) (h78 : st.w 78 = P.lay.blk ℓ i) (hI : IdxW P (P.dec st.dirty) ℓ i st) :
    RT P.x P.W P.S (itemIII pos) st (fun st' =>
      P.cong (P.dec st'.dirty) (fun n => if n.node = (ℓ, i) then
        mIII P.C (sg pos) ℓ (P.dec st.dirty) n else P.dec st.dirty n) ∧
      P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KA st st' ∧ st'.stk = st.stk)
      (50 * opCost P.W P.S) := by
  obtain ⟨-, -, -, -, -, h81, h82, h83, h103, h104⟩ := hN
  have h104 := h104 hv
  unfold IdxW at hI
  rw [if_neg (by simp [hv])] at hI
  set μ := P.dec st.dirty with hμ
  set a := P.C.idx (toRegs P.C μ) ℓ i 0 with ha
  obtain ⟨hmd, hex, -⟩ := h.wf ℓ h1 hℓ i hi
  set vs := (a + P.C.md ℓ i - P.C.ex ℓ i) % P.C.md ℓ i with hvs
  have hvsm : vs < P.C.md ℓ i := Nat.mod_lt _ hmd
  obtain ⟨hb1, hb2, hb3⟩ := item_bnds P h ℓ i vs h1 hℓ hi hv hvsm
  have hdl := hc.dlen
  refine RT.mono (itemIII_rt P h pos st (KS.of_ectx P hc) _ a _ _ _ (P.C.pol ℓ i) h78 hI h81 h82 h83
    h103 h104 (h.md_dvdW ℓ i h1 hℓ hi) hex (P.lay.heap ℓ i vs) (by rw [heap_eq]) hb1 hb2 hb3) ?_
    le_rfl
  rintro st' ⟨hd, hkeep, hstk, hk'⟩
  set uG := vG P.W pos (rdBits st.dirty (P.lay.blk ℓ i + 2 ^ P.WB) P.W) (P.C.pol ℓ i).toNat
  set uH := vH P.W pos (P.C.pol ℓ i) (rdBits st.dirty (P.lay.heap ℓ i vs) P.W)
  have hs1 : P.lay.slot ℓ i 1 = P.lay.blk ℓ i + 2 ^ P.WB := by rw [slot_eq, one_mul]
  obtain ⟨hdec1, hfr1⟩ := item_write P h ℓ i 1 hℓ hi hv (slot_item_g P ℓ i hv h1) st.dirty hdl uG
  rw [hs1] at hdec1 hfr1
  have hin : itemName ℓ i 1 = .g ℓ i := by simp [itemName]
  rw [hin] at hdec1
  have hdl1 : (wrBits st.dirty (P.lay.blk ℓ i + 2 ^ P.WB) P.W uG).length = P.len := by
    rw [wrBits_length', hdl]
  obtain ⟨hdec2, hfr2⟩ := heap_write P h ℓ i vs h1 hℓ hi hv hvsm _ hdl1 uH
  have hkw : ∀ j : Wd, (j.val < 70 ∨ (64 ≤ j.val ∧ j.val < 84) ∨ j.val = 92 ∨ j.val = 103 ∨
      j.val = 107) → st'.w j = st.w j := by
    intro j hj
    exact hkeep j (by intro e; subst e; revert hj; decide) (by intro e; subst e; revert hj; decide)
      (by intro e; subst e; revert hj; decide) (by omega)
  refine ⟨fun n => ?_, by rw [hd]; exact frame_trans' P hfr1 hfr2,
    ectx_of P h hc (fun j hj => hkw j (by omega)) hk'.bound (by rw [hk'.dlen, hc.dlen]),
    fun j hj => hkw j (by omega), hstk⟩
  dsimp only
  rw [hd, hdec2, hdec1]
  have hL : P.C.Live ℓ i 0 = true := (live_iff P ℓ i 0).2 ⟨hi, by rw [lanes_item P ℓ i hv]; omega⟩
  by_cases hn1 : n = .hv ℓ i vs 0
  · subst hn1
    rw [Function.update_self]
    simp only [MN.node, if_true, mIII, hL, and_self, true_and, hvsm, hv, Bool.false_eq_true,
      if_false, modOf]
    rw [← ha, ← hvs, if_pos rfl]
    have e2 := heap_read P h ℓ i vs h1 hℓ hi hv hvsm st.dirty hdl
    refine (cast_mod_cong _ _).trans ((vH_cong _ _ _ _ (W_pos P h)).trans ?_)
    rw [e2]
  · rw [Function.update_of_ne hn1]
    by_cases hn2 : n = .g ℓ i
    · subst hn2
      rw [Function.update_self]
      simp only [MN.node, if_true, mIII, and_self, hi, hv, modOf, true_and]
      have e1 := item_read P h ℓ i 1 hℓ hi hv (slot_item_g P ℓ i hv h1) st.dirty hdl
      rw [hs1] at e1
      simp only [itemName, show (1 : ℕ) ≠ 0 by omega, if_false, if_true] at e1
      refine (cast_mod_cong _ _).trans ((vG_cong _ _ _ _ (W_pos P h)).trans ?_)
      rw [e1]
    · rw [Function.update_of_ne hn2]
      have : (if n.node = (ℓ, i) then mIII P.C (sg pos) ℓ μ n else μ n) = μ n := by
        split_ifs with hnd
        · cases n with
          | out _ _ _ => simp [mIII]
          | hv ℓ' i' v s =>
            simp only [MN.node, Prod.mk.injEq] at hnd
            obtain ⟨rfl, rfl⟩ := hnd
            simp only [mIII, hv, Bool.false_eq_true, if_false]
            split_ifs with c1 c2
            · exfalso
              obtain ⟨-, hL', -⟩ := c1
              rw [live_iff, lanes_item P ℓ' i' hv] at hL'
              have hs : s = 0 := by omega
              subst hs
              exact hn1 (by rw [c2])
            · rfl
            · rfl
          | g ℓ' i' =>
            simp only [MN.node, Prod.mk.injEq] at hnd
            obtain ⟨rfl, rfl⟩ := hnd
            exact absurd rfl hn2
        · rfl
      rw [this]
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace EV
namespace E1
open CatalyticSorting494.Sorting
variable (P : EP)
theorem cost_ok (o t k L c : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (hc : c ≤ k * (400 * o + 10 * t)) :
    c ≤ 1000 * k * L * (o + t) := by
  have : k * (400 * o + 10 * t) ≤ 1000 * k * (o + t) := by nlinarith
  have : 1000 * k * (o + t) ≤ 1000 * k * L * (o + t) := by
    have := Nat.mul_le_mul_left (1000 * k * (o + t)) hL
    nlinarith
  omega
theorem mnode_eq (k : Kind) (pos : Bool) (ℓ i : ℕ) (μ : MRegs) :
    mnode P.C k pos ℓ i μ = fun n => if n.node = (ℓ, i) then mstep P.C k pos ℓ μ n else μ n := rfl
theorem action_rt (h : EHyp P) (k : Kind) (pos : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ) (st : St) (hc : ECtx P st) (hN : NodeW P ℓ i st)
    (h78 : st.w 78 = P.lay.blk ℓ i) (hI : IdxW P (P.dec st.dirty) ℓ i st) :
    RT P.x P.W P.S (action k pos) st (fun st' =>
      P.cong (P.dec st'.dirty) (mnode P.C k pos ℓ i (P.dec st.dirty)) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KA st st' ∧ st'.stk = st.stk)
      (1000 * (P.κ + 1) * (Nat.log 2 P.W + 2) * P.stepC) := by
  have h79 := hN.2.2.2.1
  have hct : ctlCost ≤ opCost P.W P.S := by unfold opCost ctlCost; omega
  unfold EP.stepC
  have hk1 : 1 ≤ P.κ + 1 := by omega
  have hL : 1 ≤ Nat.log 2 P.W + 2 := by omega
  rw [mnode_eq]
  cases hv : P.C.vec ℓ i
  · 
    have e79 : st.w 79 % 2 = 0 := by rw [h79, hv]; rfl
    cases k
    · refine RT.mono (RT.iteF e79 (itemIV_act P h (!pos) ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by nlinarith))
      simp only [mstep, mI_eq_mV]; exact hs
    · refine RT.mono (RT.iteF e79 (itemIII_act P h pos ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by nlinarith))
      simp only [mstep]; exact hs
    · refine RT.mono (RT.iteF e79 (itemIV_act P h pos ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by nlinarith))
      simp only [mstep]; exact hs
  · 
    have e79 : st.w 79 % 2 = 1 := by rw [h79, hv]; rfl
    cases k
    · refine RT.mono (RT.iteT e79 (vecIV_act P h (!pos) ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by unfold c4; nlinarith))
      simp only [mstep, mI_eq_mV]; exact hs
    · refine RT.mono (RT.iteT e79 (vecIII_act P h pos ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by unfold c3; nlinarith))
      simp only [mstep]; exact hs
    · refine RT.mono (RT.iteT e79 (vecIV_act P h pos ℓ i h1 hℓ hi hv st hc hN h78 hI))
        (fun s hs => ?_) (cost_ok _ _ _ _ _ hk1 hL (by unfold c4; nlinarith))
      simp only [mstep]; exact hs
end E1
end EV
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace EV
variable (P : EP)
def KeepAct (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 84) ∨ i.val = 92 ∨ i.val = 103 ∨ i.val = 107
theorem action_spec (h : EHyp P) (k : Kind) (pos : Bool) (ℓ i : ℕ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.C.depth) (hi : i < P.C.size ℓ) :
    Spec P.x P.W P.S (action k pos)
      (fun st => ECtx P st ∧ NodeW P ℓ i st ∧ st.w 78 = P.lay.blk ℓ i ∧
        IdxW P (P.dec st.dirty) ℓ i st)
      (fun st st' => P.cong (P.dec st'.dirty) (mnode P.C k pos ℓ i (P.dec st.dirty)) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KeepAct st st' ∧ st'.stk = st.stk)
      (fun _ => 1000 * (P.κ + 1) * (Nat.log 2 P.W + 2) * P.stepC) := by
  intro st ⟨hc, hN, h78, hI⟩
  exact E1.action_rt P h k pos ℓ i h1 hℓ hi st hc hN h78 hI
def KeepInc (i : Wd) : Prop :=
  i.val < 40 ∨ (64 ≤ i.val ∧ i.val < 93) ∨ i.val = 94 ∨ i.val = 96 ∨ i.val = 99 ∨
    (102 ≤ i.val ∧ i.val < 108)
theorem incOut_spec (h : EHyp P) (pos : Bool) (i : ℕ) (hi : i < P.C.size 0)
    (hv : P.C.vec 0 i = true) :
    Spec P.x P.W P.S (incPlanes pos outPlaneAddr)
      (fun st => ECtx P st ∧ st.w 78 = P.lay.blk 0 i)
      (fun st st' => (∀ s, s < P.W → P.dec st'.dirty (.out 0 i s) ≡
          P.dec st.dirty (.out 0 i s) + sg pos * (((st.w 97).testBit s).toNat : ℤ)
            [ZMOD 2 ^ P.κ]) ∧
        (∀ n, (∀ s, s < P.W → n ≠ .out 0 i s) → P.dec st'.dirty n = P.dec st.dirty n) ∧
        P.frame st.dirty st'.dirty ∧ ECtx P st' ∧ Keep KeepInc st st' ∧ st'.stk = st.stk)
      (fun _ => 100 * (P.κ + 1) * P.stepC) := by
  exact incOut_spec' P h pos i hi hv
end EV
end CS494S
end


