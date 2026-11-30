-- Prove2me | Definitions.hex_6e.hex_7c.Def_CS494X_V1
-- name    : CS494X_V1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:20:31.012915+00:00
-- url     : https://prove2.me/theorems/6e7c7166-0fd6-50bb-97f8-fec2c8e5599a
-- title:
--   Catalytic sorting machine library, part V1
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

import Mathlib

section
set_option autoImplicit false
namespace CS494S
inductive Sel where
  | al
  | sum
  | lane (t : ℕ)
deriving DecidableEq
structure VC where
  F : ℕ
  depth : ℕ
  size : ℕ → ℕ
  vec : ℕ → ℕ → Bool
  fanin : ℕ → ℕ → ℕ
  src : ℕ → ℕ → ℕ → ℕ
  sel : ℕ → ℕ → ℕ → Sel
  md : ℕ → ℕ → ℕ
  ex : ℕ → ℕ → ℕ
  pol : ℕ → ℕ → Bool
namespace VC
variable (C : VC)
def lanes (ℓ i : ℕ) : ℕ := if C.vec ℓ i then C.F else 1
def tbl (ℓ i t : ℕ) : Bool := decide (t = C.ex ℓ i) != C.pol ℓ i
def edgeVal (srcVec : Bool) (v : ℕ → Bool) (sl : Sel) (s : ℕ) : ℕ :=
  match sl with
  | .al => if srcVec then (v s).toNat else (v 0).toNat
  | .sum => if srcVec then ∑ t ∈ Finset.range C.F, (v t).toNat else (v 0).toNat
  | .lane t => (v t).toNat
def count (v : ℕ → ℕ → Bool) (ℓ i s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (C.fanin ℓ i),
    C.edgeVal (C.vec (ℓ - 1) (C.src ℓ i k)) (v (C.src ℓ i k)) (C.sel ℓ i k) s
def valAt (iv : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0 => iv
  | ℓ + 1 => fun i s => C.tbl (ℓ + 1) i (C.count (valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i)
def WF : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ C.depth → ∀ i, i < C.size ℓ →
    0 < C.md ℓ i ∧ C.ex ℓ i < C.md ℓ i ∧
    ∀ k, k < C.fanin ℓ i → C.src ℓ i k < C.size (ℓ - 1) ∧
      match C.sel ℓ i k with
      | .al => C.vec (ℓ - 1) (C.src ℓ i k) = true → C.vec ℓ i = true
      | .sum => True
      | .lane t => C.vec (ℓ - 1) (C.src ℓ i k) = true ∧ t < C.F
end VC
inductive RN where
  | out (ℓ i s : ℕ)
  | hlp (ℓ i v s : ℕ)
deriving DecidableEq
abbrev Regs := RN → ℤ
namespace VC
variable (C : VC)
def edgeReg (ρ : Regs) (ℓ j : ℕ) (sl : Sel) (s : ℕ) : ℤ :=
  match sl with
  | .al => if C.vec (ℓ - 1) j then ρ (.out (ℓ - 1) j s) else ρ (.out (ℓ - 1) j 0)
  | .sum => if C.vec (ℓ - 1) j then ∑ t ∈ Finset.range C.F, ρ (.out (ℓ - 1) j t)
      else ρ (.out (ℓ - 1) j 0)
  | .lane t => ρ (.out (ℓ - 1) j t)
def rcount (ρ : Regs) (ℓ i s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (C.fanin ℓ i), C.edgeReg ρ ℓ (C.src ℓ i k) (C.sel ℓ i k) s
def idx (ρ : Regs) (ℓ i s : ℕ) : ℕ := (C.rcount ρ ℓ i s % (C.md ℓ i : ℤ)).toNat
def Live (ℓ i s : ℕ) : Bool := decide (i < C.size ℓ) && decide (s < C.lanes ℓ i)
def stepI (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then ρ r - σ * ρ (.hlp ℓ i (C.idx ρ ℓ i s) s) else ρ r
  | .hlp _ _ _ _ => ρ r
def stepIII (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out _ _ _ => ρ r
  | .hlp ℓ' i v s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true ∧ v < C.md ℓ i then
        ρ r + σ * (if C.tbl ℓ i ((C.idx ρ ℓ i s + C.md ℓ i - v) % C.md ℓ i) then 1 else 0)
      else ρ r
def stepV (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then ρ r + σ * ρ (.hlp ℓ i (C.idx ρ ℓ i s) s) else ρ r
  | .hlp _ _ _ _ => ρ r
def stepIn (σ : ℤ) (iv : ℕ → ℕ → Bool) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = 0 ∧ C.Live 0 i s = true then ρ r + σ * (if iv i s then 1 else 0) else ρ r
  | .hlp _ _ _ _ => ρ r
def cookA (iv : ℕ → ℕ → Bool) : ℕ → Bool → Regs → Regs
  | 0, false => C.stepIn 1 iv
  | 0, true => C.stepIn (-1) iv
  | ℓ + 1, false => fun ρ =>
      C.stepV 1 (ℓ + 1) (cookA iv ℓ true (C.stepIII 1 (ℓ + 1) (cookA iv ℓ false
        (C.stepI 1 (ℓ + 1) ρ))))
  | ℓ + 1, true => fun ρ =>
      C.stepI (-1) (ℓ + 1) (cookA iv ℓ true (C.stepIII (-1) (ℓ + 1) (cookA iv ℓ false
        (C.stepV (-1) (ℓ + 1) ρ))))
def RN.lvl : RN → ℕ
  | .out ℓ _ _ => ℓ
  | .hlp ℓ _ _ _ => ℓ
variable {C}
theorem stepI_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepI σ L ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepI, h]
  | hlp => rfl
theorem stepV_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepV σ L ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepV, h]
  | hlp => rfl
theorem stepIII_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepIII σ L ρ r = ρ r := by
  cases r with
  | out => rfl
  | hlp ℓ' i v s => simp only [RN.lvl] at h; simp [stepIII, h]
theorem stepIn_frame (σ : ℤ) (iv : ℕ → ℕ → Bool) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ 0) :
    C.stepIn σ iv ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepIn, h]
  | hlp => rfl
theorem rcount_congr {ρ ρ' : Regs} (L i s : ℕ)
    (h : ∀ j t, ρ (.out (L - 1) j t) = ρ' (.out (L - 1) j t)) :
    C.rcount ρ L i s = C.rcount ρ' L i s := by
  unfold rcount
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold edgeReg
  split <;> simp only [h]
theorem idx_congr {ρ ρ' : Regs} (L i s : ℕ)
    (h : ∀ j t, ρ (.out (L - 1) j t) = ρ' (.out (L - 1) j t)) :
    C.idx ρ L i s = C.idx ρ' L i s := by
  unfold idx; rw [rcount_congr L i s h]
def Agree (M : ℕ) (ρ ρ' : Regs) : Prop := ∀ r, RN.lvl r ≤ M → ρ r = ρ' r
theorem idx_agree {M L : ℕ} (hL : L ≤ M) {ρ ρ' : Regs} (h : Agree M ρ ρ') (i s : ℕ) :
    C.idx ρ L i s = C.idx ρ' L i s :=
  idx_congr L i s (fun j t => h (.out (L - 1) j t) (by simp [RN.lvl]; omega))
theorem stepI_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepI σ L ρ) (C.stepI σ L ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s =>
    simp only [stepI]
    rw [idx_agree hL h, h (.out ℓ' i s) hr, h (.hlp L i _ s) (by simp [RN.lvl]; omega)]
theorem stepV_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepV σ L ρ) (C.stepV σ L ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s =>
    simp only [stepV]
    rw [idx_agree hL h, h (.out ℓ' i s) hr, h (.hlp L i _ s) (by simp [RN.lvl]; omega)]
theorem stepIII_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepIII σ L ρ) (C.stepIII σ L ρ') := by
  intro r hr
  cases r with
  | out => exact h _ hr
  | hlp ℓ' i v s =>
    simp only [stepIII]
    rw [idx_agree hL h, h (.hlp ℓ' i v s) hr]
theorem stepIn_local {M : ℕ} (σ : ℤ) (iv : ℕ → ℕ → Bool) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepIn σ iv ρ) (C.stepIn σ iv ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s => simp only [stepIn]; rw [h (.out ℓ' i s) hr]
theorem cookA_local (iv : ℕ → ℕ → Bool) : ∀ (ℓ : ℕ) (b : Bool) (M : ℕ), ℓ ≤ M →
    ∀ ρ ρ' : Regs, Agree M ρ ρ' → Agree M (C.cookA iv ℓ b ρ) (C.cookA iv ℓ b ρ') := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b M _ ρ ρ' h
    cases b <;> exact stepIn_local _ iv h
  | succ ℓ ih =>
    intro b M hM ρ ρ' h
    cases b
    · simp only [cookA]
      exact stepV_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepI_local hM _ h))))
    · simp only [cookA]
      exact stepI_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepV_local hM _ h))))
theorem stepI_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepI σ' L (C.stepI σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    have hg : C.idx (C.stepI σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => stepI_frame σ L ρ _ (by simp [RN.lvl]; omega))
    simp only [stepI, hg]
    split_ifs <;> ring
theorem stepV_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepV σ' L (C.stepV σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    have hg : C.idx (C.stepV σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => stepV_frame σ L ρ _ (by simp [RN.lvl]; omega))
    simp only [stepV, hg]
    split_ifs <;> ring
theorem stepIII_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepIII σ' L (C.stepIII σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | out => rfl
  | hlp ℓ' i v s =>
    have hg : C.idx (C.stepIII σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => rfl)
    simp only [stepIII, hg]
    split_ifs <;> ring
theorem stepIn_cancel (iv : ℕ → ℕ → Bool) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepIn σ' iv (C.stepIn σ iv ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    simp only [stepIn]
    split_ifs <;> ring
variable (C)
theorem cookA_inv (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (ρ : Regs) :
    C.cookA iv ℓ true (C.cookA iv ℓ false ρ) = ρ ∧ C.cookA iv ℓ false (C.cookA iv ℓ true ρ) = ρ := by
  induction ℓ generalizing ρ with
  | zero =>
    exact ⟨stepIn_cancel iv (by norm_num) ρ, stepIn_cancel iv (by norm_num) ρ⟩
  | succ ℓ ih =>
    constructor
    · simp only [cookA]
      rw [stepV_cancel (by omega) (by norm_num), (ih _).2, stepIII_cancel (by omega) (by norm_num),
        (ih _).1, stepI_cancel (by omega) (by norm_num)]
    · simp only [cookA]
      rw [stepI_cancel (by omega) (by norm_num), (ih _).2, stepIII_cancel (by omega) (by norm_num),
        (ih _).1, stepV_cancel (by omega) (by norm_num)]
theorem cookA_above (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (dir : Bool) (ρ : Regs) (r : RN)
    (hr : ℓ < RN.lvl r) : C.cookA iv ℓ dir ρ r = ρ r := by
  induction ℓ generalizing dir ρ with
  | zero => cases dir <;> exact stepIn_frame _ iv ρ r (by omega)
  | succ ℓ ih =>
    cases dir
    · simp only [cookA]
      rw [stepV_frame _ _ _ _ (by omega), ih _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ (by omega), stepI_frame _ _ _ _ (by omega)]
    · simp only [cookA]
      rw [stepI_frame _ _ _ _ (by omega), ih _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ (by omega), stepV_frame _ _ _ _ (by omega)]
theorem cookA_below (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (dir : Bool) (ρ : Regs) (r : RN)
    (hr : RN.lvl r < ℓ) : C.cookA iv ℓ dir ρ r = ρ r := by
  cases ℓ with
  | zero => omega
  | succ ℓ =>
    have hIII : ∀ (σ : ℤ) (X : Regs), Agree ℓ (C.stepIII σ (ℓ + 1) X) X :=
      fun σ X r' hr' => stepIII_frame _ _ _ _ (by omega)
    cases dir
    · simp only [cookA]
      rw [stepV_frame _ _ _ _ (by omega)]
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _ (hIII 1 (C.cookA iv ℓ false (C.stepI 1 (ℓ + 1) ρ)))
      rw [this r (by omega), (cookA_inv C iv ℓ _).1, stepI_frame _ _ _ _ (by omega)]
    · simp only [cookA]
      rw [stepI_frame _ _ _ _ (by omega)]
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _
        (hIII (-1) (C.cookA iv ℓ false (C.stepV (-1) (ℓ + 1) ρ)))
      rw [this r (by omega), (cookA_inv C iv ℓ _).1, stepV_frame _ _ _ _ (by omega)]
theorem idx_shift (R c : ℤ) (m : ℕ) (hm : 0 < m) (hc : 0 ≤ c) :
    ((((R + c) % (m : ℤ)).toNat + m - (R % (m : ℤ)).toNat) % m) = (c.toNat % m) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg R hm'.ne'
  have h2 := Int.emod_lt_of_pos R hm'
  have h3 := Int.emod_nonneg (R + c) hm'.ne'
  have h4 := Int.emod_lt_of_pos (R + c) hm'
  have e1 := Int.emod_def R m
  have e2 := Int.emod_def (R + c) m
  apply Int.natCast_inj.mp
  have hle : (R % (m : ℤ)).toNat ≤ ((R + c) % (m : ℤ)).toNat + m := by omega
  rw [Int.natCast_mod, Int.natCast_mod, Nat.cast_sub hle, Nat.cast_add,
    Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg hc]
  have : (R + c) % m + m - R % m = c + m * (R / m - (R + c) / m + 1) := by linarith
  rw [this, Int.add_mul_emod_self_left]
theorem edgeReg_shift (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ i k s : ℕ) (hℓ : ℓ + 1 ≤ C.depth)
    (hi : i < C.size (ℓ + 1)) (hk : k < C.fanin (ℓ + 1) i) (hs : s < C.lanes (ℓ + 1) i)
    (ρ ρ' : Regs)
    (h : ∀ j t, ρ' (.out ℓ j t) =
      ρ (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0)) :
    C.edgeReg ρ' (ℓ + 1) (C.src (ℓ + 1) i k) (C.sel (ℓ + 1) i k) s =
      C.edgeReg ρ (ℓ + 1) (C.src (ℓ + 1) i k) (C.sel (ℓ + 1) i k) s +
        (C.edgeVal (C.vec ℓ (C.src (ℓ + 1) i k)) (C.valAt iv ℓ (C.src (ℓ + 1) i k))
          (C.sel (ℓ + 1) i k) s : ℤ) := by
  obtain ⟨-, -, hW⟩ := hC (ℓ + 1) (by omega) hℓ i hi
  obtain ⟨hj, hsel⟩ := hW k hk
  simp only [Nat.add_sub_cancel] at hj hsel
  set j := C.src (ℓ + 1) i k
  have hb : ∀ b : Bool, ((b.toNat : ℕ) : ℤ) = if b then 1 else 0 := by intro b; cases b <;> rfl
  have hlive : ∀ t, t < C.lanes ℓ j → C.Live ℓ j t = true := by
    intro t ht; simp [Live, hj, ht]
  unfold edgeReg edgeVal
  simp only [Nat.add_sub_cancel]
  revert hsel
  cases C.sel (ℓ + 1) i k with
  | al =>
    intro hsel
    by_cases hv : C.vec ℓ j = true
    · have hvi := hsel hv
      have hs' : s < C.lanes ℓ j := by simp [lanes, hvi] at hs; simp [lanes, hv, hs]
      simp only [hv, if_true, h, hlive s hs', Bool.true_and, hb]
    · have h0 : 0 < C.lanes ℓ j := by simp [lanes, hv]
      simp only [hv, Bool.false_eq_true, if_false, h, hlive 0 h0, Bool.true_and, hb]
  | sum =>
    intro _
    by_cases hv : C.vec ℓ j = true
    · simp only [hv, if_true, h, Finset.sum_add_distrib]
      push_cast
      congr 1
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      rw [hlive t (by simp [lanes, hv, ht]), Bool.true_and, hb]
    · have h0 : 0 < C.lanes ℓ j := by simp [lanes, hv]
      simp only [hv, Bool.false_eq_true, if_false, h, hlive 0 h0, Bool.true_and, hb]
  | lane t =>
    intro hsel
    have ht : t < C.lanes ℓ j := by simp [lanes, hsel.1, hsel.2]
    simp only [h, hlive t ht, Bool.true_and, hb]
theorem rcount_shift (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ i s : ℕ) (hℓ : ℓ + 1 ≤ C.depth)
    (hi : i < C.size (ℓ + 1)) (hs : s < C.lanes (ℓ + 1) i) (ρ ρ' : Regs)
    (h : ∀ j t, ρ' (.out ℓ j t) =
      ρ (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0)) :
    C.rcount ρ' (ℓ + 1) i s = C.rcount ρ (ℓ + 1) i s + (C.count (C.valAt iv ℓ) (ℓ + 1) i s : ℤ) := by
  unfold rcount count
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [edgeReg_shift C hC iv ℓ i k s hℓ hi hk hs ρ ρ' h]
theorem cookA_out (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (ρ : Regs)
    (i s : ℕ) :
    C.cookA iv ℓ false ρ (.out ℓ i s) =
      ρ (.out ℓ i s) + (if C.Live ℓ i s && C.valAt iv ℓ i s then 1 else 0) := by
  induction ℓ generalizing ρ i s with
  | zero =>
    simp only [cookA, stepIn, valAt]
    by_cases hL : C.Live 0 i s = true
    · simp [hL]
    · simp [hL]
  | succ ℓ ih =>
    simp only [cookA]
    set ρ1 := C.stepI 1 (ℓ + 1) ρ
    set ρ2 := C.cookA iv ℓ false ρ1
    set ρ3 := C.stepIII 1 (ℓ + 1) ρ2
    set ρ4 := C.cookA iv ℓ true ρ3
    have h2 : ∀ j t, ρ2 (.out ℓ j t) =
        ρ1 (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0) :=
      fun j t => ih (by omega) ρ1 j t
    have hA : Agree ℓ ρ3 ρ2 := fun r hr => stepIII_frame _ _ _ _ (by omega)
    have h4 : ∀ j t, ρ4 (.out ℓ j t) = ρ (.out ℓ j t) := by
      intro j t
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _ hA (.out ℓ j t) (by simp [RN.lvl])
      show C.cookA iv ℓ true ρ3 (.out ℓ j t) = _
      rw [this, (cookA_inv C iv ℓ ρ1).1]
      exact stepI_frame _ _ _ _ (by simp [RN.lvl])
    have hidx4 : C.idx ρ4 (ℓ + 1) i s = C.idx ρ (ℓ + 1) i s :=
      idx_congr _ i s (fun j t => by simpa using h4 j t)
    have hidx1 : C.idx ρ1 (ℓ + 1) i s = C.idx ρ (ℓ + 1) i s :=
      idx_congr _ i s (fun j t => stepI_frame _ _ _ _ (by simp [RN.lvl]))
    have hout4 : ρ4 (.out (ℓ + 1) i s) = ρ1 (.out (ℓ + 1) i s) := by
      change C.cookA iv ℓ true ρ3 _ = _
      rw [cookA_above C iv ℓ true ρ3 _ (by simp [RN.lvl])]
      exact cookA_above C iv ℓ false ρ1 _ (by simp [RN.lvl])
    have hhlp4 : ∀ v, ρ4 (.hlp (ℓ + 1) i v s) = ρ3 (.hlp (ℓ + 1) i v s) :=
      fun v => cookA_above C iv ℓ true ρ3 _ (by simp [RN.lvl])
    have hhlp2 : ∀ v, ρ2 (.hlp (ℓ + 1) i v s) = ρ (.hlp (ℓ + 1) i v s) :=
      fun v => cookA_above C iv ℓ false ρ1 _ (by simp [RN.lvl])
    simp only [stepV]
    by_cases hL : C.Live (ℓ + 1) i s = true
    · simp only [true_and, hL, if_true, Bool.true_and]
      rw [hout4, hidx4, hhlp4]
      have hi : i < C.size (ℓ + 1) := by simp [Live] at hL; exact hL.1
      have hs : s < C.lanes (ℓ + 1) i := by simp [Live] at hL; exact hL.2
      obtain ⟨hmd, -, -⟩ := hC (ℓ + 1) (by omega) hℓ i hi
      have hlt : C.idx ρ (ℓ + 1) i s < C.md (ℓ + 1) i := by
        unfold idx
        have hm' : (0 : ℤ) < C.md (ℓ + 1) i := by exact_mod_cast hmd
        have := Int.emod_lt_of_pos (C.rcount ρ (ℓ + 1) i s) hm'
        have := Int.emod_nonneg (C.rcount ρ (ℓ + 1) i s) hm'.ne'
        omega
      simp only [ρ3, stepIII, true_and, hL, hlt, if_true, and_self]
      rw [hhlp2]
      simp only [ρ1, stepI, true_and, hL, and_self, if_true]
      try rw [hidx1]
      have hr2 := rcount_shift C hC iv ℓ i s hℓ hi hs ρ1 ρ2 h2
      have hr1 : C.rcount ρ1 (ℓ + 1) i s = C.rcount ρ (ℓ + 1) i s :=
        rcount_congr _ i s (fun j t => stepI_frame _ _ _ _ (by simp [RN.lvl]))
      have hshift : (C.idx ρ2 (ℓ + 1) i s + C.md (ℓ + 1) i - C.idx ρ (ℓ + 1) i s) % C.md (ℓ + 1) i =
          C.count (C.valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i := by
        unfold idx
        rw [hr2, hr1, idx_shift _ _ _ hmd (by positivity)]
        simp
      rw [hshift]
      simp only [valAt]
      by_cases hv : C.tbl (ℓ + 1) i (C.count (C.valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i) = true
      · simp only [hv, Bool.true_and, if_true]; ring
      · simp only [hv, Bool.false_eq_true, Bool.true_and, if_false]; simp
    · have hL' : C.Live (ℓ + 1) i s = false := by simpa using hL
      simp only [hL', Bool.false_eq_true, and_false, if_false, Bool.false_and]
      rw [hout4]
      simp only [ρ1, stepI, hL', Bool.false_eq_true, and_false, if_false]
      ring
end VC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.Cmp
def cnt (n : ℕ) (f : ℕ → Bool) : ℕ := ((Finset.range n).filter (fun i => f i = true)).card
def bor (n : ℕ) (f : ℕ → Bool) : Bool := decide (0 < cnt n f)
def bxs (n : ℕ) (f : ℕ → Bool) : Bool := decide (cnt n f % 2 = 1)
def snor (n j : ℕ) (f : ℕ → Bool) : Bool := decide (cnt n (fun i => decide (j < i) && f i) = 0)
section
variable (F Q x y : ℕ)
def bit (v w s : ℕ) : Bool := v.testBit (w * F + s)
def dd (w s : ℕ) : Bool := bit F x w s != bit F y w s
def DD (w : ℕ) : Bool := bor F (dd F x y w)
def SG (γ : ℕ) : Bool := bor Q (fun q => DD F x y (γ * Q + q))
def NG (γ : ℕ) : Bool := snor Q γ (SG F Q x y)
def U (γ : ℕ) : Bool := SG F Q x y γ && NG F Q x y γ
def A (γ q : ℕ) : Bool := U F Q x y γ && DD F x y (γ * Q + q)
def AX (γ q s : ℕ) : Bool := U F Q x y γ && bit F x (γ * Q + q) s
def AD (γ q s : ℕ) : Bool := U F Q x y γ && dd F x y (γ * Q + q) s
def Z (q : ℕ) : Bool := bxs Q (fun γ => A F Q x y γ q)
def XS (q s : ℕ) : Bool := bxs Q (fun γ => AX F Q x y γ q s)
def DS (q s : ℕ) : Bool := bxs Q (fun γ => AD F Q x y γ q s)
def NZ (q : ℕ) : Bool := snor Q q (Z F Q x y)
def V (q : ℕ) : Bool := Z F Q x y q && NZ F Q x y q
def BX (q s : ℕ) : Bool := V F Q x y q && XS F Q x y q s
def BD (q s : ℕ) : Bool := V F Q x y q && DS F Q x y q s
def XB (s : ℕ) : Bool := bxs Q (fun q => BX F Q x y q s)
def DB (s : ℕ) : Bool := bxs Q (fun q => BD F Q x y q s)
def ND (s : ℕ) : Bool := snor F s (DB F Q x y)
def T (s : ℕ) : Bool := DB F Q x y s && ND F Q x y s
def E (s : ℕ) : Bool := T F Q x y s && XB F Q x y s
def cmpOut : Bool := bxs F (E F Q x y)
end
theorem cnt_eq_zero (n : ℕ) (f : ℕ → Bool) : cnt n f = 0 ↔ ∀ i < n, f i = false := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
theorem bor_iff (n : ℕ) (f : ℕ → Bool) : bor n f = true ↔ ∃ i < n, f i = true := by
  unfold bor
  rw [decide_eq_true_iff, Nat.pos_iff_ne_zero, Ne, cnt_eq_zero]
  push Not
  simp
theorem snor_iff (n j : ℕ) (f : ℕ → Bool) :
    snor n j f = true ↔ ∀ i, j < i → i < n → f i = false := by
  unfold snor
  rw [decide_eq_true_iff, cnt_eq_zero]
  constructor
  · intro h i hj hi
    have := h i hi
    simpa [hj] using this
  · intro h i hi
    by_cases hj : j < i
    · simp [hj, h i hj hi]
    · simp [hj]
theorem bxs_false (n : ℕ) (f : ℕ → Bool) (h : ∀ i < n, f i = false) : bxs n f = false := by
  unfold bxs
  rw [(cnt_eq_zero n f).2 h]
  rfl
theorem bxs_single (n i0 : ℕ) (f : ℕ → Bool) (hi0 : i0 < n) (h : ∀ i < n, i ≠ i0 → f i = false) :
    bxs n f = f i0 := by
  unfold bxs cnt
  have hs : (Finset.range n).filter (fun i => f i = true) =
      if f i0 = true then {i0} else ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs with hf
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hfi⟩
        by_contra hne
        rw [h i hi hne] at hfi
        exact absurd hfi (by simp)
      · rintro rfl; exact ⟨hi0, hf⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hi hfi
      by_cases hne : i = i0
      · subst hne; exact hf hfi
      · rw [h i hi hne] at hfi; exact absurd hfi (by simp)
  rw [hs]
  cases hf : f i0 <;> simp
theorem bxs_sel (n i0 : ℕ) (u h : ℕ → Bool) (hi0 : i0 < n) (hu : ∀ i < n, u i = decide (i = i0)) :
    bxs n (fun i => u i && h i) = h i0 := by
  rw [bxs_single n i0 _ hi0]
  · simp [hu i0 hi0]
  · intro i hi hne
    simp [hu i hi, hne]
theorem lex_lt (F Q γ q s γ' q' s' : ℕ) (hq : q < Q) (hs : s < F)
    (h : γ < γ' ∨ (γ = γ' ∧ q < q') ∨ (γ = γ' ∧ q = q' ∧ s < s')) :
    (γ * Q + q) * F + s < (γ' * Q + q') * F + s' := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have h1 : (γ * Q + q) * F + s < (γ * Q + q + 1) * F := by nlinarith
    have h2 : (γ * Q + q + 1) * F ≤ (γ' * Q + q') * F := by
      apply Nat.mul_le_mul_right
      nlinarith
    omega
  · have h1 : (γ * Q + q) * F + s < (γ * Q + q + 1) * F := by nlinarith
    have h2 : (γ * Q + q + 1) * F ≤ (γ * Q + q') * F := by
      apply Nat.mul_le_mul_right; omega
    omega
  · omega
theorem exists_top (N x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hne : x ≠ y) :
    ∃ p, p < N ∧ (x.testBit p != y.testBit p) = true ∧
      ∀ j, p < j → (x.testBit j != y.testBit j) = false := by
  classical
  let P : ℕ → Prop := fun j => (x.testBit j != y.testBit j) = true
  have hex : ∃ j, P j := by
    by_contra hc
    push Not at hc
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    have := hc j
    simp only [P] at this
    cases hxj : x.testBit j <;> cases hyj : y.testBit j <;> simp_all
  have hbig : ∀ j, N ≤ j → ¬ P j := by
    intro j hj
    simp only [P, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hj))]
    simp
  obtain ⟨j0, hj0⟩ := hex
  have hj0N : j0 ≤ N := by
    by_contra h; exact hbig j0 (by omega) hj0
  refine ⟨Nat.findGreatest P N, ?_, Nat.findGreatest_spec hj0N hj0, ?_⟩
  · have hs := Nat.findGreatest_spec hj0N hj0
    have hle := Nat.findGreatest_le (P := P) N
    rcases Nat.lt_or_ge (Nat.findGreatest P N) N with h | h
    · exact h
    · exact absurd hs (hbig _ h)
  · intro j hj
    by_cases hjN : j ≤ N
    · have := Nat.findGreatest_is_greatest hj hjN
      simpa [P] using this
    · have := hbig j (by omega)
      simpa [P] using this
theorem dd_eq (F x y w s : ℕ) : dd F x y w s = (x.testBit (w * F + s) != y.testBit (w * F + s)) := rfl
theorem cmpOut_eq_same (F Q x : ℕ) : cmpOut F Q x x = false := by
  have hDS : ∀ q s, DS F Q x x q s = false := by
    intro q s; unfold DS; apply bxs_false; intro i _; simp [AD, dd]
  have hDB : ∀ s, DB F Q x x s = false := by
    intro s; unfold DB; apply bxs_false; intro i _; simp [BD, hDS]
  unfold cmpOut; apply bxs_false; intro i _; simp [E, T, hDB]
theorem cmpOut_eq_top (F Q x y γ0 q0 s0 : ℕ) (hq0 : q0 < Q) (hs0 : s0 < F) (hγ0 : γ0 < Q)
    (hp : (x.testBit ((γ0 * Q + q0) * F + s0) != y.testBit ((γ0 * Q + q0) * F + s0)) = true)
    (htop : ∀ j, (γ0 * Q + q0) * F + s0 < j → (x.testBit j != y.testBit j) = false) :
    cmpOut F Q x y = x.testBit ((γ0 * Q + q0) * F + s0) := by
  have hab : ∀ γ q s, q < Q → s < F →
      (γ0 < γ ∨ (γ0 = γ ∧ q0 < q) ∨ (γ0 = γ ∧ q0 = q ∧ s0 < s)) → dd F x y (γ * Q + q) s = false := by
    intro γ q s hq hs h
    rw [dd_eq]; exact htop _ (lex_lt F Q γ0 q0 s0 γ q s hq0 hs0 h)
  have hSG : ∀ γ, SG F Q x y γ = true ↔ ∃ q < Q, ∃ s < F, dd F x y (γ * Q + q) s = true := by
    intro γ; unfold SG DD; rw [bor_iff]; simp only [bor_iff]
  have hSG0 : SG F Q x y γ0 = true := (hSG γ0).2 ⟨q0, hq0, s0, hs0, hp⟩
  have hSGa : ∀ γ, γ0 < γ → SG F Q x y γ = false := by
    intro γ hγ
    by_contra hc
    rw [Bool.not_eq_false, hSG] at hc
    obtain ⟨q, hq, s, hs, h⟩ := hc
    rw [hab γ q s hq hs (Or.inl hγ)] at h; exact absurd h (by simp)
  have hU : ∀ γ < Q, U F Q x y γ = decide (γ = γ0) := by
    intro γ hγ
    unfold U NG
    rcases lt_trichotomy γ γ0 with h | rfl | h
    · have : snor Q γ (SG F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        rw [hc γ0 h hγ0] at hSG0; exact absurd hSG0 (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor Q γ (SG F Q x y) = true := by
        rw [snor_iff]; intro i hi _; exact hSGa i hi
      simp [this, hSG0]
    · simp [hSGa γ h, Nat.ne_of_gt h]
  have hZ : ∀ q, Z F Q x y q = DD F x y (γ0 * Q + q) := by
    intro q; unfold Z A; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hXS : ∀ q s, XS F Q x y q s = bit F x (γ0 * Q + q) s := by
    intro q s; unfold XS AX; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hDS : ∀ q s, DS F Q x y q s = dd F x y (γ0 * Q + q) s := by
    intro q s; unfold DS AD; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hZ0 : Z F Q x y q0 = true := by
    rw [hZ]; unfold DD; rw [bor_iff]; exact ⟨s0, hs0, hp⟩
  have hZa : ∀ q, q0 < q → q < Q → Z F Q x y q = false := by
    intro q hq hqQ
    by_contra hc
    rw [Bool.not_eq_false, hZ] at hc; unfold DD at hc; rw [bor_iff] at hc
    obtain ⟨s, hs, h⟩ := hc
    rw [hab γ0 q s hqQ hs (Or.inr (Or.inl ⟨rfl, hq⟩))] at h; exact absurd h (by simp)
  have hV : ∀ q < Q, V F Q x y q = decide (q = q0) := by
    intro q hq
    unfold V NZ
    rcases lt_trichotomy q q0 with h | rfl | h
    · have : snor Q q (Z F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        rw [hc q0 h hq0] at hZ0; exact absurd hZ0 (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor Q q (Z F Q x y) = true := by
        rw [snor_iff]; intro i hi hiQ; exact hZa i hi hiQ
      simp [this, hZ0]
    · simp [hZa q h hq, Nat.ne_of_gt h]
  have hXB : ∀ s, XB F Q x y s = bit F x (γ0 * Q + q0) s := by
    intro s; unfold XB BX
    rw [bxs_sel Q q0 _ (fun q => XS F Q x y q s) hq0 hV, hXS]
  have hDB : ∀ s, DB F Q x y s = dd F x y (γ0 * Q + q0) s := by
    intro s; unfold DB BD
    rw [bxs_sel Q q0 _ (fun q => DS F Q x y q s) hq0 hV, hDS]
  have hT : ∀ s < F, T F Q x y s = decide (s = s0) := by
    intro s hs
    unfold T ND
    rcases lt_trichotomy s s0 with h | rfl | h
    · have : snor F s (DB F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        have := hc s0 h hs0
        rw [hDB, dd_eq] at this; rw [this] at hp; exact absurd hp (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor F s (DB F Q x y) = true := by
        rw [snor_iff]; intro i hi hiF; rw [hDB]
        exact hab γ0 q0 i hq0 hiF (Or.inr (Or.inr ⟨rfl, rfl, hi⟩))
      have h2 : DB F Q x y s = true := by rw [hDB]; exact hp
      simp [this, h2]
    · simp [hDB, hab γ0 q0 s hq0 hs (Or.inr (Or.inr ⟨rfl, rfl, h⟩)), Nat.ne_of_gt h]
  unfold cmpOut E
  rw [bxs_sel F s0 _ _ hs0 hT, hXB]
  rfl
theorem cmpOut_eq (F Q x y : ℕ) (hF : 0 < F) (hQ : 0 < Q) (hx : x < 2 ^ (Q * Q * F))
    (hy : y < 2 ^ (Q * Q * F)) : cmpOut F Q x y = decide (y < x) := by
  by_cases hxy : x = y
  · subst hxy; simp [cmpOut_eq_same]
  obtain ⟨p, hpN, hp, htop⟩ := exists_top _ x y hx hy hxy
  have hpd : p = ((p / F / Q) * Q + p / F % Q) * F + p % F := by
    rw [Nat.div_add_mod' (p / F) Q, Nat.div_add_mod' p F]
  have hγ : p / F / Q < Q := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc p < Q * Q * F := hpN
      _ = Q * (F * Q) := by ring
  rw [hpd] at hp htop
  rw [cmpOut_eq_top F Q x y _ _ _ (Nat.mod_lt _ hQ) (Nat.mod_lt _ hF) hγ hp htop, ← hpd]
  rw [← hpd] at hp htop
  cases hxp : x.testBit p <;> cases hyp : y.testBit p <;> simp [hxp, hyp] at hp ⊢
  · 
    have : x < y := Nat.lt_of_testBit p hxp hyp (fun j hj => by
      have := htop j hj; revert this; cases x.testBit j <;> cases y.testBit j <;> simp)
    omega
  · exact Nat.lt_of_testBit p hyp hxp (fun j hj => by
      have := htop j hj; revert this; cases x.testBit j <;> cases y.testBit j <;> simp)
theorem cnt_succ (n : ℕ) (f : ℕ → Bool) : cnt (n + 1) f = cnt n f + (if f n then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl
theorem cnt_ofFn (g : ℕ) (k : ℕ → ℕ) (p : ℕ → Bool) :
    cnt g (fun b => p (k b)) = (List.ofFn (fun b : Fin g => k b)).countP p := by
  induction g with
  | zero => simp [cnt]
  | succ g ih =>
    rw [cnt_succ, ih, List.ofFn_succ', List.concat_eq_append, List.countP_append]
    simp
theorem countP_lt_getElem (l : List ℕ) (hl : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) :
    l.countP (fun b => decide (b < l[i])) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.countP_cons, lt_self_iff_false, decide_false]
      rw [List.countP_eq_zero.2]
      · simp
      · intro b hb; have := hl.1 b hb; simp; omega
    · have hi' : i < t.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.countP_cons]
      have hlt : a < t[i] := hl.1 _ (List.getElem_mem _)
      rw [ih hl.2 i hi']
      simp [hlt]
theorem rank_lt (g : ℕ) (k : ℕ → ℕ) (a b : ℕ) (hb : b < g) (h : k b < k a) :
    cnt g (fun c => decide (k c < k b)) < cnt g (fun c => decide (k c < k a)) := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, ?_, ?_⟩
    · simp [hb, h]
    · simp
  · intro c; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    intro hc; exact ⟨hc.1, lt_trans hc.2 h⟩
def selBit (g : ℕ) (k : ℕ → ℕ) (q t : ℕ) : Bool :=
  bxs g (fun a => decide (cnt g (fun b => decide (k b < k a)) = q) && (k a).testBit t)
theorem selBit_eq (g : ℕ) (k : ℕ → ℕ) (hk : ∀ a b, a < g → b < g → k a = k b → a = b)
    (q t : ℕ) (hq : q < g) :
    selBit g k q t =
      (((List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·)).getD q 0).testBit t := by
  set l := (List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·) with hl
  have hperm : l.Perm (List.ofFn (fun a : Fin g => k a)) := List.perm_insertionSort _ _
  have hlen : l.length = g := by rw [hperm.length_eq]; simp
  have hnd : (List.ofFn (fun a : Fin g => k a)).Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab; exact Fin.ext (hk a b a.2 b.2 hab)
  have hpw : l.Pairwise (· < ·) := by
    have h1 : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    have h2 : l.Pairwise (· ≠ ·) := hperm.nodup_iff.2 hnd
    exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hql : q < l.length := by omega
  have hmem : l[q] ∈ List.ofFn (fun a : Fin g => k a) := hperm.subset (List.getElem_mem hql)
  rw [List.mem_ofFn] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hrank : cnt g (fun c => decide (k c < k a)) = q := by
    rw [cnt_ofFn g k (fun v => decide (v < k a)), ← hperm.countP_eq, ha]
    exact countP_lt_getElem l hpw q hql
  have huniq : ∀ b < g, cnt g (fun c => decide (k c < k b)) = q → b = a := by
    intro b hb hbq
    rcases lt_trichotomy (k b) (k a) with h | h | h
    · have := rank_lt g k a b hb h; omega
    · exact hk b a hb a.2 h
    · have := rank_lt g k b a a.2 h; omega
  unfold selBit
  rw [bxs_sel g a _ (fun a' => (k a').testBit t) a.2]
  · rw [List.getD_eq_getElem _ _ hql, ← ha]
  · intro b hb
    by_cases hba : b = a
    · subst hba; simp [hrank]
    · have : cnt g (fun c => decide (k c < k b)) ≠ q := fun h => hba (huniq b hb h)
      simp [this, hba]
end CS494S.Cmp
end


