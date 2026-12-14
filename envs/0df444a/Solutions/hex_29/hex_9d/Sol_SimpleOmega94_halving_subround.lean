-- Prove2me | solution 1 for SimpleOmega94.halving_subround
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:12:29.088949+00:00
-- url     : https://prove2.me/submissions/99703eba-5b97-4702-8458-b2e239486eae

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_5e.hex_fc.Thm_SimpleOmega94_halving_subround_prep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingSubround

/-! ## Section 1: Pure Finite-Multigraph Algebra (Over Any Field `K`) -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private def natToBits {n : ℕ} (m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

private def E_perm : Fin 8 → Fin 6 × Fin 6 :=
  ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]

private def siteArityOf {numGad : ℕ} (b_gad : ℕ) (bundles : Fin numGad → Fin 8 → ℕ)
    (z : ℕ) (γ : Fin numGad) (v : Fin 6) : ℕ :=
  (if v.1 < 4 then b_gad * z else 0) +
    ((if (E_perm 0).1 = v ∨ (E_perm 0).2 = v then bundles γ 0 * z else 0) +
     ((if (E_perm 1).1 = v ∨ (E_perm 1).2 = v then bundles γ 1 * z else 0) +
      ((if (E_perm 2).1 = v ∨ (E_perm 2).2 = v then bundles γ 2 * z else 0) +
       ((if (E_perm 3).1 = v ∨ (E_perm 3).2 = v then bundles γ 3 * z else 0) +
        ((if (E_perm 4).1 = v ∨ (E_perm 4).2 = v then bundles γ 4 * z else 0) +
         ((if (E_perm 5).1 = v ∨ (E_perm 5).2 = v then bundles γ 5 * z else 0) +
          ((if (E_perm 6).1 = v ∨ (E_perm 6).2 = v then bundles γ 6 * z else 0) +
           (if (E_perm 7).1 = v ∨ (E_perm 7).2 = v then bundles γ 7 * z else 0))))))))

private lemma E_perm_ne (e8 : Fin 8) : (E_perm e8).1 ≠ (E_perm e8).2 := by
  fin_cases e8 <;> decide

private lemma xorVec_self_right {n : ℕ} (x y : Fin n → Bool) :
    xorVec (xorVec x y) y = x := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> rfl

private lemma xorVec_comm {n : ℕ} (x y : Fin n → Bool) : xorVec x y = xorVec y x := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> rfl

private lemma xorVec_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; simp only [xorVec]; cases x i <;> cases y i <;> cases z i <;> rfl

private lemma xorVec_false_left {n : ℕ} (x : Fin n → Bool) : xorVec (fun _ => false) x = x := by
  funext i; simp [xorVec]

private lemma xorVec_self {n : ℕ} (x : Fin n → Bool) : xorVec x x = fun _ => false := by
  funext i; simp [xorVec]

private lemma xorVec_false_right {n : ℕ} (x : Fin n → Bool) : xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

private lemma bitsToNat_natToBits {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat (natToBits (n := n) m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm; have : m = 0 := by omega
    subst this; simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat natToBits; rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hm; exact hm)
    have hmod : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hlo : (∑ i : Fin n, if Nat.testBit m i.1 then 2 ^ i.1 else 0) = m % 2 ^ n := by
      have htb : ∀ i : Fin n, Nat.testBit m i.1 = Nat.testBit (m % 2 ^ n) i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [htb]; exact ih hmod
    have hhi : (if Nat.testBit m n then 2 ^ n else 0) = (m / 2 ^ n) * 2 ^ n := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : m / 2 ^ n = 0 ∨ m / 2 ^ n = 1 := by generalize hq : m / 2 ^ n = q at hdiv ⊢; omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [hlo, hhi]
    have hdm := Nat.div_add_mod m (2 ^ n); linarith

private lemma natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    have hsplit : bitsToNat x = bitsToNat (fun j : Fin n => x j.castSucc) +
        (if x (Fin.last n) then 2 ^ n else 0) := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun j : Fin n => x j.castSucc) < 2 ^ n := bitsToNat_lt _
    unfold natToBits; rw [hsplit]
    by_cases hi : i.1 < n
    · have htb : Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc) +
          (if x (Fin.last n) then 2 ^ n else 0)) i.1 =
          Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc)) i.1 := by
        cases hlast : x (Fin.last n)
        · simp
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
          have heven : 2 ^ (n - i.1) = 2 * 2 ^ (n - i.1 - 1) := by rw [← pow_succ']; congr 1; omega
          rw [heven, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      rw [htb]
      have hih := congrFun (ih (fun j : Fin n => x j.castSucc)) ⟨i.1, hi⟩
      exact hih.trans (congrArg x (Fin.ext rfl))
    · have hil : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      subst hil; simp only [Fin.val_last]
      cases hlast : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos n),
            Nat.div_eq_of_lt hlt, zero_add]; rfl

private lemma bitsToNat_xorVec {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (xorVec x y) = bitsToNat x ^^^ bitsToNat y := by
  have hlt : bitsToNat x ^^^ bitsToNat y < 2 ^ n := Nat.xor_lt_two_pow (bitsToNat_lt x) (bitsToNat_lt y)
  rw [← bitsToNat_natToBits hlt]; congr 1; funext i
  simp only [natToBits, xorVec, Nat.testBit_xor]
  rw [show Nat.testBit (bitsToNat x) i.1 = x i from congrFun (natToBits_bitsToNat x) i,
      show Nat.testBit (bitsToNat y) i.1 = y i from congrFun (natToBits_bitsToNat y) i]

private lemma natToBits_xor {n a b : ℕ} :
    natToBits (n := n) (a ^^^ b) = xorVec (natToBits a) (natToBits b) := by
  funext i; simp [natToBits, xorVec, Nat.testBit_xor]

private lemma contract_partition
    (K : Type) [Field K] {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype C]
    (uE vE : E → V) (wE : E → ℕ)
    (tab : ∀ v : V,
      ((e : E) → uE e = v → Fin (wE e) → Bool) →
      ((e : E) → vE e = v → Fin (wE e) → Bool) → K)
    (dest : V → C) :
    (∑ assign : (e : E) → Fin (wE e) → Bool,
      ∏ v : V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
    ∑ outerA : (e : { e : E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool,
      ∏ c : C,
        ∑ intA : (e : { e : E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool,
          ∏ v : { v : V // dest v = c },
            let readSrc (e : E) (he : uE e = v.1) (b : Fin (wE e)) : Bool :=
              if h : dest (uE e) = dest (vE e) then
                intA ⟨e, ⟨(congrArg dest he).trans v.2, h.symm.trans ((congrArg dest he).trans v.2)⟩⟩ b
              else outerA ⟨e, h⟩ b
            let readDst (e : E) (he : vE e = v.1) (b : Fin (wE e)) : Bool :=
              if h : dest (uE e) = dest (vE e) then
                intA ⟨e, ⟨h.trans ((congrArg dest he).trans v.2), (congrArg dest he).trans v.2⟩⟩ b
              else outerA ⟨e, h⟩ b
            tab v.1 readSrc readDst := by
  let eAssign : ((e : E) → Fin (wE e) → Bool) ≃
      ((e : { e : E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool) ×
      ((c : C) → (e : { e : E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool) :=
    { toFun := fun a => (fun e => a e.1, fun _ e => a e.1)
      invFun := fun ⟨oA, iA⟩ e b =>
        if h : dest (uE e) = dest (vE e) then
          iA (dest (uE e)) ⟨e, ⟨rfl, h.symm⟩⟩ b
        else oA ⟨e, h⟩ b
      left_inv := fun a => by funext e b; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨oA, iA⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, hne⟩ b; simp [hne]
        · funext c ⟨e, h1, h2⟩ b; dsimp
          have heq : dest (uE e) = dest (vE e) := h1.trans h2.symm
          rw [dif_pos heq]; cases h1; rfl }
  trans ∑ p : ((e : { e : E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool) ×
      ((c : C) → (e : { e : E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool),
      ∏ v : V, tab v (fun e _ b => eAssign.symm p e b) (fun e _ b => eAssign.symm p e b)
  · exact Fintype.sum_equiv eAssign _ _ fun a => by simp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun oA _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun iA _ => ?_
    rw [← Fintype.prod_fiberwise dest (fun v => tab v
      (fun e _ b => eAssign.symm (oA, iA) e b)
      (fun e _ b => eAssign.symm (oA, iA) e b))]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun v _ => ?_
    congr 1
    · funext e he b; dsimp only [eAssign, Equiv.coe_fn_symm_mk]
      by_cases h : dest (uE e) = dest (vE e)
      · rw [dif_pos h, dif_pos h]; have hc : dest (uE e) = c := (congrArg dest he).trans v.2; cases hc; rfl
      · rw [dif_neg h, dif_neg h]
    · funext e he b; dsimp only [eAssign, Equiv.coe_fn_symm_mk]
      by_cases h : dest (uE e) = dest (vE e)
      · rw [dif_pos h, dif_pos h]; have hc : dest (uE e) = c := h.trans ((congrArg dest he).trans v.2); cases hc; rfl
      · rw [dif_neg h, dif_neg h]

private lemma parallel_six_sites_subst
    {k : Type} [Field k] {b_gad numGad z : ℕ} (hz : 1 ≤ z)
    {bundles : Fin numGad → Fin 8 → ℕ}
    (gadTab : (γ : Fin numGad) → (v : Fin 6) →
      (Fin (siteArityOf b_gad bundles z γ v) → Bool) → k)
    (hgad_id : ∀ (K : Type) [Field K] (ι : k →+* K) (xA xB xC xD : Fin (b_gad * z) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (if v.1 < 4 then b_gad * z else 0) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι (gadTab γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0)
    (K : Type) [Field K] (ι : k →+* K)
    {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    (uE vE : E → V) (wE : E → ℕ)
    (tab : ∀ v : V,
      ((e : E) → uE e = v → Fin (wE e) → Bool) →
      ((e : E) → vE e = v → Fin (wE e) → Bool) → K)
    (pairE₁ pairE₂ : P → E)
    (hwP : ∀ t, wE (pairE₁ t) = b_gad * z ∧ wE (pairE₂ t) = b_gad * z)
    (hdisj12 : ∀ t₁ t₂, pairE₁ t₁ ≠ pairE₂ t₂)
    (hinj1 : Function.Injective pairE₁) (hinj2 : Function.Injective pairE₂) :
    let isPaired (e : E) : Prop := ∃ t : P, e = pairE₁ t ∨ e = pairE₂ t
    (∑ assign : (e : E) → Fin (wE e) → Bool,
      ∏ v : V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
    ∑ γ : P → Fin numGad,
      ∑ restA : (e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool,
        ∑ extA : P → Fin 4 → Fin (b_gad * z) → Bool,
          ∑ intA : (t : P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
            (∏ v : V,
              let readSrc (e : E) (_ : uE e = v) (b : Fin (wE e)) : Bool :=
                if h1 : ∃ t, e = pairE₁ t then
                  extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                else if h2 : ∃ t, e = pairE₂ t then
                  extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
              let readDst (e : E) (_ : vE e = v) (b : Fin (wE e)) : Bool :=
                if h1 : ∃ t, e = pairE₁ t then
                  extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                else if h2 : ∃ t, e = pairE₂ t then
                  extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
              tab v readSrc readDst) *
            (∏ t : P, ∏ s : Fin 6,
              let extVec : Fin (if s.1 < 4 then b_gad * z else 0) → Bool := fun j =>
                if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
              let slice (e8 : Fin 8) : Fin (if (E_perm e8).1 = s ∨ (E_perm e8).2 = s then bundles (γ t) e8 * z else 0) → Bool :=
                if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
                  fun j => intA t e8 (j.cast (if_pos h))
                else fun _ => false
              ι (gadTab (γ t) s
                (Fin.append extVec
                  (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                    (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                      (Fin.append (slice 6) (slice 7))))))))))) := by
  let _ := hz
  intro isPaired
  let bodyOf (restA : (e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool)
      (extA : P → Fin 4 → Fin (b_gad * z) → Bool) : K :=
    ∏ v : V,
      tab v
        (fun e _ b =>
          if h1 : ∃ t, e = pairE₁ t then
            extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
          else if h2 : ∃ t, e = pairE₂ t then
            extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
          else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b)
        (fun e _ b =>
          if h1 : ∃ t, e = pairE₁ t then
            extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
          else if h2 : ∃ t, e = pairE₂ t then
            extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
          else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b)
  let siteFactor (t : P) (γt : Fin numGad) (extA : P → Fin 4 → Fin (b_gad * z) → Bool)
      (wBits : (j : Fin 8) → Fin (bundles γt j * z) → Bool) : K :=
    ∏ s : Fin 6,
      let extVec : Fin (if s.1 < 4 then b_gad * z else 0) → Bool := fun j =>
        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
      let slice (e8 : Fin 8) : Fin (if (E_perm e8).1 = s ∨ (E_perm e8).2 = s then bundles γt e8 * z else 0) → Bool :=
        if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
          fun j => wBits e8 (j.cast (if_pos h))
        else fun _ => false
      ι (gadTab γt s
        (Fin.append extVec
          (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
            (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
              (Fin.append (slice 6) (slice 7))))))))))
  have hrhs_collapse :
      (∑ γ : P → Fin numGad,
        ∑ restA : (e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool,
          ∑ extA : P → Fin 4 → Fin (b_gad * z) → Bool,
            ∑ intA : (t : P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
              bodyOf restA extA * ∏ t : P, siteFactor t (γ t) extA (intA t)) =
      ∑ restA : (e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool,
        ∑ extA : P → Fin 4 → Fin (b_gad * z) → Bool,
          bodyOf restA extA *
          (∏ t : P, if extA t 0 = extA t 1 ∧ extA t 2 = extA t 3 then (1 : K) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun restA _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun extA _ => ?_
    simp_rw [← Finset.mul_sum, ← Fintype.prod_sum]
    congr 1
    rw [← Fintype.prod_sum (f := fun t γt => ∑ j, siteFactor t γt extA j)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hid := hgad_id K ι (extA t 0) (extA t 1) (extA t 2) (extA t 3)
    rw [← hid]
    refine Finset.sum_congr rfl fun γt _ => Finset.sum_congr rfl fun wBits _ =>
      Finset.prod_congr rfl fun s _ => ?_
    dsimp only
    apply congrArg ι; apply congrArg (gadTab γt s)
    apply congrArg (fun ev => Fin.append ev _)
    funext j; fin_cases s <;> rfl
  rw [hrhs_collapse]
  let eAssign : ((e : E) → Fin (wE e) → Bool) ≃
      ((e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool) ×
      (P → Fin 2 → Fin (b_gad * z) → Bool) :=
    { toFun := fun a =>
        (fun e => a e.1,
         fun t s b => if s.1 = 0 then a (pairE₁ t) (b.cast (hwP t).1.symm)
                      else a (pairE₂ t) (b.cast (hwP t).2.symm))
      invFun := fun ⟨restA, pA⟩ e b =>
        if h1 : ∃ t, e = pairE₁ t then
          pA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
        else if h2 : ∃ t, e = pairE₂ t then
          pA h2.choose 1 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
      left_inv := fun a => by
        funext e b; dsimp
        split_ifs with h1 h2
        · have ht := h1.choose_spec
          have hcast : ∀ (e' : E) (he : e = e') (hEq : wE e' = b_gad * z) (b' : Fin (wE e)),
              a e' ((b'.cast ((congrArg wE he).trans hEq)).cast hEq.symm) = a e b' := by
            intro e' he _ b'; subst he; congr 1
          exact hcast _ ht (hwP h1.choose).1 b
        · have ht := h2.choose_spec
          have hcast : ∀ (e' : E) (he : e = e') (hEq : wE e' = b_gad * z) (b' : Fin (wE e)),
              a e' ((b'.cast ((congrArg wE he).trans hEq)).cast hEq.symm) = a e b' := by
            intro e' he _ b'; subst he; congr 1
          exact hcast _ ht (hwP h2.choose).2 b
        · rfl
      right_inv := fun ⟨restA, pA⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, hnp⟩ b; dsimp
          have h1 : ¬∃ t, e = pairE₁ t := fun ⟨t, ht⟩ => hnp ⟨t, Or.inl ht⟩
          have h2 : ¬∃ t, e = pairE₂ t := fun ⟨t, ht⟩ => hnp ⟨t, Or.inr ht⟩
          rw [dif_neg h1, dif_neg h2]
        · funext t s b; dsimp
          fin_cases s
          · simp only [↓reduceIte]
            have h1 : ∃ t', pairE₁ t = pairE₁ t' := ⟨t, rfl⟩
            rw [dif_pos h1]; exact congrArg (fun t' => pA t' 0 b) (hinj1 h1.choose_spec.symm)
          · simp only [one_ne_zero, ↓reduceIte]
            have h1 : ¬∃ t', pairE₂ t = pairE₁ t' := fun ⟨t', ht'⟩ => hdisj12 t' t ht'.symm
            have h2 : ∃ t', pairE₂ t = pairE₂ t' := ⟨t, rfl⟩
            rw [dif_neg h1, dif_pos h2]; exact congrArg (fun t' => pA t' 1 b) (hinj2 h2.choose_spec.symm) }
  trans ∑ p : ((e : { e : E // ¬isPaired e }) → Fin (wE e.1) → Bool) ×
      (P → Fin 2 → Fin (b_gad * z) → Bool),
      ∏ v : V, tab v (fun e _ b => eAssign.symm p e b) (fun e _ b => eAssign.symm p e b)
  · exact Fintype.sum_equiv eAssign _ _ fun a => by simp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun restA _ => ?_
    let goodExt (extA : P → Fin 4 → Fin (b_gad * z) → Bool) : Prop :=
      ∀ t : P, extA t 0 = extA t 1 ∧ extA t 2 = extA t 3
    have hfilter :
        (∑ extA : P → Fin 4 → Fin (b_gad * z) → Bool,
          bodyOf restA extA *
          (∏ t : P, if extA t 0 = extA t 1 ∧ extA t 2 = extA t 3 then (1 : K) else 0)) =
        ∑ extA ∈ Finset.univ.filter goodExt, bodyOf restA extA := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun extA _ => ?_
      by_cases hg : goodExt extA
      · rw [if_pos hg, Finset.prod_eq_one (fun t _ => if_pos (hg t)), mul_one]
      · rw [if_neg hg]
        have hnot : ∃ t, ¬(extA t 0 = extA t 1 ∧ extA t 2 = extA t 3) := by simpa [goodExt] using hg
        rcases hnot with ⟨t, ht⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht), mul_zero]
    rw [hfilter]
    refine Finset.sum_bij (fun pA _ t s b => if s.1 < 2 then pA t 0 b else pA t 1 b) ?_ ?_ ?_ ?_
    · intro pA _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodExt]; intro t; exact ⟨rfl, rfl⟩
    · intro p₁ _ p₂ _ h
      funext t s b
      have h0 := congrFun (congrFun (congrFun h t) 0) b
      have h2 := congrFun (congrFun (congrFun h t) 2) b
      fin_cases s
      · simpa using h0
      · simpa using h2
    · intro extA hext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodExt] at hext
      refine ⟨fun t s b => if s.1 = 0 then extA t 0 b else extA t 2 b, Finset.mem_univ _, ?_⟩
      funext t s b; have ht := hext t
      fin_cases s
      · rfl
      · simpa using congrFun ht.1 b
      · rfl
      · simpa using congrFun ht.2 b
    · intro pA _; refine Finset.prod_congr rfl fun v _ => rfl

/-! ## Section 2: `SRData` Context & Combinatorial Helpers -/

private def bitParity : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
    xor (ih m) (Nat.testBit m n)

private def affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
  xor (bitParity ϱ (φ &&& i)) b₀

private def edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
  if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)

private def sAct (Δ : ℕ) : ℕ := 64 * Nat.clog 2 (2 * Δ)
private def sTeth (D_full : ℕ) : ℕ := 64 * Nat.clog 2 (2 * D_full)
private def K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
private lemma K_rc_pos (sMax : ℕ) : 0 < K_rc sMax := by
  unfold K_rc; have := Nat.one_le_two_pow (n := sMax + 1); omega
private def K1Of (Δ : ℕ) : ℕ := Δ * K_rc (sAct Δ)
private def colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
private def depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
private def prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)

private def applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
  if rc ≤ sMax then
    if rc ≤ j₁ then some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc) else none
  else
    let m := rc - (sMax + 1) + 2
    let d := Nat.log 2 m
    let q := m - 2 ^ d
    if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
      let j₂ := j₁ + d
      some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
    else none

private def relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
  if j₂ ≤ j₁ then j₁ - j₂
  else
    let d := j₂ - j₁
    let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    (sMax + 1) + (2 ^ d + q - 2)

private lemma colSlot_lt {ϱ j p : ℕ} (hj : j ≤ ϱ) (hp : p < 2 ^ j) :
    colSlot j p < 2 * 2 ^ ϱ - 1 := by
  unfold colSlot
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 2 ^ j ≤ 2 ^ ϱ := Nat.pow_le_pow_right (by omega) hj
  omega

private lemma depthOfSlot_colSlot {j p : ℕ} (hp : p < 2 ^ j) :
    depthOfSlot (colSlot j p) = j := by
  unfold depthOfSlot colSlot
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have heq : 2 ^ j - 1 + p + 1 = 2 ^ j + p := by omega
  rw [heq]
  exact Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr ⟨by omega, by rw [pow_succ']; omega⟩

private lemma prefixOfSlot_colSlot {j p : ℕ} (hp : p < 2 ^ j) :
    prefixOfSlot (colSlot j p) = p := by
  unfold prefixOfSlot
  rw [show Nat.log 2 (colSlot j p + 1) = j from depthOfSlot_colSlot hp]
  unfold colSlot; have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega

private lemma relCodeOf_lt_K_rc {ϱ sMax j₁ j₂ p₂ τ_lo : ℕ}
    (hdiff₁ : j₁ ≤ j₂ + sMax) (hdiff₂ : j₂ ≤ j₁ + sMax) :
    relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo < K_rc sMax := by
  unfold relCodeOf K_rc
  have hpow0 : 1 ≤ 2 ^ (sMax + 1) := Nat.one_le_two_pow
  split_ifs with h
  · omega
  · dsimp only
    have hd : 1 ≤ j₂ - j₁ := by omega
    have hmod : (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ (j₂ - j₁) < 2 ^ (j₂ - j₁) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpow : 2 ^ (j₂ - j₁) + 2 ^ (j₂ - j₁) ≤ 2 ^ (sMax + 1) := by
      have : 2 ^ (j₂ - j₁ + 1) ≤ 2 ^ (sMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ'] at this; omega
    have hge2 : 2 ≤ 2 ^ (j₂ - j₁) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd; simpa using this
    omega

private lemma shiftRight_xor_eq (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma shiftLeft_xor_mod_eq (a d : ℕ) : ((a >>> d) <<< d) ^^^ (a % 2 ^ d) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases hk : k < d
  · simp [hk, show ¬(d ≤ k) by omega]
  · simp only [hk, decide_false, Bool.false_and, Bool.xor_false, ge_iff_le,
      show d ≤ k by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    congr 1; omega

private lemma applyRelCode_relCodeOf {ϱ sMax j₁ j₂ a₁ τ_lo : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hj₂ : j₂ ≤ ϱ) (hdiff₁ : j₁ ≤ j₂ + sMax) (hdiff₂ : j₂ ≤ j₁ + sMax) :
    let p₁ := a₁ >>> (ϱ - j₁)
    let p₂ := (a₁ ^^^ τ_lo) >>> (ϱ - j₂)
    applyRelCode ϱ sMax j₁ p₁ τ_lo (relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo) = some (j₂, p₂) := by
  intro p₁ p₂; unfold applyRelCode relCodeOf
  by_cases h : j₂ ≤ j₁
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    congr 1; refine Prod.ext (by omega) ?_
    dsimp only [p₁, p₂]; rw [← shiftRight_xor_eq, ← Nat.shiftRight_add]; congr 1; omega
  · rw [if_neg h]
    set d := j₂ - j₁; set q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    have hd1 : 1 ≤ d := by omega
    have h2d : 2 ≤ 2 ^ d := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd1; simpa using this
    have hgt : ¬((sMax + 1) + (2 ^ d + q - 2) ≤ sMax) := by omega
    change applyRelCode ϱ sMax j₁ p₁ τ_lo ((sMax + 1) + (2 ^ d + q - 2)) = some (j₂, p₂)
    unfold applyRelCode; rw [if_neg hgt]
    have hm : (sMax + 1) + (2 ^ d + q - 2) - (sMax + 1) + 2 = 2 ^ d + q := by omega
    have hqlt : q < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hlog : Nat.log 2 (2 ^ d + q) = d :=
      Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr ⟨by omega, by rw [pow_succ']; omega⟩
    dsimp only; rw [hm, hlog, show 2 ^ d + q - 2 ^ d = q by omega, if_pos ⟨hd1, by omega, by omega⟩]
    congr 1; refine Prod.ext (by omega) ?_
    rw [show j₁ + d = j₂ by omega]
    have ha1_eq : a₁ >>> (ϱ - j₂) = p₂ ^^^ (τ_lo >>> (ϱ - j₂)) := by
      dsimp only [p₂]; rw [shiftRight_xor_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hp1_eq : p₁ = (a₁ >>> (ϱ - j₂)) >>> d := by
      dsimp only [p₁]; rw [← Nat.shiftRight_add]; congr 1; omega
    have hq_eq' : q = (a₁ >>> (ϱ - j₂)) % 2 ^ d := by dsimp only [q]; rw [← ha1_eq]
    dsimp only; rw [hp1_eq, hq_eq', shiftLeft_xor_mod_eq, ← shiftRight_xor_eq]

private lemma bitParity_xor (n a b : ℕ) :
    bitParity n (a ^^^ b) = xor (bitParity n a) (bitParity n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change xor (bitParity n (a ^^^ b)) (Nat.testBit (a ^^^ b) n) =
      xor (xor (bitParity n a) (Nat.testBit a n)) (xor (bitParity n b) (Nat.testBit b n))
    rw [ih, Nat.testBit_xor]
    cases bitParity n a <;> cases bitParity n b <;> cases Nat.testBit a n <;> cases Nat.testBit b n <;> rfl

private lemma land_xor_distrib (φ a b : ℕ) : φ &&& (a ^^^ b) = (φ &&& a) ^^^ (φ &&& b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases Nat.testBit φ k <;> cases Nat.testBit a k <;> cases Nat.testBit b k <;> rfl

private lemma affineColor_xor (ϱ φ : ℕ) (b₀ : Bool) (i s : ℕ) :
    affineColor ϱ φ b₀ (i ^^^ s) = xor (affineColor ϱ φ b₀ i) (bitParity ϱ (φ &&& s)) := by
  unfold affineColor; rw [land_xor_distrib, bitParity_xor]
  cases bitParity ϱ (φ &&& i) <;> cases bitParity ϱ (φ &&& s) <;> cases b₀ <;> rfl

private def mkHostPos {H ϱ : ℕ} (v : Fin H) (sl : ℕ) : Fin (3 * 2 ^ ϱ * H) :=
  ⟨v.1 * (3 * 2 ^ ϱ) + min sl (3 * 2 ^ ϱ - 1), by
    have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
    have hmin : min sl (3 * 2 ^ ϱ - 1) < 3 * 2 ^ ϱ :=
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
    have h1 : v.1 * (3 * 2 ^ ϱ) + min sl (3 * 2 ^ ϱ - 1) < (v.1 + 1) * (3 * 2 ^ ϱ) :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hmin (v.1 * (3 * 2 ^ ϱ))) (Nat.add_one_mul v.1 (3 * 2 ^ ϱ)).symm
    have h2 : (v.1 + 1) * (3 * 2 ^ ϱ) ≤ H * (3 * 2 ^ ϱ) := Nat.mul_le_mul_right _ v.2
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 h2) (Nat.mul_comm H (3 * 2 ^ ϱ))⟩

private def originPos {H ϱ : ℕ} (v' : Fin (3 * 2 ^ ϱ * H)) : Fin H :=
  ⟨v'.1 / (3 * 2 ^ ϱ), Nat.div_lt_of_lt_mul v'.2⟩

private lemma originPos_mkHostPos {H ϱ : ℕ} (v : Fin H) (sl : ℕ) :
    originPos (mkHostPos (H := H) (ϱ := ϱ) v sl) = v := by
  ext; dsimp only [originPos, mkHostPos]
  have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
  have hmin : min sl (3 * 2 ^ ϱ - 1) < 3 * 2 ^ ϱ :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
  rw [Nat.mul_comm v.1 (3 * 2 ^ ϱ), Nat.mul_add_div hr, Nat.div_eq_of_lt hmin, add_zero]

private lemma mkHostPos_inj {H ϱ : ℕ} {v₁ v₂ : Fin H} {sl₁ sl₂ : ℕ}
    (h1 : sl₁ < 3 * 2 ^ ϱ) (h2 : sl₂ < 3 * 2 ^ ϱ)
    (heq : mkHostPos (H := H) (ϱ := ϱ) v₁ sl₁ = mkHostPos (H := H) (ϱ := ϱ) v₂ sl₂) :
    v₁ = v₂ ∧ sl₁ = sl₂ := by
  have hv : v₁ = v₂ := by
    have := congrArg originPos heq; rwa [originPos_mkHostPos, originPos_mkHostPos] at this
  subst hv
  have hval := congrArg Fin.val heq; dsimp only [mkHostPos] at hval
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hval
  exact ⟨rfl, by omega⟩

private structure SRData (H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param : ℕ) (lam : ℝ) where
  hϱ : 1 ≤ ϱ
  hϱμ : ϱ ≤ μ
  hΔ : 1 ≤ Δ
  hΔD : Δ ≤ D_full
  hu_pos : 1 ≤ u
  huB : u ≤ B
  hb_gad : 1 ≤ b_gad
  hb_dvd : 2 * b_gad ∣ u
  hS : 1 ≤ S_scale
  hlam_pos : 0 < lam
  hlam_lt : lam < 2
  hnumGad : 1 ≤ numGad
  hA_pos : 1 ≤ A_param
  bundles : Fin numGad → Fin 8 → ℕ
  hbundles_sum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ)
  isFrozen : Fin H → Bool
  src : Fin E → Fin H
  dst : Fin E → Fin H
  shift : Fin E → (Fin μ → Bool)
  width : Fin E → (Fin μ → Bool) → ℕ
  loadNat : Fin H → (Fin μ → Bool) → ℕ
  actInc : Fin H → Fin Δ → Option (Fin E × Bool)
  tethInc : Fin H → Fin D_full → Option (Fin E × Bool)
  hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)
  hactInc_iff : ∀ v : Fin H, isFrozen v = false →
    ∀ (e : Fin E) (isDst : Bool),
      ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin Δ, actInc v idx = some (e, isDst)
  hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂
  htethInc_iff : ∀ v : Fin H,
    ∀ (e : Fin E) (isDst : Bool),
      ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)
  htethInc_inj : ∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂
  hact_dvd : ∀ e x, (!isFrozen (src e) && !isFrozen (dst e)) = true → u ∣ width e x
  hload_le : ∀ v x, loadNat v x ≤ S_scale * B
  hload_ge : ∀ v x, isFrozen v = false →
    S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
               (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤
      loadNat v x
  αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ))
  colDepth : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ
  hα_lin : ∀ α (i₁ i₂ : Fin (2 ^ ϱ)),
    (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
      (αPerm α i₁).1 ^^^ (αPerm α i₂).1
  hcolLoad : ∀ α v g i,
    let j := colDepth α v g i
    j ≤ ϱ ∧
    (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
        (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
      loadNat v (fun k => if k.1 < ϱ then Nat.testBit i'.1 k.1 else Nat.testBit g.1 (k.1 - ϱ))) ≤
      A_param * S_scale * B
  hcolStep : ∀ α e g i,
    let hi_e : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat (fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, by omega⟩), bitsToNat_lt _⟩
    let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
    let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ hi_e.1, Nat.xor_lt_two_pow g.2 hi_e.2⟩
    let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ lo_e.1, Nat.xor_lt_two_pow i.2 lo_e.2⟩
    let j₁ := colDepth α (src e) g i
    let j₂ := colDepth α (dst e) g' i'
    j₁ ≤ j₂ + edgeStep Δ D_full (isFrozen (src e) != isFrozen (dst e)) ∧
    j₂ ≤ j₁ + edgeStep Δ D_full (isFrozen (src e) != isFrozen (dst e))
  -- Outputs from `halving_subround_prep`:
  E_out : Fin (2 ^ ϱ - 1) → ℕ
  src_out : ∀ α, Fin (E_out α) → Fin (3 * 2 ^ ϱ * H)
  dst_out : ∀ α, Fin (E_out α) → Fin (3 * 2 ^ ϱ * H)
  shift_out : ∀ α, Fin (E_out α) → (Fin (μ - ϱ) → Bool)
  hex_act : ∀ α (v₀ : Fin H) (sl₀ : ℕ) (st1 st2 st3 : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
      (oa1 oa2 oa3 : Option (Fin Δ)) (rc1 rc2 rc3 : Fin (K_rc (sAct Δ))),
    let stepAct1 (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool)) (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) :=
      let v := st.1; let sl := st.2.1; let sh := st.2.2
      if isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
      else Option.elim oa
        (if rc.1 = 0 then some (v, sl, sh) else none)
        fun aIdx =>
          Option.elim (actInc v aIdx) none fun p =>
            let e := p.1; let isDst := p.2
            let v' := if isDst then src e else dst e
            let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
            Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (αPerm α lo_e).1 rc.1)
              none fun jp =>
                if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                  some (v', colSlot jp.1 jp.2, xorVec sh (fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩))
                else none
    stepAct1 (v₀, sl₀, fun _ => false) oa1 rc1 = some st1 →
    stepAct1 st1 oa2 rc2 = some st2 →
    stepAct1 st2 oa3 rc3 = some st3 →
    ∃ e' : Fin (E_out α),
      src_out α e' = mkHostPos (H := H) (ϱ := ϱ) v₀ sl₀ ∧
      dst_out α e' = mkHostPos (H := H) (ϱ := ϱ) st3.1 st3.2.1 ∧
      shift_out α e' = st3.2.2
  hex_teth : ∀ α (v_f : Fin H) (sl_f : ℕ) (st1 st2 : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
      (tIdx : Fin D_full) (rc_t : Fin (K_rc (sTeth D_full)))
      (oa : Option (Fin Δ)) (rc_a : Fin (K_rc (sAct Δ))),
    let stepTeth1 :=
      if isFrozen v_f = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1) then none
      else Option.elim (tethInc v_f tIdx) none fun p =>
        let e := p.1; let isDst := p.2
        let v_a0 := if isDst then src e else dst e
        let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
        Option.elim (applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f) (αPerm α lo_e).1 rc_t.1)
          none fun jp =>
            if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
              some (v_a0, colSlot jp.1 jp.2, fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩)
            else none
    let stepAct1 (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool)) (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) :=
      let v := st.1; let sl := st.2.1; let sh := st.2.2
      if isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
      else Option.elim oa
        (if rc.1 = 0 then some (v, sl, sh) else none)
        fun aIdx =>
          Option.elim (actInc v aIdx) none fun p =>
            let e := p.1; let isDst := p.2
            let v' := if isDst then src e else dst e
            let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
            Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (αPerm α lo_e).1 rc.1)
              none fun jp =>
                if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                  some (v', colSlot jp.1 jp.2, xorVec sh (fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩))
                else none
    stepTeth1 = some st1 →
    stepAct1 st1 oa rc_a = some st2 →
    ∃ e' : Fin (E_out α),
      src_out α e' = mkHostPos (H := H) (ϱ := ϱ) v_f sl_f ∧
      dst_out α e' = mkHostPos (H := H) (ϱ := ϱ) st2.1 st2.2.1 ∧
      shift_out α e' = st2.2.2

namespace SRData

variable {H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param : ℕ} {lam : ℝ}
variable (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param lam)

private abbrev SubParam (ϱ : ℕ) := Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool

private def zUnit : ℕ := D.hϱ.trans (le_refl _) |> fun _ => u / (2 * b_gad)
private lemma zUnit_pos : 1 ≤ D.zUnit := Nat.div_pos (Nat.le_of_dvd D.hu_pos D.hb_dvd) (by have := D.hb_gad; omega)
private lemma two_mul_bgad_zUnit : 2 * (b_gad * D.zUnit) = u := by
  change 2 * (b_gad * (u / (2 * b_gad))) = u; have := Nat.mul_div_cancel' D.hb_dvd; linarith
private lemma bgad_zUnit_pos : 0 < b_gad * D.zUnit := Nat.mul_pos (by have := D.hb_gad; omega) D.zUnit_pos

private def isActEdge (e : Fin E) : Bool := !D.isFrozen (D.src e) && !D.isFrozen (D.dst e)
private def isTether (e : Fin E) : Bool := D.isFrozen (D.src e) != D.isFrozen (D.dst e)
private def highBits (x : Fin μ → Bool) : Fin (μ - ϱ) → Bool :=
  let _ := D.hϱμ; fun j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩
private def lowBits (x : Fin μ → Bool) : Fin ϱ → Bool := fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 D.hϱμ⟩
private def joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
  let _ := D.hϱμ; fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j.2⟩
private def xOf (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Fin μ → Bool :=
  D.joinVec (natToBits g.1) (natToBits i.1)
private def gOf (x : Fin μ → Bool) : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat (D.highBits x), bitsToNat_lt _⟩
private def iOf (x : Fin μ → Bool) : Fin (2 ^ ϱ) := ⟨bitsToNat (D.lowBits x), bitsToNat_lt _⟩
private def shiftHi (e : Fin E) : Fin (2 ^ (μ - ϱ)) := D.gOf (D.shift e)
private def shiftLo (e : Fin E) : Fin (2 ^ ϱ) := D.iOf (D.shift e)

private lemma highBits_joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) :
    D.highBits (D.joinVec g i) = g := by
  funext j; dsimp only [highBits, joinVec]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega

private lemma lowBits_joinVec (g : Fin (μ - ϱ) → Bool) (i : Fin ϱ → Bool) :
    D.lowBits (D.joinVec g i) = i := by
  funext j; dsimp only [lowBits, joinVec]; rw [dif_pos j.2]

private lemma joinVec_highBits_lowBits (x : Fin μ → Bool) :
    D.joinVec (D.highBits x) (D.lowBits x) = x := by
  funext j; dsimp only [joinVec, highBits, lowBits]; split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

private lemma xOf_gOf_iOf (x : Fin μ → Bool) : D.xOf (D.gOf x) (D.iOf x) = x := by
  dsimp only [xOf, gOf, iOf]; rw [natToBits_bitsToNat, natToBits_bitsToNat, D.joinVec_highBits_lowBits]

private lemma gOf_xOf (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : D.gOf (D.xOf g i) = g := by
  ext; dsimp only [gOf, xOf]; rw [D.highBits_joinVec, bitsToNat_natToBits g.2]

private lemma iOf_xOf (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : D.iOf (D.xOf g i) = i := by
  ext; dsimp only [iOf, xOf]; rw [D.lowBits_joinVec, bitsToNat_natToBits i.2]

private lemma xOf_xor_shift (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) (e : Fin E) :
    xorVec (D.xOf g i) (D.shift e) =
      D.xOf ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
            ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩ := by
  rw [← D.xOf_gOf_iOf (xorVec (D.xOf g i) (D.shift e))]
  congr 1
  · ext; change bitsToNat (xorVec (D.highBits (D.xOf g i)) (D.highBits (D.shift e))) = _
    rw [bitsToNat_xorVec]; dsimp only [xOf]; rw [D.highBits_joinVec, bitsToNat_natToBits g.2]; rfl
  · ext; change bitsToNat (xorVec (D.lowBits (D.xOf g i)) (D.lowBits (D.shift e))) = _
    rw [bitsToNat_xorVec]; dsimp only [xOf]; rw [D.lowBits_joinVec, bitsToNat_natToBits i.2]; rfl

private lemma gOf_xor_shift (x : Fin μ → Bool) (e : Fin E) :
    D.gOf (xorVec x (D.shift e)) =
      ⟨(D.gOf x).1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow (D.gOf x).2 (D.shiftHi e).2⟩ := by
  conv_lhs => rw [← D.xOf_gOf_iOf x]
  rw [D.xOf_xor_shift, D.gOf_xOf]

private lemma iOf_xor_shift (x : Fin μ → Bool) (e : Fin E) :
    D.iOf (xorVec x (D.shift e)) =
      ⟨(D.iOf x).1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow (D.iOf x).2 (D.shiftLo e).2⟩ := by
  conv_lhs => rw [← D.xOf_gOf_iOf x]
  rw [D.xOf_xor_shift, D.iOf_xOf]

private def outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.src e = v), D.width e x

private def inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.dst e = v), D.width e (xorVec x (D.shift e))

private def isZeroAct (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Bool :=
  !D.isFrozen v && decide (D.outWidth v (D.xOf g i) + D.inWidth v (D.xOf g i) = 0)

private def colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  let j := D.colDepth α v g i
  colSlot j ((D.αPerm α i).1 >>> (ϱ - j))

private lemma colSlotOf_lt (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.colSlotOf α v g i < 2 * 2 ^ ϱ - 1 := by
  dsimp only [colSlotOf]
  have hj := (D.hcolLoad α v g i).1
  apply colSlot_lt hj
  rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
  rw [hpow]; exact (D.αPerm α i).2

private lemma depthOfSlot_colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    depthOfSlot (D.colSlotOf α v g i) = D.colDepth α v g i := by
  dsimp only [colSlotOf]; have hj := (D.hcolLoad α v g i).1
  apply depthOfSlot_colSlot
  rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
  rw [hpow]; exact (D.αPerm α i).2

private lemma prefixOfSlot_colSlotOf (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    prefixOfSlot (D.colSlotOf α v g i) = (D.αPerm α i).1 >>> (ϱ - D.colDepth α v g i) := by
  dsimp only [colSlotOf]; have hj := (D.hcolLoad α v g i).1
  apply prefixOfSlot_colSlot
  rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
  have hpow : 2 ^ (ϱ - D.colDepth α v g i) * 2 ^ D.colDepth α v g i = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
  rw [hpow]; exact (D.αPerm α i).2

private lemma colSlot_sum_loadNat_le (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α v g i = sl),
      D.loadNat v (D.xOf g i)) ≤ A_param * S_scale * B := by
  set S := Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf α v g i = sl)
  rcases S.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp, Finset.sum_empty]; exact Nat.zero_le _
  · have hi₀_eq : D.colSlotOf α v g i₀ = sl := (Finset.mem_filter.mp hi₀).2
    have hsub : S ⊆ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
        (D.αPerm α i').1 >>> (ϱ - D.colDepth α v g i₀) =
        (D.αPerm α i₀).1 >>> (ϱ - D.colDepth α v g i₀)) := by
      intro i' hi'
      have heq : D.colSlotOf α v g i' = D.colSlotOf α v g i₀ := (Finset.mem_filter.mp hi').2.trans hi₀_eq.symm
      have hd : D.colDepth α v g i' = D.colDepth α v g i₀ := by
        rw [← D.depthOfSlot_colSlotOf, ← D.depthOfSlot_colSlotOf, heq]
      have hp : (D.αPerm α i').1 >>> (ϱ - D.colDepth α v g i') =
          (D.αPerm α i₀).1 >>> (ϱ - D.colDepth α v g i₀) := by
        rw [← D.prefixOfSlot_colSlotOf, ← D.prefixOfSlot_colSlotOf, heq]
      rw [hd] at hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _) (D.hcolLoad α v g i₀).2

private def edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  if isDst then D.width e (xorVec (D.xOf g i) (D.shift e)) else D.width e (D.xOf g i)

private def actWidthAt (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  ∑ aIdx : Fin Δ, Option.elim (D.actInc v aIdx) 0 (fun p => D.edgeWidthAt p.1 p.2 g i)

private def thinPref (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i' = false ∧ affineColor ϱ φ b₀ i'.1 = false ∧
      D.colSlotOf α v g i' = D.colSlotOf α v g i ∧ (D.αPerm α i').1 < (D.αPerm α i).1),
    D.loadNat v (D.xOf g i')

private def packIdx (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
  D.thinPref sub v g i / (S_scale * B)

private def packDem (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
      D.colSlotOf α v g i = sl ∧ D.packIdx sub v g i = m),
    D.loadNat v (D.xOf g i)

private def packHalfCount (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
      D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = false ∧
      D.colSlotOf α v g i = sl ∧ D.packIdx sub v g i = m),
    (D.actWidthAt v g i / u)

private def slotTarget (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ)
    (rIdx : Fin (K1Of Δ)) : Option (Fin H × Fin (2 ^ (μ - ϱ)) × ℕ) :=
  let aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ),
    Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc (sAct Δ)) ▸ rIdx.2)⟩
  let rc : ℕ := rIdx.1 % K_rc (sAct Δ)
  Option.elim (D.actInc v aIdx) none fun p =>
    let e := p.1; let isDst := p.2
    let v' := if isDst then D.src e else D.dst e
    let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
    Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (D.αPerm α (D.shiftLo e)).1 rc)
      none fun jp => some (v', g', colSlot jp.1 jp.2)

private def ttHalfCount (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ)
    (rIdx : Fin (K1Of Δ)) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  let aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ),
    Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc (sAct Δ)) ▸ rIdx.2)⟩
  let rc : ℕ := rIdx.1 % K_rc (sAct Δ)
  Option.elim (D.actInc v aIdx) 0 fun p =>
    let e := p.1; let isDst := p.2
    if bitParity ϱ (φ &&& (D.shiftLo e).1) = true then 0
    else
      let v' := if isDst then D.src e else D.dst e
      let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
      Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (D.αPerm α (D.shiftLo e)).1 rc)
        0 fun jp =>
          let sl' := colSlot jp.1 jp.2
          if v' = v ∧ g' = g ∧ sl' = sl then 0
          else
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = true ∧
                D.colSlotOf α v g i = sl ∧
                let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
                D.colSlotOf α v' g' i' = sl' ∧
                relCodeOf ϱ (sAct Δ) (D.colDepth α v g i) (D.colDepth α v' g' i')
                  ((D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i')) (D.αPerm α (D.shiftLo e)).1 = rc),
              (D.edgeWidthAt e isDst g i / u)

private def greedyAssign (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    Fin A_param → Option (Fin (K1Of Δ) × ℕ) :=
  (Fin.foldl A_param
    (fun (st : (Fin (K1Of Δ) → ℕ) × (Fin (K1Of Δ) → ℕ) × (Fin A_param → Option (Fin (K1Of Δ) × ℕ)) × Bool)
        (m : Fin A_param) =>
      let remCap := st.1; let usedH := st.2.1; let asgn := st.2.2.1; let stopped := st.2.2.2
      let km := D.packHalfCount sub v g sl m.1
      let dm := D.packDem sub v g sl m.1
      if stopped || decide (km = 0) then st
      else Option.elim ((List.finRange (K1Of Δ)).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
        (remCap, usedH, asgn, true)
        fun rIdx =>
          (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
           fun r' => if r' = rIdx then usedH r' + km else usedH r',
           fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
           false))
    (fun rIdx => S_scale * u * D.ttHalfCount sub v g sl rIdx,
     fun _ => 0, fun _ => none, false)).2.2.1

private def numPairsCol (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) : ℕ :=
  if D.isFrozen v then 0
  else ∑ m : Fin A_param, if (D.greedyAssign sub v g sl m).isSome then D.packHalfCount sub v g sl m.1 else 0

private def numPairs (sub : SubParam ϱ) : ℕ :=
  ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ), D.numPairsCol sub v g sl.1

private def frozenPos_out (sub : SubParam ϱ) (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true }) :
    Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  (mkHostPos (H := H) (ϱ := ϱ) vx.1.1 (D.colSlotOf sub.1 vx.1.1 (D.gOf vx.1.2) (D.iOf vx.1.2)),
   D.highBits vx.1.2)

/-! ## Section 3: Active Half-Bundles, Disjoint Pairing, `takeCol`, and `cellOfIn` -/

private abbrev HalfKey :=
  { t : Fin E × (Fin μ → Bool) × Bool × ℕ // D.isActEdge t.1 = true ∧ t.2.2.2 < D.width t.1 t.2.1 / u }

private noncomputable instance : Fintype D.HalfKey := by
  let S : Finset (Fin E × (Fin μ → Bool) × Bool × ℕ) :=
    Finset.univ.biUnion fun e : Fin E =>
      Finset.univ.biUnion fun x : Fin μ → Bool =>
        Finset.univ.biUnion fun side : Bool =>
          (Finset.range (D.width e x / u)).image fun idx => (e, x, side, idx)
  refine Fintype.ofFinset (S.filter fun t => D.isActEdge t.1 = true ∧ t.2.2.2 < D.width t.1 t.2.1 / u) fun ⟨e, x, side, idx⟩ => ?_
  simp only [Finset.mem_filter, S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨e, x, side, idx, h.2, rfl⟩, h⟩

private def hkOwner (hk : D.HalfKey) : Fin H × (Fin μ → Bool) :=
  if hk.1.2.2.1 then (D.dst hk.1.1, xorVec hk.1.2.1 (D.shift hk.1.1)) else (D.src hk.1.1, hk.1.2.1)

private def hkOther (hk : D.HalfKey) : Fin H × (Fin μ → Bool) :=
  if hk.1.2.2.1 then (D.src hk.1.1, hk.1.2.1) else (D.dst hk.1.1, xorVec hk.1.2.1 (D.shift hk.1.1))

private def hkOwnerThick (sub : SubParam ϱ) (hk : D.HalfKey) : Bool :=
  affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOwner hk).2).1

private def hkUEnd (sub : SubParam ϱ) (hk : D.HalfKey) : Fin H × (Fin μ → Bool) :=
  if D.hkOwnerThick sub hk then D.hkOther hk else D.hkOwner hk

private def hkVEnd (sub : SubParam ϱ) (hk : D.HalfKey) : Fin H × (Fin μ → Bool) :=
  if D.hkOwnerThick sub hk then D.hkOwner hk else D.hkOther hk

private def hkStartBit (hk : D.HalfKey) : ℕ :=
  (if hk.1.2.2.1 then D.width hk.1.1 hk.1.2.1 / u + hk.1.2.2.2 else hk.1.2.2.2) * (b_gad * D.zUnit)

private lemma hkStartBit_add_le (hk : D.HalfKey) :
    D.hkStartBit hk + b_gad * D.zUnit ≤ D.width hk.1.1 hk.1.2.1 := by
  dsimp only [hkStartBit]
  have hlt := hk.2.2
  have hdvd := D.hact_dvd hk.1.1 hk.1.2.1 hk.2.1
  have hu2 := D.two_mul_bgad_zUnit
  have hmul : (D.width hk.1.1 hk.1.2.1 / u) * u = D.width hk.1.1 hk.1.2.1 := Nat.div_mul_cancel hdvd
  set k := D.width hk.1.1 hk.1.2.1 / u
  have hidx_le : (if hk.1.2.2.1 then k + hk.1.2.2.2 else hk.1.2.2.2) + 1 ≤ 2 * k := by
    cases hk.1.2.2.1 <;> simp <;> omega
  calc (if hk.1.2.2.1 then k + hk.1.2.2.2 else hk.1.2.2.2) * (b_gad * D.zUnit) + b_gad * D.zUnit
      = ((if hk.1.2.2.1 then k + hk.1.2.2.2 else hk.1.2.2.2) + 1) * (b_gad * D.zUnit) := by ring
    _ ≤ (2 * k) * (b_gad * D.zUnit) := Nat.mul_le_mul_right _ hidx_le
    _ = k * (2 * (b_gad * D.zUnit)) := by ring
    _ = D.width hk.1.1 hk.1.2.1 := by rw [hu2, hmul]

private lemma hkOwner_active (hk : D.HalfKey) : D.isFrozen (D.hkOwner hk).1 = false := by
  have ha := hk.2.1; dsimp only [isActEdge] at ha; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
  dsimp only [hkOwner]; cases hk.1.2.2.1 <;> simp [ha]

private lemma hkOther_active (hk : D.HalfKey) : D.isFrozen (D.hkOther hk).1 = false := by
  have ha := hk.2.1; dsimp only [isActEdge] at ha; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
  dsimp only [hkOther]; cases hk.1.2.2.1 <;> simp [ha]

private lemma hk_width_pos (hk : D.HalfKey) : 0 < D.width hk.1.1 hk.1.2.1 := by
  have hlt := hk.2.2
  have hdiv : 0 < D.width hk.1.1 hk.1.2.1 / u := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmul : (D.width hk.1.1 hk.1.2.1 / u) * u = D.width hk.1.1 hk.1.2.1 :=
    Nat.div_mul_cancel (D.hact_dvd hk.1.1 hk.1.2.1 hk.2.1)
  have := D.hu_pos; nlinarith

private lemma hkOwner_not_zeroAct (hk : D.HalfKey) :
    D.isZeroAct (D.hkOwner hk).1 (D.gOf (D.hkOwner hk).2) (D.iOf (D.hkOwner hk).2) = false := by
  dsimp only [isZeroAct]
  rw [D.hkOwner_active hk, D.xOf_gOf_iOf]
  simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
  have hw := D.hk_width_pos hk
  dsimp only [hkOwner]
  cases hside : hk.1.2.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : D.width hk.1.1 hk.1.2.1 ≤ D.outWidth (D.src hk.1.1) hk.1.2.1 :=
      Finset.single_le_sum (f := fun e => D.width e hk.1.2.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    omega
  · simp only [↓reduceIte]
    have hle : D.width hk.1.1 hk.1.2.1 ≤ D.inWidth (D.dst hk.1.1) (xorVec hk.1.2.1 (D.shift hk.1.1)) := by
      have h1 := Finset.single_le_sum
        (s := Finset.univ.filter (fun e => D.dst e = D.dst hk.1.1))
        (f := fun e => D.width e (xorVec (xorVec hk.1.2.1 (D.shift hk.1.1)) (D.shift e)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ hk.1.1, rfl⟩)
      rwa [xorVec_self_right] at h1
    omega

private structure SRGreedy (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A_param lam) where
  hpack_lt : ∀ sub v g i, D.isFrozen v = false → D.isZeroAct v g i = false → D.packIdx sub v g i < A_param
  hgreedy_dem : ∀ sub v g sl, D.isFrozen v = false → ∀ rIdx : Fin (K1Of Δ),
    (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
      D.packDem sub v g sl m.1) ≤ S_scale * u * D.ttHalfCount sub v g sl rIdx
  hgreedy_half : ∀ sub v g sl, D.isFrozen v = false → ∀ rIdx : Fin (K1Of Δ),
    (∑ m ∈ Finset.univ.filter (fun m : Fin A_param => ∃ off, D.greedyAssign sub v g sl m = some (rIdx, off)),
      D.packHalfCount sub v g sl m.1) ≤ D.ttHalfCount sub v g sl rIdx
  hgreedy_off : ∀ sub v g sl, D.isFrozen v = false → ∀ m rIdx off,
    D.greedyAssign sub v g sl m = some (rIdx, off) →
    off + D.packHalfCount sub v g sl m.1 ≤ D.ttHalfCount sub v g sl rIdx ∧
    off = ∑ j ∈ Finset.univ.filter (fun j : Fin A_param =>
        j.1 < m.1 ∧ ∃ o, D.greedyAssign sub v g sl j = some (rIdx, o)),
      D.packHalfCount sub v g sl j.1

/-! ### Section 3B: Disjoint Pairing, Unanimous `takeCol`, `cellOfIn`, `siteDest`, and 3-Step Walks -/

private abbrev PairIdx (sub : SubParam ϱ) :=
  { t : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param × ℕ //
    D.isFrozen t.1 = false ∧
    (D.greedyAssign sub t.1 t.2.1 t.2.2.1.1 t.2.2.2.1).isSome = true ∧
    t.2.2.2.2 < D.packHalfCount sub t.1 t.2.1 t.2.2.1.1 t.2.2.2.1.1 }

private noncomputable instance (sub : SubParam ϱ) : Fintype (D.PairIdx sub) := by
  let S : Finset (Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param × ℕ) :=
    Finset.univ.biUnion fun v : Fin H =>
      Finset.univ.biUnion fun g : Fin (2 ^ (μ - ϱ)) =>
        Finset.univ.biUnion fun sl : Fin (2 * 2 ^ ϱ) =>
          Finset.univ.biUnion fun m : Fin A_param =>
            (Finset.range (D.packHalfCount sub v g sl.1 m.1)).image fun idx => (v, g, sl, m, idx)
  refine Fintype.ofFinset (S.filter fun t =>
    D.isFrozen t.1 = false ∧
    (D.greedyAssign sub t.1 t.2.1 t.2.2.1.1 t.2.2.2.1).isSome = true ∧
    t.2.2.2.2 < D.packHalfCount sub t.1 t.2.1 t.2.2.1.1 t.2.2.2.1.1) fun ⟨v, g, sl, m, idx⟩ => ?_
  simp only [Finset.mem_filter, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨v, g, sl, m, idx, h.2.2, rfl⟩, h⟩

private lemma card_pairIdx (sub : SubParam ϱ) :
    Fintype.card (D.PairIdx sub) = D.numPairs sub := by
  let e : D.PairIdx sub ≃
      Σ (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : Fin (2 * 2 ^ ϱ)) (m : Fin A_param),
        Fin (if D.isFrozen v = false ∧ (D.greedyAssign sub v g sl.1 m).isSome = true
             then D.packHalfCount sub v g sl.1 m.1 else 0) :=
    { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1,
        ⟨t.1.2.2.2.2, by rw [if_pos ⟨t.2.1, t.2.2.1⟩]; exact t.2.2.2⟩⟩
      invFun := fun ⟨v, g, sl, m, idx⟩ =>
        have hcond : D.isFrozen v = false ∧ (D.greedyAssign sub v g sl.1 m).isSome = true := by
          by_contra hc; exact Nat.not_lt_zero idx.1 (Nat.lt_of_lt_of_eq idx.2 (if_neg hc))
        ⟨(v, g, sl, m, idx.1), hcond.1, hcond.2, Nat.lt_of_lt_of_eq idx.2 (if_pos hcond)⟩
      left_inv := fun ⟨⟨v, g, sl, m, idx⟩, _⟩ => rfl
      right_inv := fun ⟨v, g, sl, m, idx⟩ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  dsimp only [numPairs, numPairsCol]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun sl _ => ?_
  cases hv : D.isFrozen v
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
  · simp only [↓reduceIte, Bool.true_eq_false, false_and, Finset.sum_const_zero]

private noncomputable def branchEquiv (sub : SubParam ϱ) :
    Fin (numGad ^ D.numPairs sub) ≃ (D.PairIdx sub → Fin numGad) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, D.card_pairIdx sub])).symm

private lemma finset_sum_div_of_dvd {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ)
    (hd : 0 < d) (hdvd : ∀ x ∈ s, d ∣ f x) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by
  have h1 : d * (∑ x ∈ s, f x / d) = ∑ x ∈ s, f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => Nat.mul_div_cancel' (hdvd x hx)
  rw [← h1, Nat.mul_div_cancel_left _ hd]

private lemma actWidthAt_div_u (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) :
    D.actWidthAt v g i / u =
      ∑ aIdx : Fin Δ, match D.actInc v aIdx with
        | none => 0
        | some (e, isDst) => D.edgeWidthAt e isDst g i / u := by
  dsimp only [actWidthAt]
  rw [finset_sum_div_of_dvd _ _ u D.hu_pos]
  · refine Finset.sum_congr rfl fun aIdx _ => ?_
    cases D.actInc v aIdx <;> simp
  · intro aIdx _
    cases hopt : D.actInc v aIdx with
    | none => exact dvd_zero u
    | some p =>
        have hact : D.isActEdge p.1 = true :=
          ((D.hactInc_iff v hv p.1 p.2).mpr ⟨aIdx, hopt⟩).1
        dsimp only [Option.elim, edgeWidthAt]
        split_ifs <;> exact D.hact_dvd _ _ hact

private abbrev ThinHalfs (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) :=
  { hk : D.HalfKey //
    (D.hkOwner hk).1 = v ∧
    D.gOf (D.hkOwner hk).2 = g ∧
    D.hkOwnerThick sub hk = false ∧
    D.colSlotOf sub.1 v g (D.iOf (D.hkOwner hk).2) = sl ∧
    D.packIdx sub v g (D.iOf (D.hkOwner hk).2) = m }

private lemma card_thinHalfs (sub : SubParam ϱ) (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) :
    Fintype.card (D.ThinHalfs sub v g sl m) = D.packHalfCount sub v g sl m := by
  let S_i := Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
    D.isZeroAct v g i = false ∧ affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false ∧
    D.colSlotOf sub.1 v g i = sl ∧ D.packIdx sub v g i = m)
  let Dom := Σ (i : S_i) (aIdx : Fin Δ),
    Fin (match D.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i.1 / u)
  let toF : Dom → D.ThinHalfs sub v g sl m := fun ⟨⟨i, hi⟩, aIdx, k⟩ => by
    have hsome : (D.actInc v aIdx).isSome := by
      by_contra hns
      have hnone : D.actInc v aIdx = none := Option.not_isSome_iff_eq_none.mp hns
      exact Nat.not_lt_zero k.1 (Nat.lt_of_lt_of_eq k.2 (by rw [hnone]))
    set p := (D.actInc v aIdx).get hsome
    have hopt : D.actInc v aIdx = some p := (Option.some_get hsome).symm
    have hinc := (D.hactInc_iff v hv p.1 p.2).mpr ⟨aIdx, hopt⟩
    set xE : Fin μ → Bool := if p.2 then xorVec (D.xOf g i) (D.shift p.1) else D.xOf g i
    have hlt : k.1 < D.width p.1 xE / u :=
      Nat.lt_of_lt_of_eq k.2 (by rw [hopt]; dsimp only [edgeWidthAt, xE]; cases p.2 <;> rfl)
    let hk : D.HalfKey := ⟨(p.1, xE, p.2, k.1), hinc.1, hlt⟩
    have hown : D.hkOwner hk = (v, D.xOf g i) := by
      dsimp only [hkOwner, hk, xE]
      rcases p with ⟨e0, s0⟩; have h2 := hinc.2; dsimp only at h2 ⊢
      cases s0
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact Prod.ext h2 rfl
      · simp only [↓reduceIte, xorVec_self_right] at h2 ⊢; exact Prod.ext h2 rfl
    have hi_p := (Finset.mem_filter.mp hi).2
    refine ⟨hk, congrArg Prod.fst hown, by rw [hown]; exact D.gOf_xOf g i,
      by dsimp only [hkOwnerThick]; rw [hown, D.iOf_xOf g i]; exact hi_p.2.1,
      by rw [hown, D.iOf_xOf g i]; exact hi_p.2.2.1,
      by rw [hown, D.iOf_xOf g i]; exact hi_p.2.2.2⟩
  have hbij : Function.Bijective toF := by
    constructor
    · rintro ⟨⟨i₁, hi₁⟩, a₁, k₁⟩ ⟨⟨i₂, hi₂⟩, a₂, k₂⟩ heq
      have hhk : (toF ⟨⟨i₁, hi₁⟩, a₁, k₁⟩).1 = (toF ⟨⟨i₂, hi₂⟩, a₂, k₂⟩).1 := congrArg Subtype.val heq
      have hs1 : (D.actInc v a₁).isSome := by
        by_contra hns; exact Nat.not_lt_zero k₁.1 (Nat.lt_of_lt_of_eq k₁.2 (by rw [Option.not_isSome_iff_eq_none.mp hns]))
      have hs2 : (D.actInc v a₂).isSome := by
        by_contra hns; exact Nat.not_lt_zero k₂.1 (Nat.lt_of_lt_of_eq k₂.2 (by rw [Option.not_isSome_iff_eq_none.mp hns]))
      have ho1 : D.actInc v a₁ = some ((D.actInc v a₁).get hs1) := (Option.some_get hs1).symm
      have ho2 : D.actInc v a₂ = some ((D.actInc v a₂).get hs2) := (Option.some_get hs2).symm
      have hval := congrArg Subtype.val hhk
      dsimp only [toF] at hval
      have hp_eq : (D.actInc v a₁).get hs1 = (D.actInc v a₂).get hs2 :=
        Prod.ext (congrArg (fun t => t.1) hval) (congrArg (fun t => t.2.2.1) hval)
      have ha_eq : a₁ = a₂ := D.hactInc_inj v a₁ a₂ _ ho1 (ho2.trans (congrArg some hp_eq.symm))
      have hown1 : (D.hkOwner (toF ⟨⟨i₁, hi₁⟩, a₁, k₁⟩).1).2 = D.xOf g i₁ := by
        dsimp only [toF, hkOwner]; split_ifs <;> simp [xorVec_self_right]
      have hown2 : (D.hkOwner (toF ⟨⟨i₂, hi₂⟩, a₂, k₂⟩).1).2 = D.xOf g i₂ := by
        dsimp only [toF, hkOwner]; split_ifs <;> simp [xorVec_self_right]
      have hi_eq : i₁ = i₂ := by
        have hx : D.xOf g i₁ = D.xOf g i₂ := hown1.symm.trans ((congrArg (fun h => (D.hkOwner h).2) hhk).trans hown2)
        have := congrArg D.iOf hx; rwa [D.iOf_xOf, D.iOf_xOf] at this
      have hk_eq : k₁.1 = k₂.1 := congrArg (fun t => t.2.2.2) hval
      subst hi_eq; subst ha_eq
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))))
    · rintro ⟨hk, hv_eq, hg_eq, hth, hsl, hm⟩
      set i := D.iOf (D.hkOwner hk).2
      have hown_x : (D.hkOwner hk).2 = D.xOf g i := by rw [← hg_eq]; exact (D.xOf_gOf_iOf _).symm
      have hnz : D.isZeroAct v g i = false := by have h0 := D.hkOwner_not_zeroAct hk; rwa [hv_eq, hg_eq] at h0
      have hi_mem : i ∈ S_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hth, hsl, hm⟩
      have hinc_lhs : D.isActEdge hk.1.1 = true ∧ (if hk.1.2.2.1 then D.dst hk.1.1 = v else D.src hk.1.1 = v) := by
        refine ⟨hk.2.1, ?_⟩; dsimp only [hkOwner] at hv_eq; cases hside : hk.1.2.2.1 <;> simpa [hside] using hv_eq
      rcases (D.hactInc_iff v hv hk.1.1 hk.1.2.2.1).mp hinc_lhs with ⟨aIdx, hopt⟩
      have hx_eq : (if hk.1.2.2.1 then xorVec (D.xOf g i) (D.shift hk.1.1) else D.xOf g i) = hk.1.2.1 := by
        rw [← hown_x]; dsimp only [hkOwner]; cases hk.1.2.2.1 <;> simp [xorVec_self_right]
      have hklt : hk.1.2.2.2 <
          (match D.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i / u) := by
        rw [hopt]; dsimp only [edgeWidthAt]
        cases hside : hk.1.2.2.1
        · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hx_eq ⊢; rw [hx_eq]; exact hk.2.2
        · simp only [hside, ↓reduceIte] at hx_eq ⊢; rw [hx_eq]; exact hk.2.2
      refine ⟨⟨⟨i, hi_mem⟩, aIdx, ⟨hk.1.2.2.2, hklt⟩⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; dsimp only [toF]
      have hget : ∀ hs, (D.actInc v aIdx).get hs = (hk.1.1, hk.1.2.2.1) := fun hs =>
        Option.some_inj.mp ((Option.some_get hs).trans hopt)
      simp only [hget]; exact Prod.ext rfl (Prod.ext hx_eq (Prod.ext rfl rfl))
  rw [← Fintype.card_of_bijective hbij]
  simp only [Dom, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
  have hsum_att : (∑ x ∈ S_i.attach,
      ∑ aIdx : Fin Δ, match D.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g x.1 / u) =
      ∑ i ∈ S_i,
      ∑ aIdx : Fin Δ, match D.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i / u :=
    Finset.sum_attach (s := S_i) (f := fun i =>
      ∑ aIdx : Fin Δ, match D.actInc v aIdx with | none => 0 | some (e, isDst) => D.edgeWidthAt e isDst g i / u)
  rw [hsum_att]
  dsimp only [packHalfCount, S_i]
  exact Finset.sum_congr rfl fun i _ => (D.actWidthAt_div_u v hv g i).symm

private noncomputable def thinEquiv (sub : SubParam ϱ) (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl m : ℕ) :
    Fin (D.packHalfCount sub v g sl m) ≃ D.ThinHalfs sub v g sl m :=
  (Fintype.equivFinOfCardEq (D.card_thinHalfs sub v hv g sl m)).symm

private abbrev TTHalfs (sub : SubParam ϱ) (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ)
    (rIdx : Fin (K1Of Δ)) :=
  { hk : D.HalfKey //
    let α := sub.1; let φ := bitsToNat sub.2.1
    let aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
      have h := rIdx.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
    let rc : ℕ := rIdx.1 % K_rc (sAct Δ)
    (D.hkOwner hk).1 = v ∧
    D.gOf (D.hkOwner hk).2 = g ∧
    D.hkOwnerThick sub hk = true ∧
    D.colSlotOf α v g (D.iOf (D.hkOwner hk).2) = sl ∧
    D.actInc v aIdx = some (hk.1.1, hk.1.2.2.1) ∧
    bitParity ϱ (φ &&& (D.shiftLo hk.1.1).1) = false ∧
    ∃ j' p',
      applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl)
        (D.αPerm α (D.shiftLo hk.1.1)).1 rc = some (j', p') ∧
      ¬((D.hkOther hk).1 = v ∧ D.gOf (D.hkOther hk).2 = g ∧ colSlot j' p' = sl) ∧
      D.colSlotOf α (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) = colSlot j' p' ∧
      relCodeOf ϱ (sAct Δ)
        (D.colDepth α v g (D.iOf (D.hkOwner hk).2))
        (D.colDepth α (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2))
        ((D.αPerm α (D.iOf (D.hkOther hk).2)).1 >>>
          (ϱ - D.colDepth α (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2)))
        (D.αPerm α (D.shiftLo hk.1.1)).1 = rc }

private lemma hkOther_from_owner (hk : D.HalfKey) :
    let v' := if hk.1.2.2.1 then D.src hk.1.1 else D.dst hk.1.1
    D.hkOther hk = (v', xorVec (D.hkOwner hk).2 (D.shift hk.1.1)) := by
  dsimp only [hkOther, hkOwner]; cases hk.1.2.2.1 <;> simp [xorVec_self_right]

private lemma card_ttHalfs (sub : SubParam ϱ) (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) (rIdx : Fin (K1Of Δ)) :
    Fintype.card (D.TTHalfs sub v g sl rIdx) = D.ttHalfCount sub v g sl rIdx := by
  set α := sub.1; set φ := bitsToNat sub.2.1; set b₀ := sub.2.2
  set aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
    have h := rIdx.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
  set rc : ℕ := rIdx.1 % K_rc (sAct Δ)
  dsimp only [ttHalfCount]
  change Fintype.card (D.TTHalfs sub v g sl rIdx) =
    Option.elim (D.actInc v aIdx) 0 fun p =>
      let e := p.1; let isDst := p.2
      if bitParity ϱ (φ &&& (D.shiftLo e).1) = true then 0
      else
        let v' := if isDst then D.src e else D.dst e
        let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
        Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (D.αPerm α (D.shiftLo e)).1 rc)
          0 fun jp =>
            let sl' := colSlot jp.1 jp.2
            if v' = v ∧ g' = g ∧ sl' = sl then 0
            else
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                  D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = true ∧
                  D.colSlotOf α v g i = sl ∧
                  let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
                  D.colSlotOf α v' g' i' = sl' ∧
                  relCodeOf ϱ (sAct Δ) (D.colDepth α v g i) (D.colDepth α v' g' i')
                    ((D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i')) (D.αPerm α (D.shiftLo e)).1 = rc),
                (D.edgeWidthAt e isDst g i / u)
  by_cases hnone : D.actInc v aIdx = none
  · conv_rhs => rw [hnone]; dsimp only [Option.elim]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨hk, h⟩ => by have h5 := h.2.2.2.2.1; rw [hnone] at h5; nomatch h5⟩
  · rcases Option.ne_none_iff_exists'.mp hnone with ⟨⟨e, isDst⟩, hopt⟩
    conv_rhs => rw [hopt]; dsimp only [Option.elim]
    have hinc := (D.hactInc_iff v hv e isDst).mpr ⟨aIdx, hopt⟩
    cases hpar : bitParity ϱ (φ &&& (D.shiftLo e).1) with
    | true =>
        simp only [↓reduceIte, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨hk, h⟩ => ?_⟩
        have h5 := h.2.2.2.2.1; rw [hopt] at h5
        have heq : hk.1.1 = e := congrArg Prod.fst (Option.some.inj h5).symm
        have h6 := h.2.2.2.2.2.1; rw [heq, hpar] at h6; exact Bool.noConfusion h6
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        set v' := if isDst then D.src e else D.dst e
        set g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
        cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (D.αPerm α (D.shiftLo e)).1 rc with
        | none =>
            dsimp only [Option.elim]; rw [Fintype.card_eq_zero_iff]
            refine ⟨fun ⟨hk, h⟩ => ?_⟩
            have h5 := h.2.2.2.2.1; rw [hopt] at h5
            have heq : hk.1.1 = e := congrArg Prod.fst (Option.some.inj h5).symm
            rcases h.2.2.2.2.2.2 with ⟨j', p', hrc', _⟩
            rw [heq, hrc] at hrc'; nomatch hrc'
        | some jp =>
            rcases jp with ⟨j', p'⟩
            dsimp only
            set sl' := colSlot j' p'
            by_cases hsame : v' = v ∧ g' = g ∧ sl' = sl
            · rw [if_pos hsame, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨hk, h⟩ => ?_⟩
              have h5 := h.2.2.2.2.1; rw [hopt] at h5
              have hp_eq := (Option.some.inj h5).symm
              have heq : hk.1.1 = e := congrArg Prod.fst hp_eq
              have hseq : hk.1.2.2.1 = isDst := congrArg Prod.snd hp_eq
              rcases h.2.2.2.2.2.2 with ⟨j₂, p₂, hrc', hne, _⟩
              rw [heq, hrc] at hrc'; have hjp := Option.some.inj hrc'
              have hj2 : j₂ = j' := (congrArg Prod.fst hjp).symm
              have hp2 : p₂ = p' := (congrArg Prod.snd hjp).symm
              have hoth := D.hkOther_from_owner hk
              have hv'eq : (D.hkOther hk).1 = v' := by rw [hoth, heq, hseq]
              have hg'eq : D.gOf (D.hkOther hk).2 = g' := by
                rw [hoth, heq, D.gOf_xor_shift, h.2.1]
              rw [hv'eq, hg'eq, hj2, hp2] at hne; exact hne hsame
            · rw [if_neg hsame]
              let S_i := Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
                D.isZeroAct v g i = false ∧ affineColor ϱ φ b₀ i.1 = true ∧
                D.colSlotOf α v g i = sl ∧
                let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
                D.colSlotOf α v' g' i' = sl' ∧
                relCodeOf ϱ (sAct Δ) (D.colDepth α v g i) (D.colDepth α v' g' i')
                  ((D.αPerm α i').1 >>> (ϱ - D.colDepth α v' g' i'))
                  (D.αPerm α (D.shiftLo e)).1 = rc)
              let Dom := Σ i : S_i, Fin (D.edgeWidthAt e isDst g i.1 / u)
              let toF : Dom → D.TTHalfs sub v g sl rIdx := fun ⟨⟨i, hi⟩, k⟩ => by
                set xE : Fin μ → Bool := if isDst then xorVec (D.xOf g i) (D.shift e) else D.xOf g i
                have hlt : k.1 < D.width e xE / u :=
                  Nat.lt_of_lt_of_eq k.2 (by dsimp only [edgeWidthAt, xE]; cases isDst <;> rfl)
                let hk : D.HalfKey := ⟨(e, xE, isDst, k.1), hinc.1, hlt⟩
                have hown : D.hkOwner hk = (v, D.xOf g i) := by
                  dsimp only [hkOwner, hk, xE]
                  have h2 := hinc.2; cases isDst
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact Prod.ext h2 rfl
                  · simp only [↓reduceIte, xorVec_self_right] at h2 ⊢; exact Prod.ext h2 rfl
                have hoth : D.hkOther hk = (v', xorVec (D.xOf g i) (D.shift e)) := by
                  have := D.hkOther_from_owner hk; rwa [hown] at this
                set i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
                have hg_oth : D.gOf (D.hkOther hk).2 = g' := by rw [hoth, D.xOf_xor_shift, D.gOf_xOf]
                have hi_oth : D.iOf (D.hkOther hk).2 = i' := by rw [hoth, D.xOf_xor_shift, D.iOf_xOf]
                have hi_p := (Finset.mem_filter.mp hi).2
                refine ⟨hk, congrArg Prod.fst hown, by rw [hown]; exact D.gOf_xOf g i,
                  by dsimp only [hkOwnerThick]; rw [hown, D.iOf_xOf g i]; exact hi_p.2.1,
                  by rw [hown, D.iOf_xOf g i]; exact hi_p.2.2.1, hopt, hpar, j', p', hrc,
                  by rw [hg_oth, hoth]; exact hsame,
                  by rw [hg_oth, hi_oth, hoth]; exact hi_p.2.2.2.1,
                  by rw [hown, D.iOf_xOf g i, hg_oth, hi_oth, hoth]; exact hi_p.2.2.2.2⟩
              have hbij : Function.Bijective toF := by
                constructor
                · rintro ⟨⟨i₁, hi₁⟩, k₁⟩ ⟨⟨i₂, hi₂⟩, k₂⟩ heq
                  have hhk : (toF ⟨⟨i₁, hi₁⟩, k₁⟩).1 = (toF ⟨⟨i₂, hi₂⟩, k₂⟩).1 := congrArg Subtype.val heq
                  have hown1 : (D.hkOwner (toF ⟨⟨i₁, hi₁⟩, k₁⟩).1).2 = D.xOf g i₁ := by
                    dsimp only [toF, hkOwner]; cases isDst <;> simp [xorVec_self_right]
                  have hown2 : (D.hkOwner (toF ⟨⟨i₂, hi₂⟩, k₂⟩).1).2 = D.xOf g i₂ := by
                    dsimp only [toF, hkOwner]; cases isDst <;> simp [xorVec_self_right]
                  have hi_eq : i₁ = i₂ := by
                    have hx : D.xOf g i₁ = D.xOf g i₂ := hown1.symm.trans ((congrArg (fun h => (D.hkOwner h).2) hhk).trans hown2)
                    have := congrArg D.iOf hx; rwa [D.iOf_xOf, D.iOf_xOf] at this
                  have hk_eq : k₁.1 = k₂.1 := congrArg (fun h => h.1.2.2.2) hhk
                  subst hi_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
                · rintro ⟨hk, hv_eq, hg_eq, hth, hsl, hact_eq, _, j₂, p₂, hrc', _, hsl', hrel⟩
                  rw [hopt] at hact_eq
                  have hp_eq := (Option.some.inj hact_eq).symm
                  have heq : hk.1.1 = e := congrArg Prod.fst hp_eq
                  have hseq : hk.1.2.2.1 = isDst := congrArg Prod.snd hp_eq
                  rw [heq, hrc] at hrc'; have hjp := Option.some.inj hrc'
                  have hj2 : j₂ = j' := (congrArg Prod.fst hjp).symm
                  have hp2 : p₂ = p' := (congrArg Prod.snd hjp).symm
                  set i := D.iOf (D.hkOwner hk).2
                  have hown_x : (D.hkOwner hk).2 = D.xOf g i := by rw [← hg_eq]; exact (D.xOf_gOf_iOf _).symm
                  have hnz : D.isZeroAct v g i = false := by have h0 := D.hkOwner_not_zeroAct hk; rwa [hv_eq, hg_eq] at h0
                  have hoth := D.hkOther_from_owner hk
                  have hv'eq : (D.hkOther hk).1 = v' := by rw [hoth, heq, hseq]
                  have hg'eq : D.gOf (D.hkOther hk).2 = g' := by rw [hoth, heq, D.gOf_xor_shift, hg_eq]
                  set i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
                  have hi'eq : D.iOf (D.hkOther hk).2 = i' := by rw [hoth, heq, D.iOf_xor_shift]
                  have hi_mem : i ∈ S_i := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hth, hsl, ?_, ?_⟩
                    · rwa [hv'eq, hg'eq, hi'eq, hj2, hp2] at hsl'
                    · rwa [hv'eq, hg'eq, hi'eq, heq] at hrel
                  have hx_eq : (if isDst then xorVec (D.xOf g i) (D.shift e) else D.xOf g i) = hk.1.2.1 := by
                    rw [← hown_x, ← heq, ← hseq]; dsimp only [hkOwner]; cases hk.1.2.2.1 <;> simp [xorVec_self_right]
                  have hklt : hk.1.2.2.2 < D.edgeWidthAt e isDst g i / u := by
                    dsimp only [edgeWidthAt]
                    cases isDst
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hx_eq ⊢; rw [hx_eq, ← heq]; exact hk.2.2
                    · simp only [↓reduceIte] at hx_eq ⊢; rw [hx_eq, ← heq]; exact hk.2.2
                  refine ⟨⟨⟨i, hi_mem⟩, ⟨hk.1.2.2.2, hklt⟩⟩, ?_⟩
                  apply Subtype.ext; apply Subtype.ext; dsimp only [toF]
                  rcases hk with ⟨⟨e0, x0, s0, k0⟩, hhk⟩
                  dsimp only at heq hseq hx_eq ⊢; subst heq; subst hseq; rw [hx_eq]
              rw [← Fintype.card_of_bijective hbij]
              simp only [Dom, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
              exact Finset.sum_attach (s := S_i) (f := fun i => D.edgeWidthAt e isDst g i / u)

private noncomputable def ttEquiv (sub : SubParam ϱ) (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) (rIdx : Fin (K1Of Δ)) :
    Fin (D.ttHalfCount sub v g sl rIdx) ≃ D.TTHalfs sub v g sl rIdx :=
  (Fintype.equivFinOfCardEq (D.card_ttHalfs sub v hv g sl rIdx)).symm

private noncomputable def pairE₂ (sub : SubParam ϱ) (t : D.PairIdx sub) : D.HalfKey :=
  (D.thinEquiv sub t.1.1 t.2.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1.1 ⟨t.1.2.2.2.2, t.2.2.2⟩).1

private noncomputable def pairE₁ (G : SRGreedy D) (sub : SubParam ϱ) (t : D.PairIdx sub) : D.HalfKey :=
  let ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
  have hopt : D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1 = some ro :=
    (Option.some_get t.2.2.1).symm
  have hoff := (G.hgreedy_off sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.2.1 t.1.2.2.2.1 ro.1 ro.2 hopt).1
  (D.ttEquiv sub t.1.1 t.2.1 t.1.2.1 t.1.2.2.1.1 ro.1
    ⟨ro.2 + t.1.2.2.2.2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2.2.2 ro.2) hoff⟩).1

private lemma pairE₂_mem (sub : SubParam ϱ) (t : D.PairIdx sub) :
    (D.hkOwner (D.pairE₂ sub t)).1 = t.1.1 ∧
    D.gOf (D.hkOwner (D.pairE₂ sub t)).2 = t.1.2.1 ∧
    D.hkOwnerThick sub (D.pairE₂ sub t) = false ∧
    D.colSlotOf sub.1 t.1.1 t.1.2.1 (D.iOf (D.hkOwner (D.pairE₂ sub t)).2) = t.1.2.2.1.1 ∧
    D.packIdx sub t.1.1 t.1.2.1 (D.iOf (D.hkOwner (D.pairE₂ sub t)).2) = t.1.2.2.2.1.1 :=
  (D.thinEquiv sub t.1.1 t.2.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1.1 ⟨t.1.2.2.2.2, t.2.2.2⟩).2

private lemma pairE₁_mem (G : SRGreedy D) (sub : SubParam ϱ) (t : D.PairIdx sub) :
    let hk := D.pairE₁ G sub t
    let ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
    let aIdx : Fin Δ := ⟨ro.1.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
      have h := ro.1.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
    let rc : ℕ := ro.1.1 % K_rc (sAct Δ)
    (D.hkOwner hk).1 = t.1.1 ∧
    D.gOf (D.hkOwner hk).2 = t.1.2.1 ∧
    D.hkOwnerThick sub hk = true ∧
    D.colSlotOf sub.1 t.1.1 t.1.2.1 (D.iOf (D.hkOwner hk).2) = t.1.2.2.1.1 ∧
    D.actInc t.1.1 aIdx = some (hk.1.1, hk.1.2.2.1) ∧
    bitParity ϱ (bitsToNat sub.2.1 &&& (D.shiftLo hk.1.1).1) = false ∧
    ∃ j' p',
      applyRelCode ϱ (sAct Δ) (depthOfSlot t.1.2.2.1.1) (prefixOfSlot t.1.2.2.1.1)
        (D.αPerm sub.1 (D.shiftLo hk.1.1)).1 rc = some (j', p') ∧
      ¬((D.hkOther hk).1 = t.1.1 ∧ D.gOf (D.hkOther hk).2 = t.1.2.1 ∧ colSlot j' p' = t.1.2.2.1.1) ∧
      D.colSlotOf sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) = colSlot j' p' ∧
      relCodeOf ϱ (sAct Δ)
        (D.colDepth sub.1 t.1.1 t.1.2.1 (D.iOf (D.hkOwner hk).2))
        (D.colDepth sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2))
        ((D.αPerm sub.1 (D.iOf (D.hkOther hk).2)).1 >>>
          (ϱ - D.colDepth sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2)))
        (D.αPerm sub.1 (D.shiftLo hk.1.1)).1 = rc := by
  let ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
  have hopt : D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1 = some ro := (Option.some_get t.2.2.1).symm
  have hoff := (G.hgreedy_off sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.2.1 t.1.2.2.2.1 ro.1 ro.2 hopt).1
  exact (D.ttEquiv sub t.1.1 t.2.1 t.1.2.1 t.1.2.2.1.1 ro.1
    ⟨ro.2 + t.1.2.2.2.2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2.2.2 ro.2) hoff⟩).2

private lemma pairE_disj (G : SRGreedy D) (sub : SubParam ϱ) (t₁ t₂ : D.PairIdx sub) :
    D.pairE₁ G sub t₁ ≠ D.pairE₂ sub t₂ := by
  intro heq
  have h1 : D.hkOwnerThick sub (D.pairE₁ G sub t₁) = true := (D.pairE₁_mem G sub t₁).2.2.1
  have h2 : D.hkOwnerThick sub (D.pairE₂ sub t₂) = false := (D.pairE₂_mem sub t₂).2.2.1
  rw [heq, h2] at h1; exact Bool.noConfusion h1

private lemma pairE₂_inj (sub : SubParam ϱ) : Function.Injective (D.pairE₂ sub) := by
  intro t₁ t₂ heq
  have hp1 := (D.thinEquiv sub t₁.1.1 t₁.2.1 t₁.1.2.1 t₁.1.2.2.1.1 t₁.1.2.2.2.1.1 ⟨t₁.1.2.2.2.2, t₁.2.2.2⟩).2
  have hp2 := (D.thinEquiv sub t₂.1.1 t₂.2.1 t₂.1.2.1 t₂.1.2.2.1.1 t₂.1.2.2.2.1.1 ⟨t₂.1.2.2.2.2, t₂.2.2.2⟩).2
  dsimp only [pairE₂] at heq
  have hv : t₁.1.1 = t₂.1.1 := hp1.1.symm.trans ((congrArg (fun h => (D.hkOwner h).1) heq).trans hp2.1)
  have hg : t₁.1.2.1 = t₂.1.2.1 := hp1.2.1.symm.trans ((congrArg (fun h => D.gOf (D.hkOwner h).2) heq).trans hp2.2.1)
  rcases t₁ with ⟨⟨v1, g1, sl1, m1, k1⟩, h1⟩
  rcases t₂ with ⟨⟨v2, g2, sl2, m2, k2⟩, h2⟩
  dsimp only at hv hg hp1 hp2 heq; subst hv; subst hg
  have hsl : sl1 = sl2 := Fin.ext (hp1.2.2.2.1.symm.trans
    ((congrArg (fun h => D.colSlotOf sub.1 v1 g1 (D.iOf (D.hkOwner h).2)) heq).trans hp2.2.2.2.1))
  have hm : m1 = m2 := Fin.ext (hp1.2.2.2.2.symm.trans
    ((congrArg (fun h => D.packIdx sub v1 g1 (D.iOf (D.hkOwner h).2)) heq).trans hp2.2.2.2.2))
  subst hsl; subst hm
  have hk_eq := (D.thinEquiv sub v1 h1.1 g1 sl1.1 m1.1).injective (Subtype.ext heq)
  have hk : k1 = k2 := congrArg Fin.val hk_eq
  subst hk; rfl

private lemma pairE₁_inj (G : SRGreedy D) (sub : SubParam ϱ) : Function.Injective (D.pairE₁ G sub) := by
  intro t₁ t₂ heq
  set ro1 := (D.greedyAssign sub t₁.1.1 t₁.1.2.1 t₁.1.2.2.1.1 t₁.1.2.2.2.1).get t₁.2.2.1
  set ro2 := (D.greedyAssign sub t₂.1.1 t₂.1.2.1 t₂.1.2.2.1.1 t₂.1.2.2.2.1).get t₂.2.2.1
  have hopt1 : D.greedyAssign sub t₁.1.1 t₁.1.2.1 t₁.1.2.2.1.1 t₁.1.2.2.2.1 = some ro1 := (Option.some_get t₁.2.2.1).symm
  have hopt2 : D.greedyAssign sub t₂.1.1 t₂.1.2.1 t₂.1.2.2.1.1 t₂.1.2.2.2.1 = some ro2 := (Option.some_get t₂.2.2.1).symm
  have hoff1 := G.hgreedy_off sub t₁.1.1 t₁.1.2.1 t₁.1.2.2.1.1 t₁.2.1 t₁.1.2.2.2.1 ro1.1 ro1.2 hopt1
  have hoff2 := G.hgreedy_off sub t₂.1.1 t₂.1.2.1 t₂.1.2.2.1.1 t₂.2.1 t₂.1.2.2.2.1 ro2.1 ro2.2 hopt2
  have hp1 := (D.ttEquiv sub t₁.1.1 t₁.2.1 t₁.1.2.1 t₁.1.2.2.1.1 ro1.1
    ⟨ro1.2 + t₁.1.2.2.2.2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t₁.2.2.2 ro1.2) hoff1.1⟩).2
  have hp2 := (D.ttEquiv sub t₂.1.1 t₂.2.1 t₂.1.2.1 t₂.1.2.2.1.1 ro2.1
    ⟨ro2.2 + t₂.1.2.2.2.2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t₂.2.2.2 ro2.2) hoff2.1⟩).2
  dsimp only [pairE₁] at heq
  have hv : t₁.1.1 = t₂.1.1 := hp1.1.symm.trans ((congrArg (fun h => (D.hkOwner h).1) heq).trans hp2.1)
  have hg : t₁.1.2.1 = t₂.1.2.1 := hp1.2.1.symm.trans ((congrArg (fun h => D.gOf (D.hkOwner h).2) heq).trans hp2.2.1)
  rcases t₁ with ⟨⟨v1, g1, sl1, m1, k1⟩, h1⟩
  rcases t₂ with ⟨⟨v2, g2, sl2, m2, k2⟩, h2⟩
  dsimp only at hv hg hp1 hp2 heq ro1 ro2 hopt1 hopt2 hoff1 hoff2; subst hv; subst hg
  have hsl : sl1 = sl2 := Fin.ext (hp1.2.2.2.1.symm.trans
    ((congrArg (fun h => D.colSlotOf sub.1 v1 g1 (D.iOf (D.hkOwner h).2)) heq).trans hp2.2.2.2.1))
  subst hsl
  have ha_eq : ro1.1.1 / K_rc (sAct Δ) = ro2.1.1 / K_rc (sAct Δ) := by
    have hinc1 := hp1.2.2.2.2.1; have hinc2 := hp2.2.2.2.2.1
    rw [heq] at hinc1
    exact congrArg Fin.val (D.hactInc_inj v1 _ _ _ hinc1 hinc2)
  have hrc_eq : ro1.1.1 % K_rc (sAct Δ) = ro2.1.1 % K_rc (sAct Δ) := by
    rcases hp1.2.2.2.2.2.2 with ⟨_, _, _, _, _, hr1⟩
    rcases hp2.2.2.2.2.2.2 with ⟨_, _, _, _, _, hr2⟩
    rw [heq] at hr1; exact hr1.symm.trans hr2
  have hr_eq : ro1.1 = ro2.1 := Fin.ext (by
    rw [← Nat.div_add_mod ro1.1.1 (K_rc (sAct Δ)), ← Nat.div_add_mod ro2.1.1 (K_rc (sAct Δ)), ha_eq, hrc_eq])
  have hpos_eq : ro1.2 + k1 = ro2.2 + k2 := by
    have hidx : ∀ (r' : Fin (K1Of Δ)) (hr : r' = ro1.1)
        (a : Fin (D.ttHalfCount sub v1 g1 sl1.1 ro1.1)) (b : Fin (D.ttHalfCount sub v1 g1 sl1.1 r')),
        (D.ttEquiv sub v1 h1.1 g1 sl1.1 ro1.1 a).1 = (D.ttEquiv sub v1 h1.1 g1 sl1.1 r' b).1 →
        a.1 = b.1 := by
      intro r' hr a b hab; subst hr
      exact congrArg Fin.val ((D.ttEquiv sub v1 h1.1 g1 sl1.1 ro1.1).injective (Subtype.ext hab))
    exact hidx ro2.1 hr_eq.symm _ _ heq
  have hm_eq : m1 = m2 := by
    by_contra hne
    have hlt_or : m1.1 < m2.1 ∨ m2.1 < m1.1 := by
      have : m1.1 ≠ m2.1 := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hle : ro1.2 + D.packHalfCount sub v1 g1 sl1.1 m1.1 ≤ ro2.2 := by
        rw [hoff2.2, hoff1.2, ← hr_eq]
        have hsub : insert m1 (Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m1.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro1.1, o))) ⊆
            Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m2.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro1.1, o)) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with rfl | ⟨hjm, o, ho⟩
          · exact ⟨hlt, ro1.2, hopt1⟩
          · exact ⟨Nat.lt_trans hjm hlt, o, ho⟩
        have hnotmem : m1 ∉ Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m1.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro1.1, o)) := by
          simp
        calc (∑ j ∈ Finset.univ.filter (fun j : Fin A_param =>
                j.1 < m1.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro1.1, o)),
                D.packHalfCount sub v1 g1 sl1.1 j.1) + D.packHalfCount sub v1 g1 sl1.1 m1.1
            = ∑ j ∈ insert m1 (Finset.univ.filter (fun j : Fin A_param =>
                j.1 < m1.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro1.1, o))),
                D.packHalfCount sub v1 g1 sl1.1 j.1 := by rw [Finset.sum_insert hnotmem, Nat.add_comm]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have hk1_lt : k1 < D.packHalfCount sub v1 g1 sl1.1 m1.1 := h1.2.2
      omega
    · have hle : ro2.2 + D.packHalfCount sub v1 g1 sl1.1 m2.1 ≤ ro1.2 := by
        rw [hoff1.2, hoff2.2, hr_eq]
        have hsub : insert m2 (Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m2.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro2.1, o))) ⊆
            Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m1.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro2.1, o)) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with rfl | ⟨hjm, o, ho⟩
          · exact ⟨hlt, ro2.2, hopt2⟩
          · exact ⟨Nat.lt_trans hjm hlt, o, ho⟩
        have hnotmem : m2 ∉ Finset.univ.filter (fun j : Fin A_param =>
            j.1 < m2.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro2.1, o)) := by
          simp
        calc (∑ j ∈ Finset.univ.filter (fun j : Fin A_param =>
                j.1 < m2.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro2.1, o)),
                D.packHalfCount sub v1 g1 sl1.1 j.1) + D.packHalfCount sub v1 g1 sl1.1 m2.1
            = ∑ j ∈ insert m2 (Finset.univ.filter (fun j : Fin A_param =>
                j.1 < m2.1 ∧ ∃ o, D.greedyAssign sub v1 g1 sl1.1 j = some (ro2.1, o))),
                D.packHalfCount sub v1 g1 sl1.1 j.1 := by rw [Finset.sum_insert hnotmem, Nat.add_comm]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have hk2_lt : k2 < D.packHalfCount sub v1 g1 sl1.1 m2.1 := h2.2.2
      omega
  subst hm_eq
  have hro_eq : ro1 = ro2 := Option.some.inj (hopt1.symm.trans hopt2)
  have hk_eq : k1 = k2 := by rw [hro_eq] at hpos_eq; omega
  subst hk_eq; rfl

private noncomputable def takeCol (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : Fin (2 * 2 ^ ϱ)) (m : Fin A_param) : Bool :=
  let γ := D.branchEquiv sub b
  let rowSum :=
    ∑ t ∈ Finset.univ.filter (fun t : D.PairIdx sub =>
        t.1.1 = v ∧ t.1.2.1 = g ∧ t.1.2.2.1 = sl ∧ t.1.2.2.2.1 = m),
      ∑ i : Fin 4, D.bundles (γ t) (Fin.castAdd 4 i)
  let colSum :=
    ∑ t ∈ Finset.univ.filter (fun t : D.PairIdx sub =>
        t.1.1 = v ∧ t.1.2.1 = g ∧ t.1.2.2.1 = sl ∧ t.1.2.2.2.1 = m),
      ∑ i : Fin 4, D.bundles (γ t) (Fin.natAdd 4 i)
  decide (rowSum ≤ colSum)

private lemma takeCol_pack_outer_le (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : Fin (2 * 2 ^ ϱ)) (m : Fin A_param) :
    let γ := D.branchEquiv sub b
    let S := Finset.univ.filter (fun t : D.PairIdx sub =>
      t.1.1 = v ∧ t.1.2.1 = g ∧ t.1.2.2.1 = sl ∧ t.1.2.2.2.1 = m)
    let kept : ℕ :=
      if D.takeCol sub b v g sl m then
        ∑ t ∈ S, ∑ i : Fin 4, D.bundles (γ t) (Fin.castAdd 4 i)
      else
        ∑ t ∈ S, ∑ i : Fin 4, D.bundles (γ t) (Fin.natAdd 4 i)
    (kept : ℝ) ≤ lam * (b_gad : ℝ) * (S.card : ℝ) := by
  intro γ S kept
  set rowSum := ∑ t ∈ S, ∑ i : Fin 4, D.bundles (γ t) (Fin.castAdd 4 i)
  set colSum := ∑ t ∈ S, ∑ i : Fin 4, D.bundles (γ t) (Fin.natAdd 4 i)
  have hsum : (rowSum : ℝ) + (colSum : ℝ) ≤ 2 * lam * (b_gad : ℝ) * (S.card : ℝ) := by
    have h8 : ∀ γ0 : Fin numGad,
        (∑ i : Fin 4, (D.bundles γ0 (Fin.castAdd 4 i) : ℝ)) +
        (∑ i : Fin 4, (D.bundles γ0 (Fin.natAdd 4 i) : ℝ)) =
        ∑ e : Fin 8, (D.bundles γ0 e : ℝ) := fun γ0 =>
      (Fin.sum_univ_add (a := 4) (b := 4) (f := fun e : Fin (4 + 4) => (D.bundles γ0 e : ℝ))).symm
    calc (rowSum : ℝ) + (colSum : ℝ)
        = ∑ t ∈ S, ((∑ i : Fin 4, (D.bundles (γ t) (Fin.castAdd 4 i) : ℝ)) +
            (∑ i : Fin 4, (D.bundles (γ t) (Fin.natAdd 4 i) : ℝ))) := by
          simp only [rowSum, colSum, Nat.cast_sum, Finset.sum_add_distrib]
      _ = ∑ t ∈ S, ∑ e : Fin 8, (D.bundles (γ t) e : ℝ) :=
          Finset.sum_congr rfl fun t _ => h8 (γ t)
      _ ≤ ∑ _t ∈ S, (2 * lam * (b_gad : ℝ)) :=
          Finset.sum_le_sum fun t _ => D.hbundles_sum (γ t)
      _ = 2 * lam * (b_gad : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  dsimp only [kept]
  by_cases hrc : rowSum ≤ colSum
  · have htc : D.takeCol sub b v g sl m = true := decide_eq_true hrc
    rw [if_pos htc]
    have hrcR : (rowSum : ℝ) ≤ (colSum : ℝ) := Nat.cast_le.mpr hrc
    linarith
  · have htc : D.takeCol sub b v g sl m = false := decide_eq_false hrc
    rw [if_neg (by rw [htc]; exact Bool.false_ne_true)]
    have hrcR : (colSum : ℝ) ≤ (rowSum : ℝ) := Nat.cast_le.mpr (by omega)
    linarith

private noncomputable def cellOfIn (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v : Fin H) (x : Fin μ → Bool) : Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  let g := D.gOf x; let i := D.iOf x; let sl := D.colSlotOf sub.1 v g i
  if D.isZeroAct v g i then
    (mkHostPos (H := H) (ϱ := ϱ) v (2 * 2 ^ ϱ + (D.αPerm sub.1 i).1), D.highBits x)
  else if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false then
    let m := D.packIdx sub v g i
    if hsm : sl < 2 * 2 ^ ϱ ∧ m < A_param then
      Option.elim (D.greedyAssign sub v g sl ⟨m, hsm.2⟩)
        (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x)
        fun ro =>
          if D.takeCol sub b v g ⟨sl, hsm.1⟩ ⟨m, hsm.2⟩ then
            Option.elim (D.slotTarget sub.1 v g sl ro.1)
              (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x)
              fun tgt => (mkHostPos (H := H) (ϱ := ϱ) tgt.1 tgt.2.2, natToBits tgt.2.1.1)
          else (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x)
    else (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x)
  else (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x)

private lemma cellOfIn_thick (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v : Fin H) (x : Fin μ → Bool)
    (hnz : D.isZeroAct v (D.gOf x) (D.iOf x) = false)
    (hth : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf x).1 = true) :
    D.cellOfIn sub b v x =
      (mkHostPos (H := H) (ϱ := ϱ) v (D.colSlotOf sub.1 v (D.gOf x) (D.iOf x)), D.highBits x) := by
  dsimp only [cellOfIn]; rw [hnz, hth]; simp

private lemma pairE₁_other_props (G : SRGreedy D) (sub : SubParam ϱ) (t : D.PairIdx sub) :
    let hk := D.pairE₁ G sub t
    let ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
    D.hkOwnerThick sub hk = true ∧
    affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOther hk).2).1 = true ∧
    D.isZeroAct (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) = false ∧
    D.slotTarget sub.1 t.1.1 t.1.2.1 t.1.2.2.1.1 ro.1 =
      some ((D.hkOther hk).1, D.gOf (D.hkOther hk).2,
        D.colSlotOf sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2)) ∧
    ¬((D.hkOther hk).1 = t.1.1 ∧ D.gOf (D.hkOther hk).2 = t.1.2.1 ∧
      D.colSlotOf sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) = t.1.2.2.1.1) := by
  have hp := D.pairE₁_mem G sub t
  set hk := D.pairE₁ G sub t
  set ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
  have hown_th : D.hkOwnerThick sub hk = true := hp.2.2.1
  have hpar : bitParity ϱ (bitsToNat sub.2.1 &&& (D.shiftLo hk.1.1).1) = false := hp.2.2.2.2.2.1
  have hoth := D.hkOther_from_owner hk
  have hi_oth : (D.iOf (D.hkOther hk).2).1 = (D.iOf (D.hkOwner hk).2).1 ^^^ (D.shiftLo hk.1.1).1 := by
    rw [hoth, D.iOf_xor_shift]
  have hoth_th : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOther hk).2).1 = true := by
    rw [hi_oth, affineColor_xor, hpar, Bool.xor_false]; exact hown_th
  have hoth_nz : D.isZeroAct (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) = false := by
    dsimp only [isZeroAct]; rw [D.hkOther_active hk, D.xOf_gOf_iOf]
    simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
    have hw := D.hk_width_pos hk
    dsimp only [hkOther]; cases hside : hk.1.2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := Finset.single_le_sum
        (s := Finset.univ.filter (fun e => D.dst e = D.dst hk.1.1))
        (f := fun e => D.width e (xorVec (xorVec hk.1.2.1 (D.shift hk.1.1)) (D.shift e)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ hk.1.1, rfl⟩)
      rw [xorVec_self_right] at h1
      have : D.width hk.1.1 hk.1.2.1 ≤ D.inWidth (D.dst hk.1.1) (xorVec hk.1.2.1 (D.shift hk.1.1)) := h1
      omega
    · simp only [↓reduceIte]
      have h1 : D.width hk.1.1 hk.1.2.1 ≤ D.outWidth (D.src hk.1.1) hk.1.2.1 :=
        Finset.single_le_sum (s := Finset.univ.filter (fun e => D.src e = D.src hk.1.1))
          (f := fun e => D.width e hk.1.2.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ hk.1.1, rfl⟩)
      omega
  rcases hp.2.2.2.2.2.2 with ⟨j', p', hrc, hne, hsl', _⟩
  refine ⟨hown_th, hoth_th, hoth_nz, ?_, ?_⟩
  · dsimp only [slotTarget]; rw [hp.2.2.2.2.1]; dsimp only [Option.elim]
    rw [hrc]; dsimp only [Option.elim]; congr 1
    refine Prod.ext (by rw [hoth]) (Prod.ext ?_ hsl'.symm)
    rw [hoth, D.gOf_xor_shift, hp.2.1]
  · rwa [hsl']

private lemma pairE₂_cellOfIn (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (t : D.PairIdx sub) :
    D.cellOfIn sub b (D.hkUEnd sub (D.pairE₂ sub t)).1 (D.hkUEnd sub (D.pairE₂ sub t)).2 =
      if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
        D.cellOfIn sub b (D.hkUEnd sub (D.pairE₁ G sub t)).1 (D.hkUEnd sub (D.pairE₁ G sub t)).2
      else
        D.cellOfIn sub b (D.hkVEnd sub (D.pairE₁ G sub t)).1 (D.hkVEnd sub (D.pairE₁ G sub t)).2 := by
  set hk2 := D.pairE₂ sub t
  set hk1 := D.pairE₁ G sub t
  have hp2 := D.pairE₂_mem sub t
  have hp1 := D.pairE₁_mem G sub t
  have hu2 : D.hkUEnd sub hk2 = D.hkOwner hk2 := by dsimp only [hkUEnd]; rw [hp2.2.2.1]; rfl
  have hp1_oth := D.pairE₁_other_props G sub t
  have hu1 : D.hkUEnd sub hk1 = D.hkOther hk1 := by dsimp only [hkUEnd]; rw [hp1_oth.1]; rfl
  have hv1 : D.hkVEnd sub hk1 = D.hkOwner hk1 := by dsimp only [hkVEnd]; rw [hp1_oth.1]; rfl
  set ro := (D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1).get t.2.2.1
  have hopt : D.greedyAssign sub t.1.1 t.1.2.1 t.1.2.2.1.1 t.1.2.2.2.1 = some ro := (Option.some_get t.2.2.1).symm
  have hcell_v1 : D.cellOfIn sub b (D.hkVEnd sub hk1).1 (D.hkVEnd sub hk1).2 =
      (mkHostPos (H := H) (ϱ := ϱ) t.1.1 t.1.2.2.1.1, natToBits t.1.2.1.1) := by
    rw [hv1, D.cellOfIn_thick sub b _ _ (D.hkOwner_not_zeroAct hk1) hp1_oth.1, hp1.1, hp1.2.1, hp1.2.2.2.1]
    congr 1; rw [← hp1.2.1]; exact (natToBits_bitsToNat _).symm
  have hcell_u1 : D.cellOfIn sub b (D.hkUEnd sub hk1).1 (D.hkUEnd sub hk1).2 =
      (mkHostPos (H := H) (ϱ := ϱ) (D.hkOther hk1).1
        (D.colSlotOf sub.1 (D.hkOther hk1).1 (D.gOf (D.hkOther hk1).2) (D.iOf (D.hkOther hk1).2)),
       natToBits (D.gOf (D.hkOther hk1).2).1) := by
    rw [hu1, D.cellOfIn_thick sub b _ _ hp1_oth.2.2.1 hp1_oth.2.1]
    congr 1; exact (natToBits_bitsToNat _).symm
  rw [hu2, hcell_u1, hcell_v1]
  dsimp only [cellOfIn]
  rw [D.hkOwner_not_zeroAct hk2]
  have hth2 : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOwner hk2).2).1 = false := hp2.2.2.1
  rw [hth2]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsm_raw : D.colSlotOf sub.1 (D.hkOwner hk2).1 (D.gOf (D.hkOwner hk2).2) (D.iOf (D.hkOwner hk2).2) < 2 * 2 ^ ϱ ∧
      D.packIdx sub (D.hkOwner hk2).1 (D.gOf (D.hkOwner hk2).2) (D.iOf (D.hkOwner hk2).2) < A_param := by
    rw [hp2.1, hp2.2.1, hp2.2.2.2.1, hp2.2.2.2.2]; exact ⟨t.1.2.2.1.2, t.1.2.2.2.1.2⟩
  rw [dif_pos hsm_raw]
  dsimp only [hk2]
  simp only [hp2.1, hp2.2.1, hp2.2.2.2.1, hp2.2.2.2.2, Fin.eta, hopt, Option.elim]
  cases htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; rw [← hp2.2.1]; exact (natToBits_bitsToNat _).symm
  · simp only [↓reduceIte]; rw [hp1_oth.2.2.2.1]

private noncomputable def siteDest (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (t : D.PairIdx sub) (s : Fin 6) :
    Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  let tc := D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
  match s.1 with
  | 0 => D.cellOfIn sub b (D.hkUEnd sub (D.pairE₁ G sub t)).1 (D.hkUEnd sub (D.pairE₁ G sub t)).2
  | 1 => D.cellOfIn sub b (D.hkVEnd sub (D.pairE₁ G sub t)).1 (D.hkVEnd sub (D.pairE₁ G sub t)).2
  | 2 => D.cellOfIn sub b (D.hkUEnd sub (D.pairE₂ sub t)).1 (D.hkUEnd sub (D.pairE₂ sub t)).2
  | 3 => D.cellOfIn sub b (D.hkVEnd sub (D.pairE₂ sub t)).1 (D.hkVEnd sub (D.pairE₂ sub t)).2
  | 4 => if tc then D.cellOfIn sub b (D.hkVEnd sub (D.pairE₂ sub t)).1 (D.hkVEnd sub (D.pairE₂ sub t)).2
         else D.cellOfIn sub b (D.hkVEnd sub (D.pairE₁ G sub t)).1 (D.hkVEnd sub (D.pairE₁ G sub t)).2
  | _ => if tc then D.cellOfIn sub b (D.hkUEnd sub (D.pairE₁ G sub t)).1 (D.hkUEnd sub (D.pairE₁ G sub t)).2
         else D.cellOfIn sub b (D.hkVEnd sub (D.pairE₂ sub t)).1 (D.hkVEnd sub (D.pairE₂ sub t)).2

private lemma siteDest_row_internal (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (t : D.PairIdx sub)
    (htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = false) (i : Fin 4) :
    D.siteDest G sub b t (E_perm (Fin.castAdd 4 i)).1 =
      D.siteDest G sub b t (E_perm (Fin.castAdd 4 i)).2 := by
  have h2 := D.pairE₂_cellOfIn G sub b t; rw [htc] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  fin_cases i <;> simp [E_perm, siteDest, htc, h2]

private lemma siteDest_col_internal (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (t : D.PairIdx sub)
    (htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = true) (i : Fin 4) :
    D.siteDest G sub b t (E_perm (Fin.natAdd 4 i)).1 =
      D.siteDest G sub b t (E_perm (Fin.natAdd 4 i)).2 := by
  have h2 := D.pairE₂_cellOfIn G sub b t; rw [htc] at h2; simp only [↓reduceIte] at h2
  fin_cases i <;> simp [E_perm, siteDest, htc, h2]

private lemma cellOfIn_active (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v : Fin H) (x : Fin μ → Bool) (hv : D.isFrozen v = false) :
    D.isFrozen (originPos (D.cellOfIn sub b v x).1) = false := by
  dsimp only [cellOfIn]
  by_cases h0 : D.isZeroAct v (D.gOf x) (D.iOf x) = true
  · rw [if_pos h0, originPos_mkHostPos]; exact hv
  · rw [if_neg h0]
    by_cases h1 : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf x).1 = false
    · rw [if_pos h1]
      by_cases h2 : D.colSlotOf sub.1 v (D.gOf x) (D.iOf x) < 2 * 2 ^ ϱ ∧
          D.packIdx sub v (D.gOf x) (D.iOf x) < A_param
      · rw [dif_pos h2]
        cases hga : D.greedyAssign sub v (D.gOf x) (D.colSlotOf sub.1 v (D.gOf x) (D.iOf x))
            ⟨D.packIdx sub v (D.gOf x) (D.iOf x), h2.2⟩ with
        | none => dsimp only [Option.elim]; rw [originPos_mkHostPos]; exact hv
        | some ro =>
            dsimp only [Option.elim]
            by_cases htc : D.takeCol sub b v (D.gOf x)
                ⟨D.colSlotOf sub.1 v (D.gOf x) (D.iOf x), h2.1⟩
                ⟨D.packIdx sub v (D.gOf x) (D.iOf x), h2.2⟩ = true
            · rw [if_pos htc]
              cases hst : D.slotTarget sub.1 v (D.gOf x) (D.colSlotOf sub.1 v (D.gOf x) (D.iOf x)) ro.1 with
              | none => dsimp only [Option.elim]; rw [originPos_mkHostPos]; exact hv
              | some tgt =>
                  rcases tgt with ⟨v', g', sl'⟩
                  dsimp only [Option.elim]
                  rw [originPos_mkHostPos]
                  dsimp only [slotTarget] at hst
                  cases hinc : D.actInc v ⟨ro.1.1 / K_rc (sAct Δ), _⟩ with
                  | none => rw [hinc] at hst; dsimp only [Option.elim] at hst; nomatch hst
                  | some p =>
                      rw [hinc] at hst; dsimp only [Option.elim] at hst
                      have ha := ((D.hactInc_iff v hv p.1 p.2).mpr ⟨_, hinc⟩).1
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
                      cases hrc : applyRelCode ϱ (sAct Δ) _ _ _ _ with
                      | none => rw [hrc] at hst; dsimp only [Option.elim] at hst; nomatch hst
                      | some jp =>
                          rw [hrc] at hst; dsimp only [Option.elim] at hst
                          have hv' : v' = if p.2 then D.src p.1 else D.dst p.1 :=
                            (congrArg Prod.fst (Option.some.inj hst)).symm
                          rw [hv']; cases p.2 <;> simp [ha]
            · rw [if_neg htc, originPos_mkHostPos]; exact hv
      · rw [dif_neg h2, originPos_mkHostPos]; exact hv
    · rw [if_neg h1, originPos_mkHostPos]; exact hv

private def stepAct1 (α : Fin (2 ^ ϱ - 1)) (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
    (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) : Option (Fin H × ℕ × (Fin (μ - ϱ) → Bool)) :=
  let v := st.1; let sl := st.2.1; let sh := st.2.2
  if D.isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
  else Option.elim oa
    (if rc.1 = 0 then some (v, sl, sh) else none)
    fun aIdx =>
      Option.elim (D.actInc v aIdx) none fun p =>
        let e := p.1; let isDst := p.2
        let v' := if isDst then D.src e else D.dst e
        Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (D.αPerm α (D.shiftLo e)).1 rc.1)
          none fun jp =>
            if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
              some (v', colSlot jp.1 jp.2, xorVec sh (D.highBits (D.shift e)))
            else none

private lemma stepAct1_idle (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (sl : ℕ) (sh : Fin (μ - ϱ) → Bool)
    (hv : D.isFrozen v = false) (hsl : sl < 2 * 2 ^ ϱ - 1) :
    D.stepAct1 α (v, sl, sh) none ⟨0, K_rc_pos _⟩ = some (v, sl, sh) := by
  dsimp only [stepAct1]; rw [if_neg (by simp [hv, hsl])]; rfl

private lemma stepAct1_of_actEdge (α : Fin (2 ^ ϱ - 1)) (e : Fin E) (hact : D.isActEdge e = true)
    (isDst : Bool) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) (sh : Fin (μ - ϱ) → Bool) :
    let v₁ := if isDst then D.dst e else D.src e
    let v₂ := if isDst then D.src e else D.dst e
    let g₂ : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩
    let i₂ : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
    ∃ (aIdx : Fin Δ) (rc : Fin (K_rc (sAct Δ))),
      D.stepAct1 α (v₁, D.colSlotOf α v₁ g i, sh) (some aIdx) rc =
        some (v₂, D.colSlotOf α v₂ g₂ i₂, xorVec sh (D.highBits (D.shift e))) := by
  intro v₁ v₂ g₂ i₂
  have hact' := hact; dsimp only [isActEdge] at hact'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact'
  have hv1 : D.isFrozen v₁ = false := by dsimp only [v₁]; cases isDst <;> simp [hact']
  have hsl1 : D.colSlotOf α v₁ g i < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt α v₁ g i
  have hinc_lhs : D.isActEdge e = true ∧ (if isDst then D.dst e = v₁ else D.src e = v₁) :=
    ⟨hact, by dsimp only [v₁]; cases isDst <;> rfl⟩
  rcases (D.hactInc_iff v₁ hv1 e isDst).mp hinc_lhs with ⟨aIdx, hopt⟩
  have hnt : (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) = false := by rw [hact'.1, hact'.2]; rfl
  have hdiff : D.colDepth α v₁ g i ≤ D.colDepth α v₂ g₂ i₂ + sAct Δ ∧
      D.colDepth α v₂ g₂ i₂ ≤ D.colDepth α v₁ g i + sAct Δ := by
    cases isDst
    · have hst := D.hcolStep α e g i
      change D.colDepth α (D.src e) g i ≤ D.colDepth α (D.dst e) g₂ i₂ + edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth α (D.dst e) g₂ i₂ ≤ D.colDepth α (D.src e) g i + edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [hnt] at hst; exact hst
    · have hst := D.hcolStep α e g₂ i₂
      have hg2 : (⟨g₂.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g₂.2 (D.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g := by
        ext; dsimp only [g₂]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hi2 : (⟨i₂.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i₂.2 (D.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i := by
        ext; dsimp only [i₂]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      change D.colDepth α (D.src e) g₂ i₂ ≤ D.colDepth α (D.dst e)
          ⟨g₂.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g₂.2 (D.shiftHi e).2⟩
          ⟨i₂.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i₂.2 (D.shiftLo e).2⟩ +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth α (D.dst e)
          ⟨g₂.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g₂.2 (D.shiftHi e).2⟩
          ⟨i₂.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i₂.2 (D.shiftLo e).2⟩ ≤
          D.colDepth α (D.src e) g₂ i₂ + edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [hg2, hi2, hnt] at hst
      exact ⟨hst.2, hst.1⟩
  set j₁ := D.colDepth α v₁ g i
  set j₂ := D.colDepth α v₂ g₂ i₂
  set p₂ := (D.αPerm α i₂).1 >>> (ϱ - j₂)
  set rcVal := relCodeOf ϱ (sAct Δ) j₁ j₂ p₂ (D.αPerm α (D.shiftLo e)).1
  have hrclt : rcVal < K_rc (sAct Δ) := relCodeOf_lt_K_rc hdiff.1 hdiff.2
  refine ⟨aIdx, ⟨rcVal, hrclt⟩, ?_⟩
  dsimp only [stepAct1]; rw [if_neg (by simp [hv1, hsl1])]; dsimp only [Option.elim]
  rw [hopt]; dsimp only [Option.elim]
  rw [D.depthOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf]
  have hp2_eq : p₂ = ((D.αPerm α i).1 ^^^ (D.αPerm α (D.shiftLo e)).1) >>> (ϱ - j₂) := by
    dsimp only [p₂, i₂]; rw [D.hα_lin]
  have happ : applyRelCode ϱ (sAct Δ) j₁ ((D.αPerm α i).1 >>> (ϱ - j₁))
      (D.αPerm α (D.shiftLo e)).1 rcVal = some (j₂, p₂) := by
    dsimp only [rcVal]; rw [hp2_eq]
    exact applyRelCode_relCodeOf (D.hcolLoad α v₁ g i).1 (D.hcolLoad α v₂ g₂ i₂).1 hdiff.1 hdiff.2
  rw [happ]; dsimp only [Option.elim]
  have hj2 := (D.hcolLoad α v₂ g₂ i₂).1
  have hp2_lt : p₂ < 2 ^ j₂ := by
    dsimp only [p₂]; rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (ϱ - j₂) * 2 ^ j₂ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact (D.αPerm α i₂).2
  rw [if_pos ⟨hj2, hp2_lt⟩]; rfl

private lemma cellOfIn_stepAct1_both (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v : Fin H) (x : Fin μ → Bool)
    (hv : D.isFrozen v = false) (hnz : D.isZeroAct v (D.gOf x) (D.iOf x) = false) :
    let g := D.gOf x; let i := D.iOf x; let sl := D.colSlotOf sub.1 v g i
    ∃ (v_c : Fin H) (g_c : Fin (2 ^ (μ - ϱ))) (sl_c : ℕ),
      D.isFrozen v_c = false ∧ sl_c < 2 * 2 ^ ϱ - 1 ∧
      D.cellOfIn sub b v x = (mkHostPos (H := H) (ϱ := ϱ) v_c sl_c, natToBits g_c.1) ∧
      (∀ sh : Fin (μ - ϱ) → Bool,
        ∃ (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))),
          D.stepAct1 sub.1 (v, sl, sh) oa rc =
            some (v_c, sl_c, xorVec sh (xorVec (D.highBits x) (natToBits g_c.1)))) ∧
      (∀ sh : Fin (μ - ϱ) → Bool,
        ∃ (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))),
          D.stepAct1 sub.1 (v_c, sl_c, sh) oa rc =
            some (v, sl, xorVec sh (xorVec (natToBits g_c.1) (D.highBits x)))) ∧
      (v_c = v ∨ ∃ e : Fin E, (D.src e = v_c ∧ D.dst e = v) ∨ (D.dst e = v_c ∧ D.src e = v)) := by
  set g := D.gOf x; set i := D.iOf x; set sl := D.colSlotOf sub.1 v g i
  have hsl : sl < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt sub.1 v g i
  have hstay : ∃ (v_c : Fin H) (g_c : Fin (2 ^ (μ - ϱ))) (sl_c : ℕ),
      D.isFrozen v_c = false ∧ sl_c < 2 * 2 ^ ϱ - 1 ∧
      (mkHostPos (H := H) (ϱ := ϱ) v sl, D.highBits x) =
        (mkHostPos (H := H) (ϱ := ϱ) v_c sl_c, natToBits g_c.1) ∧
      (∀ sh, ∃ oa rc, D.stepAct1 sub.1 (v, sl, sh) oa rc =
        some (v_c, sl_c, xorVec sh (xorVec (D.highBits x) (natToBits g_c.1)))) ∧
      (∀ sh, ∃ oa rc, D.stepAct1 sub.1 (v_c, sl_c, sh) oa rc =
        some (v, sl, xorVec sh (xorVec (natToBits g_c.1) (D.highBits x)))) ∧
      (v_c = v ∨ ∃ e : Fin E, (D.src e = v_c ∧ D.dst e = v) ∨ (D.dst e = v_c ∧ D.src e = v)) := by
    refine ⟨v, g, sl, hv, hsl, Prod.ext rfl (natToBits_bitsToNat _).symm, ?_, ?_, Or.inl rfl⟩
    · intro sh; refine ⟨none, ⟨0, K_rc_pos _⟩, ?_⟩
      rw [D.stepAct1_idle sub.1 v sl sh hv hsl]
      congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [show natToBits g.1 = D.highBits x from natToBits_bitsToNat _, xorVec_self, xorVec_false_right]
    · intro sh; refine ⟨none, ⟨0, K_rc_pos _⟩, ?_⟩
      rw [D.stepAct1_idle sub.1 v sl sh hv hsl]
      congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [show natToBits g.1 = D.highBits x from natToBits_bitsToNat _, xorVec_self, xorVec_false_right]
  dsimp only [cellOfIn]; rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hth : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false
  · rw [if_pos hth]
    have hsm : sl < 2 * 2 ^ ϱ ∧ D.packIdx sub v g i < A_param := ⟨by omega, G.hpack_lt sub v g i hv hnz⟩
    rw [dif_pos hsm]
    cases hga : D.greedyAssign sub v g sl ⟨D.packIdx sub v g i, hsm.2⟩ with
    | none => exact hstay
    | some ro =>
        dsimp only [Option.elim]
        by_cases htc : D.takeCol sub b v g ⟨sl, hsm.1⟩ ⟨D.packIdx sub v g i, hsm.2⟩ = true
        · rw [if_pos htc]
          cases hst : D.slotTarget sub.1 v g sl ro.1 with
          | none => exact hstay
          | some tgt =>
              rcases tgt with ⟨v_c, g_c, sl_c⟩
              dsimp only [Option.elim]
              dsimp only [slotTarget] at hst
              set aIdx : Fin Δ := ⟨ro.1.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
                have h := ro.1.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
              set rc : ℕ := ro.1.1 % K_rc (sAct Δ)
              cases hinc : D.actInc v aIdx with
              | none => rw [hinc] at hst; dsimp only [Option.elim] at hst; nomatch hst
              | some p =>
                  rcases p with ⟨e, isDst⟩
                  rw [hinc] at hst; dsimp only [Option.elim] at hst
                  cases hrc : applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl)
                      (D.αPerm sub.1 (D.shiftLo e)).1 rc with
                  | none => rw [hrc] at hst; dsimp only [Option.elim] at hst; nomatch hst
                  | some jp =>
                      rw [hrc] at hst; dsimp only [Option.elim] at hst
                      have htgt := Option.some.inj hst
                      have hv_c_eq : v_c = if isDst then D.src e else D.dst e := (congrArg Prod.fst htgt).symm
                      have hg_c_eq : g_c = ⟨g.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g.2 (D.shiftHi e).2⟩ :=
                        (congrArg (fun q => q.2.1) htgt).symm
                      have hsl_c_eq : sl_c = colSlot jp.1 jp.2 := (congrArg (fun q => q.2.2) htgt).symm
                      have hinc_p := (D.hactInc_iff v hv e isDst).mpr ⟨aIdx, hinc⟩
                      have hact_e := hinc_p.1
                      have hact_e' := hact_e
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact_e'
                      have hvc_act : D.isFrozen v_c = false := by
                        rw [hv_c_eq]; cases isDst <;> simp [hact_e']
                      -- Check `jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1` from `applyRelCode` directly!
                      have hjp_valid : jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 := by
                        have hj1 := (D.hcolLoad sub.1 v g i).1
                        have hd1 : depthOfSlot sl = D.colDepth sub.1 v g i := D.depthOfSlot_colSlotOf sub.1 v g i
                        have hp1 : prefixOfSlot sl = (D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i) :=
                          D.prefixOfSlot_colSlotOf sub.1 v g i
                        rw [hd1, hp1] at hrc
                        unfold applyRelCode at hrc
                        by_cases hrc1 : rc ≤ sAct Δ
                        · rw [if_pos hrc1] at hrc
                          by_cases hrc2 : rc ≤ D.colDepth sub.1 v g i
                          · rw [if_pos hrc2] at hrc
                            have hjp' := Option.some.inj hrc
                            have hj' : jp.1 = D.colDepth sub.1 v g i - rc := (congrArg Prod.fst hjp').symm
                            have hp' : jp.2 = (((D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i)) ^^^
                                ((D.αPerm sub.1 (D.shiftLo e)).1 >>> (ϱ - D.colDepth sub.1 v g i))) >>> rc :=
                              (congrArg Prod.snd hjp').symm
                            refine ⟨by omega, ?_⟩
                            rw [hp', ← shiftRight_xor_eq, ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
                            apply Nat.div_lt_of_lt_mul
                            have hpow : 2 ^ (ϱ - D.colDepth sub.1 v g i + rc) * 2 ^ jp.1 = 2 ^ ϱ := by
                              rw [← pow_add]; congr 1; omega
                            rw [hpow]
                            exact Nat.xor_lt_two_pow (D.αPerm sub.1 i).2 (D.αPerm sub.1 (D.shiftLo e)).2
                          · rw [if_neg hrc2] at hrc; nomatch hrc
                        · rw [if_neg hrc1] at hrc; dsimp only at hrc
                          split_ifs at hrc with hc
                          have hjp' := Option.some.inj hrc
                          set d := Nat.log 2 (rc - (sAct Δ + 1) + 2)
                          set q := rc - (sAct Δ + 1) + 2 - 2 ^ d
                          have hj' : jp.1 = D.colDepth sub.1 v g i + d := (congrArg Prod.fst hjp').symm
                          have hp' : jp.2 = ((((D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i)) <<< d) ^^^ q) ^^^
                              ((D.αPerm sub.1 (D.shiftLo e)).1 >>> (ϱ - (D.colDepth sub.1 v g i + d))) :=
                            (congrArg Prod.snd hjp').symm
                          refine ⟨by omega, ?_⟩
                          rw [hp', hj']
                          have hlt1 : (((D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i)) <<< d) < 2 ^ (D.colDepth sub.1 v g i + d) := by
                            rw [Nat.shiftLeft_eq, pow_add]
                            refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos d)
                            rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
                            have hpow : 2 ^ (ϱ - D.colDepth sub.1 v g i) * 2 ^ D.colDepth sub.1 v g i = 2 ^ ϱ := by
                              rw [← pow_add]; congr 1; omega
                            rw [hpow]; exact (D.αPerm sub.1 i).2
                          have hq_lt : q < 2 ^ (D.colDepth sub.1 v g i + d) := by
                            have hm_pos : rc - (sAct Δ + 1) + 2 ≠ 0 := by omega
                            have hlt_log := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (rc - (sAct Δ + 1) + 2)
                            have hge_log := Nat.pow_log_le_self 2 hm_pos
                            have hq2d : q < 2 ^ d := by dsimp only [q, d]; rw [pow_succ'] at hlt_log; omega
                            exact Nat.lt_of_lt_of_le hq2d (Nat.pow_le_pow_right (by omega) (by omega))
                          have hlt2 : (D.αPerm sub.1 (D.shiftLo e)).1 >>> (ϱ - (D.colDepth sub.1 v g i + d)) <
                              2 ^ (D.colDepth sub.1 v g i + d) := by
                            rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
                            have hpow : 2 ^ (ϱ - (D.colDepth sub.1 v g i + d)) * 2 ^ (D.colDepth sub.1 v g i + d) = 2 ^ ϱ := by
                              rw [← pow_add]; congr 1; omega
                            rw [hpow]; exact (D.αPerm sub.1 (D.shiftLo e)).2
                          exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlt1 hq_lt) hlt2
                      have hsl_c : sl_c < 2 * 2 ^ ϱ - 1 := by
                        rw [hsl_c_eq]; exact colSlot_lt hjp_valid.1 hjp_valid.2
                      have hsh_eq : xorVec (D.highBits x) (natToBits g_c.1) = D.highBits (D.shift e) := by
                        rw [hg_c_eq, natToBits_xor, show natToBits g.1 = D.highBits x from natToBits_bitsToNat _,
                            show natToBits (D.shiftHi e).1 = D.highBits (D.shift e) from natToBits_bitsToNat _,
                            ← xorVec_assoc]
                        have h0 : xorVec (D.highBits x) (D.highBits x) = fun _ => false := by funext j; simp [xorVec]
                        rw [h0, xorVec_false_left]
                      have hsh_eq' : xorVec (natToBits g_c.1) (D.highBits x) = D.highBits (D.shift e) := by
                        rw [xorVec_comm, hsh_eq]
                      refine ⟨v_c, g_c, sl_c, hvc_act, hsl_c, rfl, ?_, ?_, Or.inr ⟨e, ?_⟩⟩
                      · intro sh
                        refine ⟨some aIdx, ⟨rc, Nat.mod_lt _ (K_rc_pos _)⟩, ?_⟩
                        dsimp only [stepAct1]
                        have hcond : ¬(D.isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1)) := by
                          simp only [hv, Bool.false_eq_true, false_or, decide_eq_true hsl, Bool.not_true, not_false_eq_true]
                        rw [if_neg hcond]; dsimp only [Option.elim]
                        rw [hinc]; dsimp only [Option.elim]
                        rw [hrc]; dsimp only [Option.elim]; rw [if_pos hjp_valid, ← hv_c_eq, ← hsl_c_eq, hsh_eq]
                      · -- Reverse step from `(v_c, sl_c)` to `(v, sl)` via `(e, !isDst)`!
                        intro sh
                        have hinc_rev_lhs : D.isActEdge e = true ∧
                            (if !isDst then D.dst e = v_c else D.src e = v_c) := by
                          refine ⟨hact_e, ?_⟩; rw [hv_c_eq]; cases isDst <;> simp
                        rcases (D.hactInc_iff v_c hvc_act e (!isDst)).mp hinc_rev_lhs with ⟨aIdx', hinc'⟩
                        have hrev_v : (if !isDst then D.src e else D.dst e) = v := by
                          have h2 := hinc_p.2; cases isDst <;> simpa using h2
                        -- Invert `applyRelCode` directly from `hrc`!
                        have hj1 := (D.hcolLoad sub.1 v g i).1
                        have hd1 : depthOfSlot sl = D.colDepth sub.1 v g i := D.depthOfSlot_colSlotOf sub.1 v g i
                        have hp1 : prefixOfSlot sl = (D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i) :=
                          D.prefixOfSlot_colSlotOf sub.1 v g i
                        have hd2 : depthOfSlot sl_c = jp.1 := by rw [hsl_c_eq]; exact depthOfSlot_colSlot hjp_valid.2
                        have hp2 : prefixOfSlot sl_c = jp.2 := by rw [hsl_c_eq]; exact prefixOfSlot_colSlot hjp_valid.2
                        -- Construct witness `a₂ < 2 ^ ϱ` whose top `jp.1` bits are `jp.2` AND whose `a₂ ^^^ τ_lo`'s top `j₁` bits are `p₁`!
                        have hex_rev : ∃ rc' : Fin (K_rc (sAct Δ)),
                            applyRelCode ϱ (sAct Δ) jp.1 jp.2 (D.αPerm sub.1 (D.shiftLo e)).1 rc'.1 =
                              some (D.colDepth sub.1 v g i, (D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i)) := by
                          set j₁ := D.colDepth sub.1 v g i
                          set τ := (D.αPerm sub.1 (D.shiftLo e)).1
                          set a₁ := (D.αPerm sub.1 i).1
                          rw [hd1, hp1] at hrc; unfold applyRelCode at hrc
                          by_cases hrc1 : rc ≤ sAct Δ
                          · rw [if_pos hrc1] at hrc
                            by_cases hrc2 : rc ≤ j₁
                            · rw [if_pos hrc2] at hrc
                              have hjp' := Option.some.inj hrc
                              have hj' : jp.1 = j₁ - rc := (congrArg Prod.fst hjp').symm
                              have hp' : jp.2 = ((a₁ >>> (ϱ - j₁)) ^^^ (τ >>> (ϱ - j₁))) >>> rc :=
                                (congrArg Prod.snd hjp').symm
                              have hdiff₁ : jp.1 ≤ j₁ + sAct Δ := by omega
                              have hdiff₂ : j₁ ≤ jp.1 + sAct Δ := by omega
                              set rc'Val := relCodeOf ϱ (sAct Δ) jp.1 j₁ (a₁ >>> (ϱ - j₁)) τ
                              refine ⟨⟨rc'Val, relCodeOf_lt_K_rc hdiff₁ hdiff₂⟩, ?_⟩
                              have happ := applyRelCode_relCodeOf (ϱ := ϱ) (sMax := sAct Δ)
                                (j₁ := jp.1) (j₂ := j₁) (a₁ := a₁ ^^^ τ) (τ_lo := τ)
                                hjp_valid.1 hj1 hdiff₁ hdiff₂
                              have hxort : (a₁ ^^^ τ) ^^^ τ = a₁ := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                              have hp2_match : (a₁ ^^^ τ) >>> (ϱ - jp.1) = jp.2 := by
                                rw [hp', ← shiftRight_xor_eq, ← Nat.shiftRight_add]; congr 1; omega
                              rw [hxort, hp2_match] at happ; exact happ
                            · rw [if_neg hrc2] at hrc; nomatch hrc
                          · rw [if_neg hrc1] at hrc; dsimp only at hrc
                            split_ifs at hrc with hc
                            · have hjp' := Option.some.inj hrc
                              set d := Nat.log 2 (rc - (sAct Δ + 1) + 2)
                              set q := rc - (sAct Δ + 1) + 2 - 2 ^ d
                              have hj' : jp.1 = j₁ + d := (congrArg Prod.fst hjp').symm
                              have hp' : jp.2 = (((a₁ >>> (ϱ - j₁)) <<< d) ^^^ q) ^^^ (τ >>> (ϱ - (j₁ + d))) :=
                                (congrArg Prod.snd hjp').symm
                              have hdiff₁ : jp.1 ≤ j₁ + sAct Δ := by omega
                              have hdiff₂ : j₁ ≤ jp.1 + sAct Δ := by omega
                              set a₂ := jp.2 <<< (ϱ - jp.1)
                              set rc'Val := relCodeOf ϱ (sAct Δ) jp.1 j₁ ((a₂ ^^^ τ) >>> (ϱ - j₁)) τ
                              have happ := applyRelCode_relCodeOf (ϱ := ϱ) (sMax := sAct Δ)
                                (j₁ := jp.1) (j₂ := j₁) (a₁ := a₂) (τ_lo := τ)
                                hjp_valid.1 hj1 hdiff₁ hdiff₂
                              have ha2_hi : a₂ >>> (ϱ - jp.1) = jp.2 := by
                                dsimp only [a₂]; apply Nat.eq_of_testBit_eq; intro k
                                rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
                                simp [show ϱ - jp.1 ≤ ϱ - jp.1 + k by omega]
                              have ha2_xor : (a₂ ^^^ τ) >>> (ϱ - j₁) = a₁ >>> (ϱ - j₁) := by
                                rw [shiftRight_xor_eq]
                                have hqlt : q < 2 ^ d := by
                                  have hm_pos : rc - (sAct Δ + 1) + 2 ≠ 0 := by omega
                                  have hlt_log := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (rc - (sAct Δ + 1) + 2)
                                  dsimp only [q, d]; rw [pow_succ'] at hlt_log; omega
                                apply Nat.eq_of_testBit_eq; intro k
                                rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
                                    Nat.testBit_shiftRight]
                                dsimp only [a₂]
                                rw [Nat.testBit_shiftLeft, decide_eq_true (show ϱ - jp.1 ≤ ϱ - j₁ + k by omega), Bool.true_and]
                                rw [show ϱ - j₁ + k - (ϱ - jp.1) = d + k by omega]
                                rw [hp', Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft,
                                    decide_eq_true (show d ≤ d + k by omega), Bool.true_and,
                                    show d + k - d = k by omega, Nat.testBit_shiftRight,
                                    Nat.testBit_shiftRight, show ϱ - (j₁ + d) + (d + k) = ϱ - j₁ + k by omega]
                                have hq_bit : Nat.testBit q (d + k) = false :=
                                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hqlt (Nat.pow_le_pow_right (by omega) (by omega)))
                                rw [hq_bit, Bool.xor_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
                              rw [ha2_hi, ha2_xor] at happ
                              refine ⟨⟨rc'Val, relCodeOf_lt_K_rc hdiff₁ hdiff₂⟩, ?_⟩
                              dsimp only [rc'Val]; rw [ha2_xor]; exact happ
                        rcases hex_rev with ⟨rc', hrc'⟩
                        refine ⟨some aIdx', rc', ?_⟩
                        dsimp only [stepAct1]; rw [if_neg (by simp [hvc_act, hsl_c])]; dsimp only [Option.elim]
                        rw [hinc']; dsimp only [Option.elim]
                        rw [hd2, hp2, hrc']; dsimp only [Option.elim]
                        have hp1_lt : (D.αPerm sub.1 i).1 >>> (ϱ - D.colDepth sub.1 v g i) < 2 ^ D.colDepth sub.1 v g i := by
                          rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
                          have hpow : 2 ^ (ϱ - D.colDepth sub.1 v g i) * 2 ^ D.colDepth sub.1 v g i = 2 ^ ϱ := by
                            rw [← pow_add]; congr 1; omega
                          rw [hpow]; exact (D.αPerm sub.1 i).2
                        rw [if_pos ⟨hj1, hp1_lt⟩, hrev_v, hsh_eq']; rfl
                      · have h2 := hinc_p.2; rw [hv_c_eq]; cases isDst
                        · exact Or.inr ⟨rfl, by simpa using h2⟩
                        · exact Or.inl ⟨rfl, by simpa using h2⟩
        · rw [if_neg htc]; exact hstay
  · rw [if_neg hth]; exact hstay

private lemma exists_actHostEdge_of_active_pair (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (e : Fin E) (hact : D.isActEdge e = true)
    (x₁ : Fin μ → Bool) (isDst : Bool)
    (h1_nz : D.isZeroAct (if isDst then D.dst e else D.src e) (D.gOf x₁) (D.iOf x₁) = false)
    (h2_nz : D.isZeroAct (if isDst then D.src e else D.dst e)
      (D.gOf (xorVec x₁ (D.shift e))) (D.iOf (xorVec x₁ (D.shift e))) = false) :
    let v₁ := if isDst then D.dst e else D.src e
    let v₂ := if isDst then D.src e else D.dst e
    let x₂ := xorVec x₁ (D.shift e)
    let c₁ := D.cellOfIn sub b v₁ x₁
    let c₂ := D.cellOfIn sub b v₂ x₂
    ∃ e' : Fin (D.E_out sub.1),
      D.src_out sub.1 e' = c₁.1 ∧ D.dst_out sub.1 e' = c₂.1 ∧
      D.shift_out sub.1 e' = xorVec c₁.2 c₂.2 := by
  intro v₁ v₂ x₂ c₁ c₂
  have hact' := hact; dsimp only [isActEdge] at hact'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact'
  have hv1 : D.isFrozen v₁ = false := by dsimp only [v₁]; cases isDst <;> simp [hact']
  have hv2 : D.isFrozen v₂ = false := by dsimp only [v₂]; cases isDst <;> simp [hact']
  rcases D.cellOfIn_stepAct1_both G sub b v₁ x₁ hv1 h1_nz with
    ⟨vc1, gc1, slc1, _, _, hc1_eq, _, hrev1, _⟩
  rcases D.cellOfIn_stepAct1_both G sub b v₂ x₂ hv2 h2_nz with
    ⟨vc2, gc2, slc2, _, _, hc2_eq, hfwd2, _, _⟩
  rcases hrev1 (fun _ => false) with ⟨oa1, rc1, hst1⟩
  rcases D.stepAct1_of_actEdge sub.1 e hact isDst (D.gOf x₁) (D.iOf x₁)
    (xorVec (fun _ => false) (xorVec (natToBits gc1.1) (D.highBits x₁))) with ⟨aIdx2, rc2, hst2⟩
  have hg2 : (⟨(D.gOf x₁).1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow (D.gOf x₁).2 (D.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = D.gOf x₂ :=
    (D.gOf_xor_shift x₁ e).symm
  have hi2 : (⟨(D.iOf x₁).1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow (D.iOf x₁).2 (D.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = D.iOf x₂ :=
    (D.iOf_xor_shift x₁ e).symm
  rw [hg2, hi2] at hst2
  rcases hfwd2 (xorVec (xorVec (fun _ => false) (xorVec (natToBits gc1.1) (D.highBits x₁)))
    (D.highBits (D.shift e))) with ⟨oa3, rc3, hst3⟩
  rcases D.hex_act sub.1 vc1 slc1 _ _ _ oa1 (some aIdx2) oa3 rc1 rc2 rc3 hst1 hst2 hst3 with
    ⟨e', hsrc, hdst, hsh⟩
  refine ⟨e', ?_, ?_, ?_⟩
  · dsimp only [c₁]; rw [hc1_eq]; exact hsrc
  · dsimp only [c₂]; rw [hc2_eq]; exact hdst
  · dsimp only [c₁, c₂]; rw [hc1_eq, hc2_eq]; dsimp only
    rw [hsh, xorVec_false_left]
    have hx2_hi : D.highBits x₂ = xorVec (D.highBits x₁) (D.highBits (D.shift e)) := rfl
    rw [hx2_hi]
    funext j; simp only [xorVec]
    cases natToBits gc1.1 j <;> cases D.highBits x₁ j <;>
      cases D.highBits (D.shift e) j <;> cases natToBits gc2.1 j <;> rfl

private lemma exists_actHostEdge_of_gad_sites (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (t : D.PairIdx sub) (s₁ s₂ : Fin 6) :
    let c₁ := D.siteDest G sub b t s₁
    let c₂ := D.siteDest G sub b t s₂
    ∃ e' : Fin (D.E_out sub.1),
      D.src_out sub.1 e' = c₁.1 ∧ D.dst_out sub.1 e' = c₂.1 ∧
      D.shift_out sub.1 e' = xorVec c₁.2 c₂.2 := by
  intro c₁ c₂
  set hk1 := D.pairE₁ G sub t
  set hk2 := D.pairE₂ sub t
  have hp1_oth := D.pairE₁_other_props G sub t
  have hu1 : D.hkUEnd sub hk1 = D.hkOther hk1 := by dsimp only [hkUEnd]; rw [hp1_oth.1]; rfl
  have hv1 : D.hkVEnd sub hk1 = D.hkOwner hk1 := by dsimp only [hkVEnd]; rw [hp1_oth.1]; rfl
  have hp2 := D.pairE₂_mem sub t
  have hp1 := D.pairE₁_mem G sub t
  have hu2 : D.hkUEnd sub hk2 = D.hkOwner hk2 := by dsimp only [hkUEnd]; rw [hp2.2.2.1]; rfl
  have hv2 : D.hkVEnd sub hk2 = D.hkOther hk2 := by dsimp only [hkVEnd]; rw [hp2.2.2.1]; rfl
  -- Three anchor cells: `C = cellOfIn B_c`, `C_r = cellOfIn A_r`, `C_D = cellOfIn w_D`.
  -- `C = (v, g, sl)`, `C_r = (v_r, g_r, sl_r)` (1 step from `C` via `hk1`), `C_D = (v_d, g_d, sl_d)` (≤ 2 steps from `C` via `hk2` + `cellOfIn w_D`)!
  set C_v := (D.hkOwner hk1).1; set C_x := (D.hkOwner hk1).2; set C_g := D.gOf C_x; set C_sl := D.colSlotOf sub.1 C_v C_g (D.iOf C_x)
  set Cr_v := (D.hkOther hk1).1; set Cr_x := (D.hkOther hk1).2; set Cr_g := D.gOf Cr_x; set Cr_sl := D.colSlotOf sub.1 Cr_v Cr_g (D.iOf Cr_x)
  have hC_act : D.isFrozen C_v = false := D.hkOwner_active hk1
  have hCr_act : D.isFrozen Cr_v = false := D.hkOther_active hk1
  have hC_sl : C_sl < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt sub.1 C_v C_g (D.iOf C_x)
  have hCr_sl : Cr_sl < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt sub.1 Cr_v Cr_g (D.iOf Cr_x)
  have hC_eq : D.cellOfIn sub b (D.hkVEnd sub hk1).1 (D.hkVEnd sub hk1).2 =
      (mkHostPos (H := H) (ϱ := ϱ) C_v C_sl, D.highBits C_x) := by
    rw [hv1, D.cellOfIn_thick sub b _ _ (D.hkOwner_not_zeroAct hk1) hp1_oth.1]
  have hCr_eq : D.cellOfIn sub b (D.hkUEnd sub hk1).1 (D.hkUEnd sub hk1).2 =
      (mkHostPos (H := H) (ϱ := ϱ) Cr_v Cr_sl, D.highBits Cr_x) := by
    rw [hu1, D.cellOfIn_thick sub b _ _ hp1_oth.2.2.1 hp1_oth.2.1]
  -- `w_D` is `hkOther hk2`, neighbor of `P_m = hkOwner hk2` which has the SAME `(C_v, C_g, C_sl)`!
  set wD_v := (D.hkOther hk2).1; set wD_x := (D.hkOther hk2).2
  have hwD_act : D.isFrozen wD_v = false := D.hkOther_active hk2
  have hwD_nz : D.isZeroAct wD_v (D.gOf wD_x) (D.iOf wD_x) = false := by
    dsimp only [isZeroAct]; rw [hwD_act, D.xOf_gOf_iOf]
    simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
    have hw := D.hk_width_pos hk2; dsimp only [wD_v, wD_x, hkOther]; cases hside : hk2.1.2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := Finset.single_le_sum (s := Finset.univ.filter (fun e => D.dst e = D.dst hk2.1.1))
        (f := fun e => D.width e (xorVec (xorVec hk2.1.2.1 (D.shift hk2.1.1)) (D.shift e)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ hk2.1.1, rfl⟩)
      rw [xorVec_self_right] at h1
      have : D.width hk2.1.1 hk2.1.2.1 ≤ D.inWidth (D.dst hk2.1.1) (xorVec hk2.1.2.1 (D.shift hk2.1.1)) := h1
      omega
    · simp only [↓reduceIte]
      have h1 : D.width hk2.1.1 hk2.1.2.1 ≤ D.outWidth (D.src hk2.1.1) hk2.1.2.1 :=
        Finset.single_le_sum (s := Finset.univ.filter (fun e => D.src e = D.src hk2.1.1))
          (f := fun e => D.width e hk2.1.2.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ hk2.1.1, rfl⟩)
      omega
  rcases D.cellOfIn_stepAct1_both G sub b wD_v wD_x hwD_act hwD_nz with
    ⟨Cd_v, Cd_g, Cd_sl, hCd_act, hCd_sl, hCd_eq, hCd_fwd, hCd_rev, _⟩
  have hCd_eq' : D.cellOfIn sub b (D.hkVEnd sub hk2).1 (D.hkVEnd sub hk2).2 =
      (mkHostPos (H := H) (ϱ := ϱ) Cd_v Cd_sl, natToBits Cd_g.1) := by rw [hv2]; exact hCd_eq
  -- 1-step active edges: `C ↔ Cr` (via `hk1`), `C ↔ home(wD)` (via `hk2`), `home(wD) ↔ Cd` (via `hCd_fwd/rev`)!
  have hC_to_Cr : ∀ sh, ∃ oa rc, D.stepAct1 sub.1 (C_v, C_sl, sh) oa rc =
      some (Cr_v, Cr_sl, xorVec sh (xorVec (D.highBits C_x) (D.highBits Cr_x))) := by
    intro sh
    rcases D.stepAct1_of_actEdge sub.1 hk1.1.1 hk1.2.1 hk1.1.2.2.1 C_g (D.iOf C_x) sh with ⟨a, rc, hst⟩
    have hv1_eq : (if hk1.1.2.2.1 then D.dst hk1.1.1 else D.src hk1.1.1) = C_v := by
      dsimp only [C_v, hkOwner]; cases hk1.1.2.2.1 <;> rfl
    have hv2_eq : (if hk1.1.2.2.1 then D.src hk1.1.1 else D.dst hk1.1.1) = Cr_v := by
      dsimp only [Cr_v, hkOther]; cases hk1.1.2.2.1 <;> rfl
    have hoth := D.hkOther_from_owner hk1
    have hg2 : (⟨C_g.1 ^^^ (D.shiftHi hk1.1.1).1, Nat.xor_lt_two_pow C_g.2 (D.shiftHi hk1.1.1).2⟩ : Fin (2 ^ (μ - ϱ))) = Cr_g := by
      dsimp only [Cr_g, Cr_x]; rw [hoth, D.gOf_xor_shift]
    have hi2 : (⟨(D.iOf C_x).1 ^^^ (D.shiftLo hk1.1.1).1, Nat.xor_lt_two_pow (D.iOf C_x).2 (D.shiftLo hk1.1.1).2⟩ : Fin (2 ^ ϱ)) = D.iOf Cr_x := by
      dsimp only [Cr_x]; rw [hoth, D.iOf_xor_shift]
    have hsh : xorVec (D.highBits C_x) (D.highBits Cr_x) = D.highBits (D.shift hk1.1.1) := by
      dsimp only [C_x, Cr_x]; rw [hoth]
      funext j; simp only [highBits, xorVec]; cases (D.hkOwner hk1).2 ⟨j.1 + ϱ, _⟩ <;> cases D.shift hk1.1.1 ⟨j.1 + ϱ, _⟩ <;> rfl
    rw [hv1_eq, hv2_eq, hg2, hi2, ← hsh] at hst; exact ⟨some a, rc, hst⟩
  have hCr_to_C : ∀ sh, ∃ oa rc, D.stepAct1 sub.1 (Cr_v, Cr_sl, sh) oa rc =
      some (C_v, C_sl, xorVec sh (xorVec (D.highBits Cr_x) (D.highBits C_x))) := by
    intro sh
    rcases D.stepAct1_of_actEdge sub.1 hk1.1.1 hk1.2.1 (!hk1.1.2.2.1) Cr_g (D.iOf Cr_x) sh with ⟨a, rc, hst⟩
    have hv1_eq : (if !hk1.1.2.2.1 then D.dst hk1.1.1 else D.src hk1.1.1) = Cr_v := by
      dsimp only [Cr_v, hkOther]; cases hk1.1.2.2.1 <;> rfl
    have hv2_eq : (if !hk1.1.2.2.1 then D.src hk1.1.1 else D.dst hk1.1.1) = C_v := by
      dsimp only [C_v, hkOwner]; cases hk1.1.2.2.1 <;> rfl
    have hoth := D.hkOther_from_owner hk1
    have hcx : xorVec Cr_x (D.shift hk1.1.1) = C_x := by dsimp only [Cr_x]; rw [hoth, xorVec_self_right]
    have hg2 : (⟨Cr_g.1 ^^^ (D.shiftHi hk1.1.1).1, Nat.xor_lt_two_pow Cr_g.2 (D.shiftHi hk1.1.1).2⟩ : Fin (2 ^ (μ - ϱ))) = C_g := by
      rw [← D.gOf_xor_shift Cr_x hk1.1.1, hcx]
    have hi2 : (⟨(D.iOf Cr_x).1 ^^^ (D.shiftLo hk1.1.1).1, Nat.xor_lt_two_pow (D.iOf Cr_x).2 (D.shiftLo hk1.1.1).2⟩ : Fin (2 ^ ϱ)) = D.iOf C_x := by
      rw [← D.iOf_xor_shift Cr_x hk1.1.1, hcx]
    have hsh : xorVec (D.highBits Cr_x) (D.highBits C_x) = D.highBits (D.shift hk1.1.1) := by
      rw [← hcx]; funext j; simp only [highBits, xorVec]
      cases Cr_x ⟨j.1 + ϱ, _⟩ <;> cases D.shift hk1.1.1 ⟨j.1 + ϱ, _⟩ <;> rfl
    rw [hv1_eq, hv2_eq, hg2, hi2, ← hsh] at hst; exact ⟨some a, rc, hst⟩
  -- Also `C_v = (hkOwner hk2).1`, `D.highBits C_x = D.highBits (hkOwner hk2).2`, `C_sl = colSlotOf (hkOwner hk2)`:
  have hPm_v : (D.hkOwner hk2).1 = C_v := hp2.1.trans hp1.1.symm
  have hPm_g : D.gOf (D.hkOwner hk2).2 = C_g := hp2.2.1.trans hp1.2.1.symm
  have hPm_hi : D.highBits (D.hkOwner hk2).2 = D.highBits C_x := by
    have h1 := congrArg (fun g0 : Fin (2 ^ (μ - ϱ)) => natToBits (n := μ - ϱ) g0.1) hPm_g
    dsimp only [gOf, C_g] at h1
    rwa [natToBits_bitsToNat, natToBits_bitsToNat] at h1
  have hPm_sl : D.colSlotOf sub.1 (D.hkOwner hk2).1 (D.gOf (D.hkOwner hk2).2) (D.iOf (D.hkOwner hk2).2) = C_sl := by
    change D.colSlotOf sub.1 (D.hkOwner hk2).1 (D.gOf (D.hkOwner hk2).2) (D.iOf (D.hkOwner hk2).2) =
      D.colSlotOf sub.1 (D.hkOwner hk1).1 (D.gOf (D.hkOwner hk1).2) (D.iOf (D.hkOwner hk1).2)
    rw [hp2.1, hp2.2.1, hp2.2.2.2.1, hp1.1, hp1.2.1, hp1.2.2.2.1]
  have hC_to_wD : ∀ sh, ∃ oa rc, D.stepAct1 sub.1 (C_v, C_sl, sh) oa rc =
      some (wD_v, D.colSlotOf sub.1 wD_v (D.gOf wD_x) (D.iOf wD_x),
        xorVec sh (xorVec (D.highBits C_x) (D.highBits wD_x))) := by
    intro sh
    rcases D.stepAct1_of_actEdge sub.1 hk2.1.1 hk2.2.1 hk2.1.2.2.1
      (D.gOf (D.hkOwner hk2).2) (D.iOf (D.hkOwner hk2).2) sh with ⟨a, rc, hst⟩
    have hv1_eq : (if hk2.1.2.2.1 then D.dst hk2.1.1 else D.src hk2.1.1) = (D.hkOwner hk2).1 := by
      dsimp only [hkOwner]; cases hk2.1.2.2.1 <;> rfl
    have hv2_eq : (if hk2.1.2.2.1 then D.src hk2.1.1 else D.dst hk2.1.1) = wD_v := by
      dsimp only [wD_v, hkOther]; cases hk2.1.2.2.1 <;> rfl
    have hoth := D.hkOther_from_owner hk2
    have hg2 : (⟨(D.gOf (D.hkOwner hk2).2).1 ^^^ (D.shiftHi hk2.1.1).1,
        Nat.xor_lt_two_pow (D.gOf (D.hkOwner hk2).2).2 (D.shiftHi hk2.1.1).2⟩ : Fin (2 ^ (μ - ϱ))) = D.gOf wD_x := by
      dsimp only [wD_x]; rw [hoth, D.gOf_xor_shift]
    have hi2 : (⟨(D.iOf (D.hkOwner hk2).2).1 ^^^ (D.shiftLo hk2.1.1).1,
        Nat.xor_lt_two_pow (D.iOf (D.hkOwner hk2).2).2 (D.shiftLo hk2.1.1).2⟩ : Fin (2 ^ ϱ)) = D.iOf wD_x := by
      dsimp only [wD_x]; rw [hoth, D.iOf_xor_shift]
    have hsh : xorVec (D.highBits C_x) (D.highBits wD_x) = D.highBits (D.shift hk2.1.1) := by
      rw [← hPm_hi]; dsimp only [wD_x]; rw [hoth]
      funext j; simp only [highBits, xorVec]
      cases (D.hkOwner hk2).2 ⟨j.1 + ϱ, _⟩ <;> cases D.shift hk2.1.1 ⟨j.1 + ϱ, _⟩ <;> rfl
    rw [hv1_eq, hv2_eq, hPm_sl, hPm_v, hg2, hi2, ← hsh] at hst; exact ⟨some a, rc, hst⟩
  have hwD_to_C : ∀ sh, ∃ oa rc, D.stepAct1 sub.1 (wD_v, D.colSlotOf sub.1 wD_v (D.gOf wD_x) (D.iOf wD_x), sh) oa rc =
      some (C_v, C_sl, xorVec sh (xorVec (D.highBits wD_x) (D.highBits C_x))) := by
    intro sh
    rcases D.stepAct1_of_actEdge sub.1 hk2.1.1 hk2.2.1 (!hk2.1.2.2.1) (D.gOf wD_x) (D.iOf wD_x) sh with ⟨a, rc, hst⟩
    have hv1_eq : (if !hk2.1.2.2.1 then D.dst hk2.1.1 else D.src hk2.1.1) = wD_v := by
      dsimp only [wD_v, hkOther]; cases hk2.1.2.2.1 <;> rfl
    have hv2_eq : (if !hk2.1.2.2.1 then D.src hk2.1.1 else D.dst hk2.1.1) = (D.hkOwner hk2).1 := by
      dsimp only [hkOwner]; cases hk2.1.2.2.1 <;> rfl
    have hoth := D.hkOther_from_owner hk2
    have hwx : xorVec wD_x (D.shift hk2.1.1) = (D.hkOwner hk2).2 := by dsimp only [wD_x]; rw [hoth, xorVec_self_right]
    have hg2 : (⟨(D.gOf wD_x).1 ^^^ (D.shiftHi hk2.1.1).1, Nat.xor_lt_two_pow (D.gOf wD_x).2 (D.shiftHi hk2.1.1).2⟩ : Fin (2 ^ (μ - ϱ))) =
        D.gOf (D.hkOwner hk2).2 := by rw [← D.gOf_xor_shift wD_x hk2.1.1, hwx]
    have hi2 : (⟨(D.iOf wD_x).1 ^^^ (D.shiftLo hk2.1.1).1, Nat.xor_lt_two_pow (D.iOf wD_x).2 (D.shiftLo hk2.1.1).2⟩ : Fin (2 ^ ϱ)) =
        D.iOf (D.hkOwner hk2).2 := by rw [← D.iOf_xor_shift wD_x hk2.1.1, hwx]
    have hsh : xorVec (D.highBits wD_x) (D.highBits C_x) = D.highBits (D.shift hk2.1.1) := by
      rw [← hPm_hi, ← hwx]; funext j; simp only [highBits, xorVec]
      cases wD_x ⟨j.1 + ϱ, _⟩ <;> cases D.shift hk2.1.1 ⟨j.1 + ϱ, _⟩ <;> rfl
    rw [hv1_eq, hv2_eq, hg2, hi2, hPm_sl, hPm_v, ← hsh] at hst; exact ⟨some a, rc, hst⟩
  -- Helper: from any 3-step chain `(v₀, sl₀, sh₀) → (v₁, sl₁, sh₁) → (v₂, sl₂, sh₂) → (v₃, sl₃, sh₃)` get `e'`.
  -- Every site `s : Fin 6` lands in `{C, Cr, Cd}`! Represent by `Fin 3` (`0 = C, 1 = Cr, 2 = Cd`):
  let anchorPos : Fin 3 → Fin H × ℕ × (Fin (μ - ϱ) → Bool) := fun q =>
    match q.1 with
    | 0 => (C_v, C_sl, D.highBits C_x)
    | 1 => (Cr_v, Cr_sl, D.highBits Cr_x)
    | _ => (Cd_v, Cd_sl, natToBits Cd_g.1)
  have hsite_in : ∀ s : Fin 6, ∃ q : Fin 3,
      D.siteDest G sub b t s = (mkHostPos (H := H) (ϱ := ϱ) (anchorPos q).1 (anchorPos q).2.1, (anchorPos q).2.2) := by
    intro s
    have h2 := D.pairE₂_cellOfIn G sub b t
    fin_cases s
    · exact ⟨1, by dsimp only [siteDest, anchorPos]; exact hCr_eq⟩
    · exact ⟨0, by dsimp only [siteDest, anchorPos]; exact hC_eq⟩
    · cases htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
      · exact ⟨0, by dsimp only [siteDest, anchorPos]; rw [h2, htc]; simpa using hC_eq⟩
      · exact ⟨1, by dsimp only [siteDest, anchorPos]; rw [h2, htc]; simpa using hCr_eq⟩
    · exact ⟨2, by dsimp only [siteDest, anchorPos]; exact hCd_eq'⟩
    · cases htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
      · exact ⟨0, by dsimp only [siteDest, anchorPos]; rw [htc]; simpa using hC_eq⟩
      · exact ⟨2, by dsimp only [siteDest, anchorPos]; rw [htc]; simpa using hCd_eq'⟩
    · cases htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
      · exact ⟨2, by dsimp only [siteDest, anchorPos]; rw [htc]; simpa using hCd_eq'⟩
      · exact ⟨1, by dsimp only [siteDest, anchorPos]; rw [htc]; simpa using hCr_eq⟩
  have hwalk3 : ∀ q₁ q₂ : Fin 3, ∃ e' : Fin (D.E_out sub.1),
      D.src_out sub.1 e' = mkHostPos (H := H) (ϱ := ϱ) (anchorPos q₁).1 (anchorPos q₁).2.1 ∧
      D.dst_out sub.1 e' = mkHostPos (H := H) (ϱ := ϱ) (anchorPos q₂).1 (anchorPos q₂).2.1 ∧
      D.shift_out sub.1 e' = xorVec (anchorPos q₁).2.2 (anchorPos q₂).2.2 := by
    intro q₁ q₂
    have hxor_id : ∀ a : Fin (μ - ϱ) → Bool, xorVec a a = fun _ => false := xorVec_self
    have hxor3 : ∀ a b c : Fin (μ - ϱ) → Bool,
        xorVec (xorVec (fun _ => false) (xorVec a b)) (xorVec b c) = xorVec a c := fun a b c => by
      funext j; simp only [xorVec]; cases a j <;> cases b j <;> cases c j <;> rfl
    have hxor4 : ∀ a b c d : Fin (μ - ϱ) → Bool,
        xorVec (xorVec (xorVec (fun _ => false) (xorVec a b)) (xorVec b c)) (xorVec c d) = xorVec a d := fun a b c d => by
      funext j; simp only [xorVec]; cases a j <;> cases b j <;> cases c j <;> cases d j <;> rfl
    let rc0 : Fin (K_rc (sAct Δ)) := ⟨0, K_rc_pos _⟩
    fin_cases q₁ <;> fin_cases q₂ <;> dsimp only [anchorPos]
    · have h1 := D.stepAct1_idle sub.1 C_v C_sl (fun _ => false) hC_act hC_sl
      rcases D.hex_act sub.1 C_v C_sl _ _ _ none none none rc0 rc0 rc0 h1 h1 h1 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor_id]⟩
    · rcases hC_to_Cr (fun _ => false) with ⟨oa1, rc1, h1⟩
      have h2 := D.stepAct1_idle sub.1 Cr_v Cr_sl (xorVec (fun _ => false) (xorVec (D.highBits C_x) (D.highBits Cr_x))) hCr_act hCr_sl
      rcases D.hex_act sub.1 C_v C_sl _ _ _ oa1 none none rc1 rc0 rc0 h1 h2 h2 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, xorVec_false_left]; rfl⟩
    · rcases hC_to_wD (fun _ => false) with ⟨oa1, rc1, h1⟩
      rcases hCd_fwd (xorVec (fun _ => false) (xorVec (D.highBits C_x) (D.highBits wD_x))) with ⟨oa2, rc2, h2⟩
      have h3 := D.stepAct1_idle sub.1 Cd_v Cd_sl
        (xorVec (xorVec (fun _ => false) (xorVec (D.highBits C_x) (D.highBits wD_x)))
          (xorVec (D.highBits wD_x) (natToBits Cd_g.1))) hCd_act hCd_sl
      rcases D.hex_act sub.1 C_v C_sl _ _ _ oa1 oa2 none rc1 rc2 rc0 h1 h2 h3 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor3]; rfl⟩
    · rcases hCr_to_C (fun _ => false) with ⟨oa1, rc1, h1⟩
      have h2 := D.stepAct1_idle sub.1 C_v C_sl (xorVec (fun _ => false) (xorVec (D.highBits Cr_x) (D.highBits C_x))) hC_act hC_sl
      rcases D.hex_act sub.1 Cr_v Cr_sl _ _ _ oa1 none none rc1 rc0 rc0 h1 h2 h2 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, xorVec_false_left]; rfl⟩
    · have h1 := D.stepAct1_idle sub.1 Cr_v Cr_sl (fun _ => false) hCr_act hCr_sl
      rcases D.hex_act sub.1 Cr_v Cr_sl _ _ _ none none none rc0 rc0 rc0 h1 h1 h1 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor_id]⟩
    · rcases hCr_to_C (fun _ => false) with ⟨oa1, rc1, h1⟩
      rcases hC_to_wD (xorVec (fun _ => false) (xorVec (D.highBits Cr_x) (D.highBits C_x))) with ⟨oa2, rc2, h2⟩
      rcases hCd_fwd _ with ⟨oa3, rc3, h3⟩
      rcases D.hex_act sub.1 Cr_v Cr_sl _ _ _ oa1 oa2 oa3 rc1 rc2 rc3 h1 h2 h3 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor4]; rfl⟩
    · rcases hCd_rev (fun _ => false) with ⟨oa1, rc1, h1⟩
      rcases hwD_to_C (xorVec (fun _ => false) (xorVec (natToBits Cd_g.1) (D.highBits wD_x))) with ⟨oa2, rc2, h2⟩
      have h3 := D.stepAct1_idle sub.1 C_v C_sl
        (xorVec (xorVec (fun _ => false) (xorVec (natToBits Cd_g.1) (D.highBits wD_x)))
          (xorVec (D.highBits wD_x) (D.highBits C_x))) hC_act hC_sl
      rcases D.hex_act sub.1 Cd_v Cd_sl _ _ _ oa1 oa2 none rc1 rc2 rc0 h1 h2 h3 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor3]; rfl⟩
    · rcases hCd_rev (fun _ => false) with ⟨oa1, rc1, h1⟩
      rcases hwD_to_C (xorVec (fun _ => false) (xorVec (natToBits Cd_g.1) (D.highBits wD_x))) with ⟨oa2, rc2, h2⟩
      rcases hC_to_Cr _ with ⟨oa3, rc3, h3⟩
      rcases D.hex_act sub.1 Cd_v Cd_sl _ _ _ oa1 oa2 oa3 rc1 rc2 rc3 h1 h2 h3 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor4]; rfl⟩
    · have h1 := D.stepAct1_idle sub.1 Cd_v Cd_sl (fun _ => false) hCd_act hCd_sl
      rcases D.hex_act sub.1 Cd_v Cd_sl _ _ _ none none none rc0 rc0 rc0 h1 h1 h1 with ⟨e', hs, hd, hsh⟩
      exact ⟨e', hs, hd, by rw [hsh, hxor_id]⟩
  rcases hsite_in s₁ with ⟨q₁, hq1⟩
  rcases hsite_in s₂ with ⟨q₂, hq2⟩
  rcases hwalk3 q₁ q₂ with ⟨e', hs, hd, hsh⟩
  refine ⟨e', ?_, ?_, ?_⟩
  · dsimp only [c₁]; rw [hq1]; exact hs
  · dsimp only [c₂]; rw [hq2]; exact hd
  · dsimp only [c₁, c₂]; rw [hq1, hq2]; exact hsh

private lemma exists_tethHostEdge_of_tether (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (e : Fin E) (hteth : D.isTether e = true)
    (x_f : Fin μ → Bool) (isDst : Bool)
    (hf : D.isFrozen (if isDst then D.dst e else D.src e) = true)
    (ha_nz : D.isZeroAct (if isDst then D.src e else D.dst e)
      (D.gOf (xorVec x_f (D.shift e))) (D.iOf (xorVec x_f (D.shift e))) = false) :
    let v_f := if isDst then D.dst e else D.src e
    let v_a := if isDst then D.src e else D.dst e
    let x_a := xorVec x_f (D.shift e)
    let c_f := D.frozenPos_out sub ⟨(v_f, x_f), hf⟩
    let c_a := D.cellOfIn sub b v_a x_a
    ∃ e' : Fin (D.E_out sub.1),
      D.src_out sub.1 e' = c_f.1 ∧ D.dst_out sub.1 e' = c_a.1 ∧
      D.shift_out sub.1 e' = xorVec c_f.2 c_a.2 := by
  intro v_f v_a x_a c_f c_a
  have hv_a : D.isFrozen v_a = false := by
    have hno := D.hnoFF e; dsimp only [v_f, v_a] at hf ⊢
    cases isDst <;> simp only [↓reduceIte, Bool.false_eq_true] at hf ⊢
    · cases ha : D.isFrozen (D.dst e)
      · rfl
      · exact absurd ⟨hf, ha⟩ hno
    · cases ha : D.isFrozen (D.src e)
      · rfl
      · exact absurd ⟨ha, hf⟩ hno
  have hinc_lhs : D.isTether e = true ∧ (if isDst then D.dst e = v_f else D.src e = v_f) :=
    ⟨hteth, by dsimp only [v_f]; cases isDst <;> rfl⟩
  rcases (D.htethInc_iff v_f e isDst).mp hinc_lhs with ⟨tIdx, hopt⟩
  set g_f := D.gOf x_f; set i_f := D.iOf x_f; set sl_f := D.colSlotOf sub.1 v_f g_f i_f
  set g_a := D.gOf x_a; set i_a := D.iOf x_a; set sl_a := D.colSlotOf sub.1 v_a g_a i_a
  have hsl_f : sl_f < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt sub.1 v_f g_f i_f
  have hga : g_a = ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩ := D.gOf_xor_shift x_f e
  have hia : i_a = ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ := D.iOf_xor_shift x_f e
  have hdiff : D.colDepth sub.1 v_f g_f i_f ≤ D.colDepth sub.1 v_a g_a i_a + sTeth D_full ∧
      D.colDepth sub.1 v_a g_a i_a ≤ D.colDepth sub.1 v_f g_f i_f + sTeth D_full := by
    have ht' : (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) = true := hteth
    cases isDst
    · have hst := D.hcolStep sub.1 e g_f i_f
      change D.colDepth sub.1 (D.src e) g_f i_f ≤
          D.colDepth sub.1 (D.dst e) ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩
            ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth sub.1 (D.dst e) ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩
            ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ ≤
          D.colDepth sub.1 (D.src e) g_f i_f +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [← hga, ← hia, ht'] at hst; exact hst
    · have hst := D.hcolStep sub.1 e g_a i_a
      have hg2 : (⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g_f := by
        ext; rw [hga]; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hi2 : (⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i_f := by
        ext; rw [hia]; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      change D.colDepth sub.1 (D.src e) g_a i_a ≤
          D.colDepth sub.1 (D.dst e) ⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩
            ⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth sub.1 (D.dst e) ⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩
            ⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ ≤
          D.colDepth sub.1 (D.src e) g_a i_a +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [hg2, hi2, ht'] at hst
      exact ⟨hst.2, hst.1⟩
  set j₁ := D.colDepth sub.1 v_f g_f i_f
  set j₂ := D.colDepth sub.1 v_a g_a i_a
  set p₂ := (D.αPerm sub.1 i_a).1 >>> (ϱ - j₂)
  set rc_tVal := relCodeOf ϱ (sTeth D_full) j₁ j₂ p₂ (D.αPerm sub.1 (D.shiftLo e)).1
  have hrc_t_lt : rc_tVal < K_rc (sTeth D_full) := relCodeOf_lt_K_rc hdiff.1 hdiff.2
  have hst_teth : (if D.isFrozen v_f = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1) then none
      else Option.elim (D.tethInc v_f tIdx) none fun p =>
        let e0 := p.1; let isDst0 := p.2
        let v_a0 := if isDst0 then D.src e0 else D.dst e0
        let lo_e0 : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => D.shift e0 ⟨j.1, Nat.lt_of_lt_of_le j.2 D.hϱμ⟩), bitsToNat_lt _⟩
        Option.elim (applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f) (D.αPerm sub.1 lo_e0).1 rc_tVal)
          none fun jp =>
            if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
              some (v_a0, colSlot jp.1 jp.2, fun j : Fin (μ - ϱ) => D.shift e0 ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩)
            else none) = some (v_a, sl_a, D.highBits (D.shift e)) := by
    have hvf_t : D.isFrozen v_f = true := hf
    rw [if_neg (by simp [hvf_t, hsl_f]), hopt]; dsimp only [Option.elim]
    rw [D.depthOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf]
    have hp2_eq : p₂ = ((D.αPerm sub.1 i_f).1 ^^^ (D.αPerm sub.1 (D.shiftLo e)).1) >>> (ϱ - j₂) := by
      dsimp only [p₂]; rw [hia, D.hα_lin]
    have happ : applyRelCode ϱ (sTeth D_full) j₁ ((D.αPerm sub.1 i_f).1 >>> (ϱ - j₁))
        (D.αPerm sub.1 (D.shiftLo e)).1 rc_tVal = some (j₂, p₂) := by
      dsimp only [rc_tVal]; rw [hp2_eq]
      exact applyRelCode_relCodeOf (D.hcolLoad sub.1 v_f g_f i_f).1 (D.hcolLoad sub.1 v_a g_a i_a).1 hdiff.1 hdiff.2
    change Option.elim (applyRelCode ϱ (sTeth D_full) j₁ ((D.αPerm sub.1 i_f).1 >>> (ϱ - j₁))
        (D.αPerm sub.1 (D.shiftLo e)).1 rc_tVal) none _ = _
    rw [happ]; dsimp only [Option.elim]
    have hj2 := (D.hcolLoad sub.1 v_a g_a i_a).1
    have hp2_lt : p₂ < 2 ^ j₂ := by
      dsimp only [p₂]; rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ (ϱ - j₂) * 2 ^ j₂ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact (D.αPerm sub.1 i_a).2
    rw [if_pos ⟨hj2, hp2_lt⟩]; rfl
  rcases D.cellOfIn_stepAct1_both G sub b v_a x_a hv_a ha_nz with
    ⟨vc_a, gc_a, slc_a, _, _, hc_a_eq, hfwd_a, _, _⟩
  rcases hfwd_a (D.highBits (D.shift e)) with ⟨oa, rc_a, hst_a⟩
  rcases D.hex_teth sub.1 v_f sl_f _ _ tIdx ⟨rc_tVal, hrc_t_lt⟩ oa rc_a hst_teth hst_a with
    ⟨e', hsrc, hdst, hsh⟩
  refine ⟨e', ?_, ?_, ?_⟩
  · exact hsrc
  · dsimp only [c_a]; rw [hc_a_eq]; exact hdst
  · dsimp only [c_f, c_a, frozenPos_out]; rw [hc_a_eq]; dsimp only
    rw [hsh]
    have hxa_hi : D.highBits x_a = xorVec (D.highBits x_f) (D.highBits (D.shift e)) := rfl
    rw [hxa_hi]
    funext j; simp only [xorVec]
    cases D.highBits x_f j <;> cases D.highBits (D.shift e) j <;> cases natToBits gc_a.1 j <;> rfl

/-! ## Section 4: Post-Gadget Multigraph, Atomic Wires, Cells, and Clause (2)/(4) Bounds -/

private abbrev TethKey :=
  { ex : Fin E × (Fin μ → Bool) // D.isTether ex.1 = true ∧ 0 < D.width ex.1 ex.2 }

private noncomputable instance : Fintype D.TethKey := Subtype.fintype _

private def tethFrozen (tk : D.TethKey) : Fin H × (Fin μ → Bool) :=
  if D.isFrozen (D.src tk.1.1) then (D.src tk.1.1, tk.1.2)
  else (D.dst tk.1.1, xorVec tk.1.2 (D.shift tk.1.1))

private def tethActive (tk : D.TethKey) : Fin H × (Fin μ → Bool) :=
  if D.isFrozen (D.src tk.1.1) then (D.dst tk.1.1, xorVec tk.1.2 (D.shift tk.1.1))
  else (D.src tk.1.1, tk.1.2)

private lemma tethFrozen_isFrozen (tk : D.TethKey) : D.isFrozen (D.tethFrozen tk).1 = true := by
  have ht := tk.2.1; dsimp only [isTether] at ht; dsimp only [tethFrozen]
  cases hs : D.isFrozen (D.src tk.1.1) <;> cases hd : D.isFrozen (D.dst tk.1.1) <;>
    simp [hs, hd] at ht ⊢

private lemma tethActive_isActive (tk : D.TethKey) : D.isFrozen (D.tethActive tk).1 = false := by
  have ht := tk.2.1; dsimp only [isTether] at ht; dsimp only [tethActive]
  cases hs : D.isFrozen (D.src tk.1.1) <;> cases hd : D.isFrozen (D.dst tk.1.1) <;>
    simp [hs, hd] at ht ⊢

private lemma tethActive_not_zeroAct (tk : D.TethKey) :
    D.isZeroAct (D.tethActive tk).1 (D.gOf (D.tethActive tk).2) (D.iOf (D.tethActive tk).2) = false := by
  dsimp only [isZeroAct]; rw [D.tethActive_isActive tk, D.xOf_gOf_iOf]
  simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
  have hw := tk.2.2; dsimp only [tethActive]
  cases hs : D.isFrozen (D.src tk.1.1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : D.width tk.1.1 tk.1.2 ≤ D.outWidth (D.src tk.1.1) tk.1.2 :=
      Finset.single_le_sum (s := Finset.univ.filter (fun e => D.src e = D.src tk.1.1))
        (f := fun e => D.width e tk.1.2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ tk.1.1, rfl⟩)
    omega
  · simp only [↓reduceIte]
    have h1 := Finset.single_le_sum (s := Finset.univ.filter (fun e => D.dst e = D.dst tk.1.1))
      (f := fun e => D.width e (xorVec (xorVec tk.1.2 (D.shift tk.1.1)) (D.shift e)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ tk.1.1, rfl⟩)
    rw [xorVec_self_right] at h1
    have : D.width tk.1.1 tk.1.2 ≤ D.inWidth (D.dst tk.1.1) (xorVec tk.1.2 (D.shift tk.1.1)) := h1
    omega

private def hkEnd (sub : SubParam ϱ) (hk : D.HalfKey) (isV : Bool) : Fin H × (Fin μ → Bool) :=
  if isV then D.hkVEnd sub hk else D.hkUEnd sub hk

private def hkEndSide (sub : SubParam ϱ) (hk : D.HalfKey) (isV : Bool) : Bool :=
  xor isV (xor (D.hkOwnerThick sub hk) hk.1.2.2.1)

private lemma hkEnd_spec (sub : SubParam ϱ) (hk : D.HalfKey) (isV : Bool) :
    D.hkEnd sub hk isV =
      if D.hkEndSide sub hk isV then (D.dst hk.1.1, xorVec hk.1.2.1 (D.shift hk.1.1))
      else (D.src hk.1.1, hk.1.2.1) := by
  dsimp only [hkEnd, hkEndSide, hkUEnd, hkVEnd, hkOwner, hkOther]
  by_cases h0 : isV = true <;> by_cases h1 : D.hkOwnerThick sub hk = true <;> by_cases h2 : hk.1.2.2.1 = true
  · simp [h0, h1, h2]
  · have h2f : hk.1.2.2.1 = false := Bool.eq_false_iff.mpr h2; simp [h0, h1, h2f]
  · have h1f : D.hkOwnerThick sub hk = false := Bool.eq_false_iff.mpr h1; simp [h0, h1f, h2]
  · have h1f : D.hkOwnerThick sub hk = false := Bool.eq_false_iff.mpr h1
    have h2f : hk.1.2.2.1 = false := Bool.eq_false_iff.mpr h2; simp [h0, h1f, h2f]
  · have h0f : isV = false := Bool.eq_false_iff.mpr h0; simp [h0f, h1, h2]
  · have h0f : isV = false := Bool.eq_false_iff.mpr h0
    have h2f : hk.1.2.2.1 = false := Bool.eq_false_iff.mpr h2; simp [h0f, h1, h2f]
  · have h0f : isV = false := Bool.eq_false_iff.mpr h0
    have h1f : D.hkOwnerThick sub hk = false := Bool.eq_false_iff.mpr h1; simp [h0f, h1f, h2]
  · have h0f : isV = false := Bool.eq_false_iff.mpr h0
    have h1f : D.hkOwnerThick sub hk = false := Bool.eq_false_iff.mpr h1
    have h2f : hk.1.2.2.1 = false := Bool.eq_false_iff.mpr h2; simp [h0f, h1f, h2f]

private lemma hkEnd_active (sub : SubParam ϱ) (hk : D.HalfKey) (isV : Bool) :
    D.isFrozen (D.hkEnd sub hk isV).1 = false := by
  dsimp only [hkEnd, hkUEnd, hkVEnd]
  cases isV <;> cases D.hkOwnerThick sub hk <;> simp [D.hkOwner_active, D.hkOther_active]

private lemma hkEnd_not_zeroAct (sub : SubParam ϱ) (hk : D.HalfKey) (isV : Bool) :
    D.isZeroAct (D.hkEnd sub hk isV).1 (D.gOf (D.hkEnd sub hk isV).2) (D.iOf (D.hkEnd sub hk isV).2) = false := by
  dsimp only [isZeroAct]; rw [D.hkEnd_active sub hk isV, D.xOf_gOf_iOf]
  simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
  have hw := D.hk_width_pos hk; rw [D.hkEnd_spec]
  cases D.hkEndSide sub hk isV
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : D.width hk.1.1 hk.1.2.1 ≤ D.outWidth (D.src hk.1.1) hk.1.2.1 :=
      Finset.single_le_sum (s := Finset.univ.filter (fun e => D.src e = D.src hk.1.1))
        (f := fun e => D.width e hk.1.2.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ hk.1.1, rfl⟩)
    omega
  · simp only [↓reduceIte]
    have h1 := Finset.single_le_sum (s := Finset.univ.filter (fun e => D.dst e = D.dst hk.1.1))
      (f := fun e => D.width e (xorVec (xorVec hk.1.2.1 (D.shift hk.1.1)) (D.shift e)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ hk.1.1, rfl⟩)
    rw [xorVec_self_right] at h1
    have : D.width hk.1.1 hk.1.2.1 ≤ D.inWidth (D.dst hk.1.1) (xorVec hk.1.2.1 (D.shift hk.1.1)) := h1
    omega

private def isPaired (G : SRGreedy D) (sub : SubParam ϱ) (hk : D.HalfKey) : Prop :=
  ∃ t : D.PairIdx sub, hk = D.pairE₁ G sub t ∨ hk = D.pairE₂ sub t

private abbrev PostVert (sub : SubParam ϱ) :=
  (Fin H × (Fin μ → Bool)) ⊕ (D.PairIdx sub × Fin 6)

private abbrev PostEdge (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) :=
  D.TethKey ⊕ { hk : D.HalfKey // ¬D.isPaired G sub hk } ⊕ (D.PairIdx sub × Fin 4) ⊕
    { te : D.PairIdx sub × Fin 8 // 0 < D.bundles (D.branchEquiv sub b te.1) te.2 }

private noncomputable instance (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) :
    Fintype (D.PostEdge G sub b) := by
  dsimp only [PostEdge]; infer_instance

private noncomputable def pairExtHK (G : SRGreedy D) (sub : SubParam ϱ)
    (t : D.PairIdx sub) (s4 : Fin 4) : D.HalfKey × Bool :=
  match s4.1 with
  | 0 => (D.pairE₁ G sub t, false)
  | 1 => (D.pairE₁ G sub t, true)
  | 2 => (D.pairE₂ sub t, false)
  | _ => (D.pairE₂ sub t, true)

private noncomputable def postU (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b) : D.PostVert sub :=
  match pe with
  | Sum.inl tk => Sum.inl (D.tethFrozen tk)
  | Sum.inr (Sum.inl hk) => Sum.inl (D.hkUEnd sub hk.1)
  | Sum.inr (Sum.inr (Sum.inl (t, s4))) =>
      let p := D.pairExtHK G sub t s4
      Sum.inl (D.hkEnd sub p.1 p.2)
  | Sum.inr (Sum.inr (Sum.inr te)) => Sum.inr (te.1.1, (E_perm te.1.2).1)

private noncomputable def postV (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b) : D.PostVert sub :=
  match pe with
  | Sum.inl tk => Sum.inl (D.tethActive tk)
  | Sum.inr (Sum.inl hk) => Sum.inl (D.hkVEnd sub hk.1)
  | Sum.inr (Sum.inr (Sum.inl (t, s4))) => Sum.inr (t, ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩)
  | Sum.inr (Sum.inr (Sum.inr te)) => Sum.inr (te.1.1, (E_perm te.1.2).2)

private noncomputable def postEnd (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b) (isV : Bool) : D.PostVert sub :=
  if isV then D.postV G sub b pe else D.postU G sub b pe

private noncomputable def postW (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b) : ℕ :=
  match pe with
  | Sum.inl tk => D.width tk.1.1 tk.1.2
  | Sum.inr (Sum.inl _) => b_gad * D.zUnit
  | Sum.inr (Sum.inr (Sum.inl _)) => b_gad * D.zUnit
  | Sum.inr (Sum.inr (Sum.inr te)) => D.bundles (D.branchEquiv sub b te.1.1) te.1.2 * D.zUnit

private lemma postW_pos (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b) : 0 < D.postW G sub b pe := by
  rcases pe with tk | hk | ts4 | te
  · exact tk.2.2
  · exact D.bgad_zUnit_pos
  · exact D.bgad_zUnit_pos
  · exact Nat.mul_pos te.2 D.zUnit_pos

private noncomputable def postDest (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pv : D.PostVert sub) : Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  match pv with
  | Sum.inl (v, x) =>
      if hf : D.isFrozen v = true then D.frozenPos_out sub ⟨(v, x), hf⟩
      else D.cellOfIn sub b v x
  | Sum.inr (t, s) => D.siteDest G sub b t s

private lemma postDest_pairExt_eq (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (t : D.PairIdx sub) (s4 : Fin 4) :
    D.postDest G sub b (D.postU G sub b (Sum.inr (Sum.inr (Sum.inl (t, s4))))) =
      D.postDest G sub b (D.postV G sub b (Sum.inr (Sum.inr (Sum.inl (t, s4))))) := by
  have hact := D.hkEnd_active sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2
  dsimp only [postDest, postU, postV]
  rw [dif_neg (by rw [hact]; exact Bool.false_ne_true)]
  fin_cases s4 <;> rfl

private lemma siteDest_active (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (t : D.PairIdx sub) (s : Fin 6) :
    D.isFrozen (originPos (D.siteDest G sub b t s).1) = false := by
  fin_cases s <;> dsimp only [siteDest]
  · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ false)
  · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ true)
  · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ false)
  · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ true)
  · split_ifs <;> exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ true)
  · split_ifs
    · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ false)
    · exact D.cellOfIn_active sub b _ _ (D.hkEnd_active sub _ true)

private lemma postDest_teth_ne (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (tk : D.TethKey) :
    D.postDest G sub b (D.postU G sub b (Sum.inl tk)) ≠
      D.postDest G sub b (D.postV G sub b (Sum.inl tk)) := by
  intro heq
  have hf := D.tethFrozen_isFrozen tk
  have ha := D.tethActive_isActive tk
  have h1 : D.isFrozen (originPos (D.postDest G sub b (D.postU G sub b (Sum.inl tk))).1) = true := by
    dsimp only [postDest, postU]; rw [dif_pos hf]; dsimp only [frozenPos_out]; rw [originPos_mkHostPos]; exact hf
  have h2 : D.isFrozen (originPos (D.postDest G sub b (D.postV G sub b (Sum.inl tk))).1) = false := by
    dsimp only [postDest, postV]; rw [dif_neg (by rw [ha]; exact Bool.false_ne_true)]
    exact D.cellOfIn_active sub b _ _ ha
  rw [heq, h2] at h1; exact Bool.noConfusion h1

private lemma exists_hostEdge_of_outer (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (pe : D.PostEdge G sub b)
    (hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) :
    let c₁ := D.postDest G sub b (D.postU G sub b pe)
    let c₂ := D.postDest G sub b (D.postV G sub b pe)
    ∃ e' : Fin (D.E_out sub.1),
      D.src_out sub.1 e' = c₁.1 ∧ D.dst_out sub.1 e' = c₂.1 ∧
      D.shift_out sub.1 e' = xorVec c₁.2 c₂.2 := by
  rcases pe with tk | ⟨hk, _⟩ | ⟨t, s4⟩ | ⟨⟨t, e8⟩, _⟩
  · -- Tether `tk`:
    have hf := D.tethFrozen_isFrozen tk
    have ha := D.tethActive_isActive tk
    have ha_nz := D.tethActive_not_zeroAct tk
    set isDstF := !D.isFrozen (D.src tk.1.1)
    have htf : (if isDstF then D.dst tk.1.1 else D.src tk.1.1) = (D.tethFrozen tk).1 := by
      dsimp only [isDstF, tethFrozen]
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · simp [hsf]
      · have hsf' : D.isFrozen (D.src tk.1.1) = false := Bool.eq_false_iff.mpr hsf; simp [hsf']
    have hta : (if isDstF then D.src tk.1.1 else D.dst tk.1.1) = (D.tethActive tk).1 := by
      dsimp only [isDstF, tethActive]
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · simp [hsf]
      · have hsf' : D.isFrozen (D.src tk.1.1) = false := Bool.eq_false_iff.mpr hsf; simp [hsf']
    have hxa : xorVec (D.tethFrozen tk).2 (D.shift tk.1.1) = (D.tethActive tk).2 := by
      dsimp only [tethFrozen, tethActive]
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · simp [hsf]
      · have hsf' : D.isFrozen (D.src tk.1.1) = false := Bool.eq_false_iff.mpr hsf; simp [hsf', xorVec_self_right]
    have hf' : D.isFrozen (if isDstF then D.dst tk.1.1 else D.src tk.1.1) = true := by rwa [htf]
    have ha_nz' : D.isZeroAct (if isDstF then D.src tk.1.1 else D.dst tk.1.1)
        (D.gOf (xorVec (D.tethFrozen tk).2 (D.shift tk.1.1)))
        (D.iOf (xorVec (D.tethFrozen tk).2 (D.shift tk.1.1))) = false := by rwa [hta, hxa]
    have hex := D.exists_tethHostEdge_of_tether G sub b tk.1.1 tk.2.1 (D.tethFrozen tk).2 isDstF hf' ha_nz'
    rcases hex with ⟨e', hs, hd, hsh⟩
    have hfp : D.frozenPos_out sub ⟨(if isDstF then D.dst tk.1.1 else D.src tk.1.1, (D.tethFrozen tk).2), hf'⟩ =
        D.frozenPos_out sub ⟨D.tethFrozen tk, hf⟩ := congrArg (D.frozenPos_out sub) (Subtype.ext (Prod.ext htf rfl))
    have hca : D.cellOfIn sub b (if isDstF then D.src tk.1.1 else D.dst tk.1.1) (xorVec (D.tethFrozen tk).2 (D.shift tk.1.1)) =
        D.cellOfIn sub b (D.tethActive tk).1 (D.tethActive tk).2 := by rw [hta, hxa]
    refine ⟨e', ?_, ?_, ?_⟩
    · dsimp only [postDest, postU]; rw [dif_pos hf, ← hfp]; exact hs
    · dsimp only [postDest, postV]; rw [dif_neg (by rw [ha]; exact Bool.false_ne_true), ← hca]; exact hd
    · dsimp only [postDest, postU, postV]; rw [dif_pos hf, dif_neg (by rw [ha]; exact Bool.false_ne_true), ← hfp, ← hca]; exact hsh
  · -- Unpaired `HalfKey` `hk`:
    have hu_act : D.isFrozen (D.hkUEnd sub hk).1 = false := D.hkEnd_active sub hk false
    have hv_act : D.isFrozen (D.hkVEnd sub hk).1 = false := D.hkEnd_active sub hk true
    have hu_nz : D.isZeroAct (D.hkUEnd sub hk).1 (D.gOf (D.hkUEnd sub hk).2) (D.iOf (D.hkUEnd sub hk).2) = false :=
      D.hkEnd_not_zeroAct sub hk false
    have hv_nz : D.isZeroAct (D.hkVEnd sub hk).1 (D.gOf (D.hkVEnd sub hk).2) (D.iOf (D.hkVEnd sub hk).2) = false :=
      D.hkEnd_not_zeroAct sub hk true
    set sU := D.hkEndSide sub hk false
    have hu_spec : D.hkUEnd sub hk = if sU then (D.dst hk.1.1, xorVec hk.1.2.1 (D.shift hk.1.1)) else (D.src hk.1.1, hk.1.2.1) :=
      D.hkEnd_spec sub hk false
    have hv_spec : D.hkVEnd sub hk = if D.hkEndSide sub hk true then (D.dst hk.1.1, xorVec hk.1.2.1 (D.shift hk.1.1)) else (D.src hk.1.1, hk.1.2.1) :=
      D.hkEnd_spec sub hk true
    have hsV : D.hkEndSide sub hk true = !sU := by
      dsimp only [sU, hkEndSide]; generalize D.hkOwnerThick sub hk = th; generalize hk.1.2.2.1 = s
      cases th <;> cases s <;> rfl
    have h1v : (if sU then D.dst hk.1.1 else D.src hk.1.1) = (D.hkUEnd sub hk).1 := by
      rw [hu_spec]; cases sU <;> rfl
    have h2v : (if sU then D.src hk.1.1 else D.dst hk.1.1) = (D.hkVEnd sub hk).1 := by
      rw [hv_spec, hsV]; cases sU <;> rfl
    have h2x : xorVec (D.hkUEnd sub hk).2 (D.shift hk.1.1) = (D.hkVEnd sub hk).2 := by
      rw [hu_spec, hv_spec, hsV]; cases sU <;> simp [xorVec_self_right]
    have h1_nz' : D.isZeroAct (if sU then D.dst hk.1.1 else D.src hk.1.1)
        (D.gOf (D.hkUEnd sub hk).2) (D.iOf (D.hkUEnd sub hk).2) = false := by rw [h1v]; exact hu_nz
    have h2_nz' : D.isZeroAct (if sU then D.src hk.1.1 else D.dst hk.1.1)
        (D.gOf (xorVec (D.hkUEnd sub hk).2 (D.shift hk.1.1)))
        (D.iOf (xorVec (D.hkUEnd sub hk).2 (D.shift hk.1.1))) = false := by rw [h2v, h2x]; exact hv_nz
    rcases D.exists_actHostEdge_of_active_pair G sub b hk.1.1 hk.2.1 (D.hkUEnd sub hk).2 sU h1_nz' h2_nz' with
      ⟨e', hs, hd, hsh⟩
    refine ⟨e', ?_, ?_, ?_⟩ <;> dsimp only [postDest, postU, postV]
    · rw [dif_neg (by rw [hu_act]; exact Bool.false_ne_true)]; rwa [h1v] at hs
    · rw [dif_neg (by rw [hv_act]; exact Bool.false_ne_true)]; rwa [h2v, h2x] at hd
    · rw [dif_neg (by rw [hu_act]; exact Bool.false_ne_true), dif_neg (by rw [hv_act]; exact Bool.false_ne_true)]
      rwa [h1v, h2v, h2x] at hsh
  · -- External attachment: impossible since `postDest_pairExt_eq`!
    exact absurd (D.postDest_pairExt_eq G sub b t s4) hne
  · -- Gadget edge `(t, e8)`:
    exact D.exists_actHostEdge_of_gad_sites G sub b t (E_perm e8).1 (E_perm e8).2

private abbrev OuterWire (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) :=
  { pe : D.PostEdge G sub b // D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) }

private noncomputable instance (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) :
    Fintype (D.OuterWire G sub b) := Subtype.fintype _

private noncomputable def numAtomOuter (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) : ℕ :=
  Fintype.card (D.OuterWire G sub b)

private noncomputable def outerEquiv (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub)) :
    Fin (D.numAtomOuter G sub b) ≃ D.OuterWire G sub b :=
  (Fintype.equivFin (D.OuterWire G sub b)).symm

private noncomputable def atomWidth (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) : ℕ :=
  D.postW G sub b (D.outerEquiv G sub b a).1

private noncomputable def atomSrc (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) : Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  D.postDest G sub b (D.postU G sub b (D.outerEquiv G sub b a).1)

private noncomputable def atomDst (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) : Fin (3 * 2 ^ ϱ * H) × (Fin (μ - ϱ) → Bool) :=
  D.postDest G sub b (D.postV G sub b (D.outerEquiv G sub b a).1)

private noncomputable def atomHostEdge (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) : Fin (D.E_out sub.1) :=
  (D.exists_hostEdge_of_outer G sub b (D.outerEquiv G sub b a).1 (D.outerEquiv G sub b a).2).choose

private lemma atomHostEdge_spec (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) :
    (D.atomSrc G sub b a).1 = D.src_out sub.1 (D.atomHostEdge G sub b a) ∧
    (D.atomDst G sub b a).1 = D.dst_out sub.1 (D.atomHostEdge G sub b a) ∧
    (D.atomDst G sub b a).2 = xorVec (D.atomSrc G sub b a).2 (D.shift_out sub.1 (D.atomHostEdge G sub b a)) := by
  have hsp := (D.exists_hostEdge_of_outer G sub b (D.outerEquiv G sub b a).1 (D.outerEquiv G sub b a).2).choose_spec
  refine ⟨hsp.1.symm, hsp.2.1.symm, ?_⟩
  dsimp only [atomSrc, atomDst, atomHostEdge]
  rw [hsp.2.2, ← xorVec_assoc, xorVec_self, xorVec_false_left]

private noncomputable def width_out (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) =>
      D.atomHostEdge G sub b a = e' ∧ (D.atomSrc G sub b a).2 = x'),
    D.atomWidth G sub b a

private lemma width_out_eq_sum (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) =>
        D.atomHostEdge G sub b a = e' ∧ (D.atomSrc G sub b a).2 = x'),
      D.atomWidth G sub b a) = D.width_out G sub b e' x' := rfl

private noncomputable def atomEdgeOff (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) : ℕ :=
  ∑ a' ∈ Finset.univ.filter (fun a' : Fin (D.numAtomOuter G sub b) =>
      D.atomHostEdge G sub b a' = D.atomHostEdge G sub b a ∧
      (D.atomSrc G sub b a').2 = (D.atomSrc G sub b a).2 ∧ a'.1 < a.1),
    D.atomWidth G sub b a'

private lemma atomEdgeOff_add_le (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) :
    D.atomEdgeOff G sub b a + D.atomWidth G sub b a ≤
      D.width_out G sub b (D.atomHostEdge G sub b a) (D.atomSrc G sub b a).2 := by
  set S_lt := Finset.univ.filter (fun a' : Fin (D.numAtomOuter G sub b) =>
    D.atomHostEdge G sub b a' = D.atomHostEdge G sub b a ∧
    (D.atomSrc G sub b a').2 = (D.atomSrc G sub b a).2 ∧ a'.1 < a.1)
  have hnotmem : a ∉ S_lt := by simp [S_lt]
  have hsub : insert a S_lt ⊆ Finset.univ.filter (fun a' : Fin (D.numAtomOuter G sub b) =>
      D.atomHostEdge G sub b a' = D.atomHostEdge G sub b a ∧
      (D.atomSrc G sub b a').2 = (D.atomSrc G sub b a).2) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hx ⊢
    rcases hx with rfl | ⟨h1, h2, _⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
  calc D.atomEdgeOff G sub b a + D.atomWidth G sub b a
      = ∑ a' ∈ insert a S_lt, D.atomWidth G sub b a' := by rw [Finset.sum_insert hnotmem, Nat.add_comm]; rfl
    _ ≤ D.width_out G sub b (D.atomHostEdge G sub b a) (D.atomSrc G sub b a).2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

private lemma atom_not_frozen_of_nonTeth (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (a : Fin (D.numAtomOuter G sub b)) :
    D.isFrozen (originPos (D.atomDst G sub b a).1) = false ∧
    (D.isFrozen (originPos (D.atomSrc G sub b a).1) = true →
      ∃ tk : D.TethKey, (D.outerEquiv G sub b a).1 = Sum.inl tk) := by
  have hne := (D.outerEquiv G sub b a).2
  rcases hpe : (D.outerEquiv G sub b a).1 with tk | ⟨hk, _⟩ | ⟨t, s4⟩ | ⟨⟨t, e8⟩, _⟩
  · refine ⟨?_, fun _ => ⟨tk, rfl⟩⟩
    dsimp only [atomDst, postDest, postV]; rw [hpe]; dsimp only [postV]
    have ha := D.tethActive_isActive tk; rw [dif_neg (by rw [ha]; exact Bool.false_ne_true)]
    exact D.cellOfIn_active sub b _ _ ha
  · have hu : D.isFrozen (D.hkUEnd sub hk).1 = false := D.hkEnd_active sub hk false
    have hv : D.isFrozen (D.hkVEnd sub hk).1 = false := D.hkEnd_active sub hk true
    have h1 : D.isFrozen (originPos (D.atomSrc G sub b a).1) = false := by
      dsimp only [atomSrc, postDest, postU]; rw [hpe]; dsimp only [postU]
      rw [dif_neg (by rw [hu]; exact Bool.false_ne_true)]; exact D.cellOfIn_active sub b _ _ hu
    have h2 : D.isFrozen (originPos (D.atomDst G sub b a).1) = false := by
      dsimp only [atomDst, postDest, postV]; rw [hpe]; dsimp only [postV]
      rw [dif_neg (by rw [hv]; exact Bool.false_ne_true)]; exact D.cellOfIn_active sub b _ _ hv
    exact ⟨h2, fun h => by rw [h1] at h; exact Bool.noConfusion h⟩
  · rw [hpe] at hne; exact absurd (D.postDest_pairExt_eq G sub b t s4) hne
  · have h1 : D.isFrozen (originPos (D.atomSrc G sub b a).1) = false := by
      dsimp only [atomSrc, postDest, postU]; rw [hpe]; exact D.siteDest_active G sub b t (E_perm e8).1
    have h2 : D.isFrozen (originPos (D.atomDst G sub b a).1) = false := by
      dsimp only [atomDst, postDest, postV]; rw [hpe]; exact D.siteDest_active G sub b t (E_perm e8).2
    exact ⟨h2, fun h => by rw [h1] at h; exact Bool.noConfusion h⟩

private lemma width_out_dvd_z (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool)
    (hact : (!D.isFrozen (originPos (D.src_out sub.1 e')) && !D.isFrozen (originPos (D.dst_out sub.1 e'))) = true) :
    D.zUnit ∣ D.width_out G sub b e' x' := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact
  dsimp only [width_out]
  refine Finset.dvd_sum fun a ha => ?_
  have he_eq : D.atomHostEdge G sub b a = e' := (Finset.mem_filter.mp ha).2.1
  have hsrc_act : D.isFrozen (originPos (D.atomSrc G sub b a).1) = false := by
    rw [(D.atomHostEdge_spec G sub b a).1, he_eq]; exact hact.1
  dsimp only [atomWidth]
  rcases hpe : (D.outerEquiv G sub b a).1 with tk | ⟨hk, _⟩ | ⟨t, s4⟩ | ⟨⟨t, e8⟩, _⟩
  · exfalso
    have hf := D.tethFrozen_isFrozen tk
    dsimp only [atomSrc] at hsrc_act; rw [hpe] at hsrc_act; dsimp only [postU, postDest] at hsrc_act
    rw [dif_pos hf] at hsrc_act; dsimp only [frozenPos_out] at hsrc_act
    rw [originPos_mkHostPos, hf] at hsrc_act; exact Bool.noConfusion hsrc_act
  · exact dvd_mul_left D.zUnit b_gad
  · exact dvd_mul_left D.zUnit b_gad
  · exact dvd_mul_left D.zUnit _

private lemma width_out_guard (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (hguard : ∀ e x, D.width e x = 0 ∨ u ≤ D.width e x)
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool) :
    D.width_out G sub b e' x' = 0 ∨ D.zUnit ≤ D.width_out G sub b e' x' := by
  set S := Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) =>
    D.atomHostEdge G sub b a = e' ∧ (D.atomSrc G sub b a).2 = x')
  rcases S.eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · left; change ∑ a ∈ S, D.atomWidth G sub b a = 0; rw [hemp, Finset.sum_empty]
  · right
    have hle : D.atomWidth G sub b a ≤ D.width_out G sub b e' x' :=
      Finset.single_le_sum (f := D.atomWidth G sub b) (fun _ _ => Nat.zero_le _) ha
    have ha_ge : D.zUnit ≤ D.atomWidth G sub b a := by
      dsimp only [atomWidth]
      rcases (D.outerEquiv G sub b a).1 with tk | hk | ts4 | te
      · rcases hguard tk.1.1 tk.1.2 with h0 | hu
        · exact absurd h0 (Nat.ne_of_gt tk.2.2)
        · exact le_trans (Nat.div_le_self u (2 * b_gad)) hu
      · exact Nat.le_mul_of_pos_left D.zUnit (by have := D.hb_gad; omega)
      · exact Nat.le_mul_of_pos_left D.zUnit (by have := D.hb_gad; omega)
      · exact Nat.le_mul_of_pos_left D.zUnit te.2
    exact le_trans ha_ge hle

/-! ### Section 4B: Cells, Site Port Decoding, Attachments, and Port Maps -/

private abbrev CellInType (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = false ∧ D.cellOfIn sub b vx.1 vx.2 = (v', x') }

private abbrev CellAuxType (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  { ts : D.PairIdx sub × Fin 6 // D.siteDest G sub b ts.1 ts.2 = (v', x') }

private abbrev CellIntType (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  { pe : D.PostEdge G sub b //
    D.postDest G sub b (D.postU G sub b pe) = (v', x') ∧
    D.postDest G sub b (D.postV G sub b pe) = (v', x') }

private abbrev CellAttType (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  { eb : D.PostEdge G sub b × Bool //
    D.isFrozen (originPos v') = false ∧
    D.postDest G sub b (D.postEnd G sub b eb.1 eb.2) = (v', x') }

private noncomputable instance (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fintype (D.CellInType sub b v' x') := Subtype.fintype _
private noncomputable instance (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fintype (D.CellAuxType G sub b v' x') := Subtype.fintype _
private noncomputable instance (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fintype (D.CellIntType G sub b v' x') := Subtype.fintype _
private noncomputable instance (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fintype (D.CellAttType G sub b v' x') := Subtype.fintype _

private noncomputable def cellNumIn (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  Fintype.card (D.CellInType sub b v' x')
private noncomputable def cellInEquiv (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fin (D.cellNumIn sub b v' x') ≃ D.CellInType sub b v' x' :=
  (Fintype.equivFin _).symm
private noncomputable def cellInList (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) (q : Fin (D.cellNumIn sub b v' x')) :
    Fin H × (Fin μ → Bool) :=
  (D.cellInEquiv sub b v' x' q).1

private noncomputable def cellNumAux (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  Fintype.card (D.CellAuxType G sub b v' x')
private noncomputable def cellAuxEquiv (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fin (D.cellNumAux G sub b v' x') ≃ D.CellAuxType G sub b v' x' :=
  (Fintype.equivFin _).symm
private noncomputable def cellAuxType (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) (a : Fin (D.cellNumAux G sub b v' x')) :
    Fin numGad × Fin 6 :=
  (D.branchEquiv sub b (D.cellAuxEquiv G sub b v' x' a).1.1, (D.cellAuxEquiv G sub b v' x' a).1.2)

private noncomputable def cellNumIntBundles (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  Fintype.card (D.CellIntType G sub b v' x')
private noncomputable def cellIntEquiv (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fin (D.cellNumIntBundles G sub b v' x') ≃ D.CellIntType G sub b v' x' :=
  (Fintype.equivFin _).symm
private noncomputable def cellIntBundleWidth (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) (ib : Fin (D.cellNumIntBundles G sub b v' x')) : ℕ :=
  D.postW G sub b (D.cellIntEquiv G sub b v' x' ib).1

private noncomputable def cellNumAtt (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  Fintype.card (D.CellAttType G sub b v' x')
private noncomputable def cellAttEquiv (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    Fin (D.cellNumAtt G sub b v' x') ≃ D.CellAttType G sub b v' x' :=
  (Fintype.equivFin _).symm

private def siteEdgeLen (γ : Fin numGad) (s : Fin 6) (e8 : Fin 8) : ℕ :=
  if (E_perm e8).1 = s ∨ (E_perm e8).2 = s then D.bundles γ e8 * D.zUnit else 0

private def siteEdgeOff (γ : Fin numGad) (s : Fin 6) (e8 : Fin 8) : ℕ :=
  (if s.1 < 4 then b_gad * D.zUnit else 0) +
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin 8 => e'.1 < e8.1), D.siteEdgeLen γ s e'

private lemma siteEdgeOff_add_le (γ : Fin numGad) (s : Fin 6) (e8 : Fin 8) :
    D.siteEdgeOff γ s e8 + D.siteEdgeLen γ s e8 ≤ siteArityOf b_gad D.bundles D.zUnit γ s := by
  have hsum : (∑ e' : Fin 8, D.siteEdgeLen γ s e') =
      D.siteEdgeLen γ s 0 + (D.siteEdgeLen γ s 1 + (D.siteEdgeLen γ s 2 + (D.siteEdgeLen γ s 3 +
        (D.siteEdgeLen γ s 4 + (D.siteEdgeLen γ s 5 + (D.siteEdgeLen γ s 6 + D.siteEdgeLen γ s 7)))))) := by
    simp [Fin.sum_univ_eight, add_assoc]
  have hsub : insert e8 (Finset.univ.filter (fun e' : Fin 8 => e'.1 < e8.1)) ⊆ Finset.univ := Finset.subset_univ _
  have hnotmem : e8 ∉ Finset.univ.filter (fun e' : Fin 8 => e'.1 < e8.1) := by simp
  have hle : (∑ e' ∈ Finset.univ.filter (fun e' : Fin 8 => e'.1 < e8.1), D.siteEdgeLen γ s e') + D.siteEdgeLen γ s e8 ≤
      ∑ e' : Fin 8, D.siteEdgeLen γ s e' := by
    rw [Nat.add_comm, ← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  dsimp only [siteEdgeOff, siteArityOf]
  change (if s.1 < 4 then b_gad * D.zUnit else 0) +
      (∑ e' ∈ Finset.univ.filter (fun e' : Fin 8 => e'.1 < e8.1), D.siteEdgeLen γ s e') + D.siteEdgeLen γ s e8 ≤
    (if s.1 < 4 then b_gad * D.zUnit else 0) +
      (D.siteEdgeLen γ s 0 + (D.siteEdgeLen γ s 1 + (D.siteEdgeLen γ s 2 + (D.siteEdgeLen γ s 3 +
        (D.siteEdgeLen γ s 4 + (D.siteEdgeLen γ s 5 + (D.siteEdgeLen γ s 6 + D.siteEdgeLen γ s 7)))))))
  rw [← hsum]; omega

private lemma siteArity_le_five_bgad_z (γ : Fin numGad) (s : Fin 6) :
    siteArityOf b_gad D.bundles D.zUnit γ s ≤ 5 * (b_gad * D.zUnit) := by
  have hsum_nat : (∑ e : Fin 8, D.bundles γ e) ≤ 4 * b_gad := by
    have hR : ((∑ e : Fin 8, D.bundles γ e : ℕ) : ℝ) < ((4 * b_gad : ℕ) : ℝ) := by
      have hb := D.hbundles_sum γ; rw [Nat.cast_sum]
      have hlam := D.hlam_lt; have hbg : (0 : ℝ) < (b_gad : ℝ) := Nat.cast_pos.mpr (by have := D.hb_gad; omega)
      push_cast; nlinarith
    exact le_of_lt (Nat.cast_lt.mp hR)
  have h8 : D.siteEdgeLen γ s 0 + (D.siteEdgeLen γ s 1 + (D.siteEdgeLen γ s 2 + (D.siteEdgeLen γ s 3 +
      (D.siteEdgeLen γ s 4 + (D.siteEdgeLen γ s 5 + (D.siteEdgeLen γ s 6 + D.siteEdgeLen γ s 7)))))) ≤
      (∑ e : Fin 8, D.bundles γ e) * D.zUnit := by
    rw [Finset.sum_mul, Fin.sum_univ_eight]
    have hle : ∀ e : Fin 8, D.siteEdgeLen γ s e ≤ D.bundles γ e * D.zUnit := fun e => by
      dsimp only [siteEdgeLen]; split_ifs <;> omega
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
    omega
  have hmul : (∑ e : Fin 8, D.bundles γ e) * D.zUnit ≤ 4 * (b_gad * D.zUnit) := by
    calc (∑ e : Fin 8, D.bundles γ e) * D.zUnit ≤ (4 * b_gad) * D.zUnit := Nat.mul_le_mul_right _ hsum_nat
      _ = 4 * (b_gad * D.zUnit) := by ring
  dsimp only [siteArityOf]
  have hext : (if s.1 < 4 then b_gad * D.zUnit else 0) ≤ b_gad * D.zUnit := by split_ifs <;> omega
  change (if s.1 < 4 then b_gad * D.zUnit else 0) +
    (D.siteEdgeLen γ s 0 + (D.siteEdgeLen γ s 1 + (D.siteEdgeLen γ s 2 + (D.siteEdgeLen γ s 3 +
      (D.siteEdgeLen γ s 4 + (D.siteEdgeLen γ s 5 + (D.siteEdgeLen γ s 6 + D.siteEdgeLen γ s 7))))))) ≤ _
  omega

private lemma siteArity_le_five_B (γ : Fin numGad) (s : Fin 6) :
    siteArityOf b_gad D.bundles D.zUnit γ s ≤ 5 * B := by
  have h1 := D.siteArity_le_five_bgad_z γ s
  have h2 := D.two_mul_bgad_zUnit
  have h3 := D.huB
  omega

private lemma fin_append_val_cases {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (p : Fin (m + n)) :
    (∀ h : p.1 < m, Fin.append f g p = f ⟨p.1, h⟩) ∧
    (∀ h : ¬p.1 < m, Fin.append f g p = g ⟨p.1 - m, by omega⟩) := by
  constructor
  · intro h; simp [Fin.append, Fin.addCases, h]; rfl
  · intro h; simp [Fin.append, Fin.addCases, h]; congr 1

private def decode8 (l : Fin 8 → ℕ)
    (q : Fin (l 0 + (l 1 + (l 2 + (l 3 + (l 4 + (l 5 + (l 6 + l 7)))))))) :
    Σ e8 : Fin 8, Fin (l e8) :=
  let q0 := q.1
  if h0 : q0 < l 0 then ⟨0, ⟨q0, h0⟩⟩
  else if h1 : q0 - l 0 < l 1 then ⟨1, ⟨q0 - l 0, h1⟩⟩
  else if h2 : q0 - l 0 - l 1 < l 2 then ⟨2, ⟨q0 - l 0 - l 1, h2⟩⟩
  else if h3 : q0 - l 0 - l 1 - l 2 < l 3 then ⟨3, ⟨q0 - l 0 - l 1 - l 2, h3⟩⟩
  else if h4 : q0 - l 0 - l 1 - l 2 - l 3 < l 4 then ⟨4, ⟨q0 - l 0 - l 1 - l 2 - l 3, h4⟩⟩
  else if h5 : q0 - l 0 - l 1 - l 2 - l 3 - l 4 < l 5 then ⟨5, ⟨q0 - l 0 - l 1 - l 2 - l 3 - l 4, h5⟩⟩
  else if h6 : q0 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5 < l 6 then ⟨6, ⟨q0 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5, h6⟩⟩
  else ⟨7, ⟨q0 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5 - l 6, by have := q.2; omega⟩⟩

private lemma sigma_fin_val_eq {n : ℕ} {l : Fin n → ℕ} {x : Σ k : Fin n, Fin (l k)}
    {k : Fin n} {r : Fin (l k)} (h : x = ⟨k, r⟩) : x.1 = k ∧ x.2.1 = r.1 := by
  subst h; exact ⟨rfl, rfl⟩

private lemma decode8_pos (l : Fin 8 → ℕ)
    (q : Fin (l 0 + (l 1 + (l 2 + (l 3 + (l 4 + (l 5 + (l 6 + l 7)))))))) :
    q.1 = (∑ e' ∈ Finset.univ.filter (fun e' : Fin 8 => e'.1 < (decode8 l q).1.1), l e') + (decode8 l q).2.1 := by
  rw [Finset.sum_filter, Fin.sum_univ_eight]
  by_cases h0 : q.1 < l 0
  · have hd : decode8 l q = ⟨0, ⟨q.1, h0⟩⟩ := by dsimp only [decode8]; rw [dif_pos h0]
    rcases sigma_fin_val_eq hd with ⟨h1, h2⟩; simp [h1, h2]
  by_cases h1 : q.1 - l 0 < l 1
  · have hd : decode8 l q = ⟨1, ⟨q.1 - l 0, h1⟩⟩ := by dsimp only [decode8]; rw [dif_neg h0, dif_pos h1]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  by_cases h2 : q.1 - l 0 - l 1 < l 2
  · have hd : decode8 l q = ⟨2, ⟨q.1 - l 0 - l 1, h2⟩⟩ := by
      dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_pos h2]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  by_cases h3 : q.1 - l 0 - l 1 - l 2 < l 3
  · have hd : decode8 l q = ⟨3, ⟨q.1 - l 0 - l 1 - l 2, h3⟩⟩ := by
      dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  by_cases h4 : q.1 - l 0 - l 1 - l 2 - l 3 < l 4
  · have hd : decode8 l q = ⟨4, ⟨q.1 - l 0 - l 1 - l 2 - l 3, h4⟩⟩ := by
      dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  by_cases h5 : q.1 - l 0 - l 1 - l 2 - l 3 - l 4 < l 5
  · have hd : decode8 l q = ⟨5, ⟨q.1 - l 0 - l 1 - l 2 - l 3 - l 4, h5⟩⟩ := by
      dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  by_cases h6 : q.1 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5 < l 6
  · have hd : decode8 l q = ⟨6, ⟨q.1 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5, h6⟩⟩ := by
      dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6]
    rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega
  have hd : decode8 l q = ⟨7, ⟨q.1 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5 - l 6, by have := q.2; omega⟩⟩ := by
    dsimp only [decode8]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6]
  rcases sigma_fin_val_eq hd with ⟨ha, hb⟩; simp [ha, hb]; omega

private lemma decode8_append {α : Type*} (l : Fin 8 → ℕ) (f : ∀ e : Fin 8, Fin (l e) → α)
    (q : Fin (l 0 + (l 1 + (l 2 + (l 3 + (l 4 + (l 5 + (l 6 + l 7)))))))) :
    Fin.append (f 0) (Fin.append (f 1) (Fin.append (f 2) (Fin.append (f 3)
      (Fin.append (f 4) (Fin.append (f 5) (Fin.append (f 6) (f 7))))))) q =
      f (decode8 l q).1 (decode8 l q).2 := by
  dsimp only [decode8]
  by_cases h0 : q.1 < l 0
  · rw [dif_pos h0, (fin_append_val_cases (f 0) _ q).1 h0]
  rw [dif_neg h0, (fin_append_val_cases (f 0) _ q).2 h0]
  by_cases h1 : q.1 - l 0 < l 1
  · rw [dif_pos h1, (fin_append_val_cases (f 1) _ _).1 h1]
  rw [dif_neg h1, (fin_append_val_cases (f 1) _ _).2 h1]
  by_cases h2 : q.1 - l 0 - l 1 < l 2
  · rw [dif_pos h2, (fin_append_val_cases (f 2) _ _).1 h2]
  rw [dif_neg h2, (fin_append_val_cases (f 2) _ _).2 h2]
  by_cases h3 : q.1 - l 0 - l 1 - l 2 < l 3
  · rw [dif_pos h3, (fin_append_val_cases (f 3) _ _).1 h3]
  rw [dif_neg h3, (fin_append_val_cases (f 3) _ _).2 h3]
  by_cases h4 : q.1 - l 0 - l 1 - l 2 - l 3 < l 4
  · rw [dif_pos h4, (fin_append_val_cases (f 4) _ _).1 h4]
  rw [dif_neg h4, (fin_append_val_cases (f 4) _ _).2 h4]
  by_cases h5 : q.1 - l 0 - l 1 - l 2 - l 3 - l 4 < l 5
  · rw [dif_pos h5, (fin_append_val_cases (f 5) _ _).1 h5]
  rw [dif_neg h5, (fin_append_val_cases (f 5) _ _).2 h5]
  by_cases h6 : q.1 - l 0 - l 1 - l 2 - l 3 - l 4 - l 5 < l 6
  · rw [dif_pos h6, (fin_append_val_cases (f 6) _ _).1 h6]
  rw [dif_neg h6, (fin_append_val_cases (f 6) _ _).2 h6]

private noncomputable def sitePortDecode (γ : Fin numGad) (s : Fin 6)
    (p : Fin (siteArityOf b_gad D.bundles D.zUnit γ s)) :
    (Σ' (_ : s.1 < 4), Fin (b_gad * D.zUnit)) ⊕
    (Σ' (e8 : Fin 8) (_ : (E_perm e8).1 = s ∨ (E_perm e8).2 = s) (_ : 0 < D.bundles γ e8),
      Fin (D.bundles γ e8 * D.zUnit)) :=
  let extLen := if s.1 < 4 then b_gad * D.zUnit else 0
  if h0 : p.1 < extLen then
    have hs4 : s.1 < 4 := by by_contra hc; simp only [extLen, if_neg hc] at h0; exact Nat.not_lt_zero _ h0
    Sum.inl ⟨hs4, ⟨p.1, by simpa [extLen, hs4] using h0⟩⟩
  else
    let q : Fin (D.siteEdgeLen γ s 0 + (D.siteEdgeLen γ s 1 + (D.siteEdgeLen γ s 2 +
        (D.siteEdgeLen γ s 3 + (D.siteEdgeLen γ s 4 + (D.siteEdgeLen γ s 5 +
          (D.siteEdgeLen γ s 6 + D.siteEdgeLen γ s 7))))))) :=
      ⟨p.1 - extLen, by have hp := p.2; dsimp only [siteArityOf] at hp; dsimp only [extLen, siteEdgeLen]; omega⟩
    let res := decode8 (D.siteEdgeLen γ s) q
    have hinc : (E_perm res.1).1 = s ∨ (E_perm res.1).2 = s := by
      by_contra hc; have hlt := res.2.2; simp only [siteEdgeLen, if_neg hc] at hlt; exact Nat.not_lt_zero _ hlt
    have hoff : res.2.1 < D.bundles γ res.1 * D.zUnit :=
      Nat.lt_of_lt_of_eq res.2.2 (by dsimp only [siteEdgeLen]; rw [if_pos hinc])
    have hpos : 0 < D.bundles γ res.1 := by
      by_contra hc; have h0 : D.bundles γ res.1 = 0 := by omega
      rw [h0, zero_mul] at hoff; exact Nat.not_lt_zero _ hoff
    Sum.inr ⟨res.1, hinc, hpos, ⟨res.2.1, hoff⟩⟩

private lemma sitePortDecode_spec (γ : Fin numGad) (s : Fin 6)
    (p : Fin (siteArityOf b_gad D.bundles D.zUnit γ s)) :
    match D.sitePortDecode γ s p with
    | Sum.inl ⟨_, off⟩ => p.1 = off.1
    | Sum.inr ⟨e8, _, _, off⟩ => p.1 = D.siteEdgeOff γ s e8 + off.1 := by
  dsimp only [sitePortDecode]
  by_cases h0 : p.1 < (if s.1 < 4 then b_gad * D.zUnit else 0)
  · rw [dif_pos h0]
  · rw [dif_neg h0]; dsimp only [siteEdgeOff]
    have hpos := decode8_pos (D.siteEdgeLen γ s)
      ⟨p.1 - (if s.1 < 4 then b_gad * D.zUnit else 0), by
        have hp := p.2; dsimp only [siteArityOf] at hp; dsimp only [siteEdgeLen]; omega⟩
    dsimp only at hpos; omega

private lemma sitePortDecode_append (γ : Fin numGad) (s : Fin 6)
    (extA : Fin 4 → Fin (b_gad * D.zUnit) → Bool)
    (wireBits : (e : Fin 8) → Fin (D.bundles γ e * D.zUnit) → Bool)
    (p : Fin (siteArityOf b_gad D.bundles D.zUnit γ s)) :
    let extVec : Fin (if s.1 < 4 then b_gad * D.zUnit else 0) → Bool := fun j =>
      if hs : s.1 < 4 then extA ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
    let slice (e8 : Fin 8) : Fin (if (E_perm e8).1 = s ∨ (E_perm e8).2 = s then D.bundles γ e8 * D.zUnit else 0) → Bool :=
      if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then fun j => wireBits e8 (j.cast (if_pos h)) else fun _ => false
    Fin.append extVec
      (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
        (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
          (Fin.append (slice 6) (slice 7)))))))) p =
      match D.sitePortDecode γ s p with
      | Sum.inl ⟨hs, off⟩ => extA ⟨s.1, hs⟩ off
      | Sum.inr ⟨e8, _, _, off⟩ => wireBits e8 off := by
  intro extVec slice
  dsimp only [sitePortDecode]
  by_cases h0 : p.1 < (if s.1 < 4 then b_gad * D.zUnit else 0)
  · rw [dif_pos h0, (fin_append_val_cases _ _ p).1 h0]
    have hs4 : s.1 < 4 := by by_contra hc; simp only [if_neg hc] at h0; exact Nat.not_lt_zero _ h0
    dsimp only [extVec]; rw [dif_pos hs4]; rfl
  · rw [dif_neg h0, (fin_append_val_cases _ _ p).2 h0]
    have happ := decode8_append (D.siteEdgeLen γ s) slice
      ⟨p.1 - (if s.1 < 4 then b_gad * D.zUnit else 0), by
        have hp := p.2; dsimp only [siteArityOf] at hp; dsimp only [siteEdgeLen]; omega⟩
    refine happ.trans ?_
    set res := decode8 (D.siteEdgeLen γ s)
      ⟨p.1 - (if s.1 < 4 then b_gad * D.zUnit else 0), by
        have hp := p.2; dsimp only [siteArityOf] at hp; dsimp only [siteEdgeLen]; omega⟩
    have hinc : (E_perm res.1).1 = s ∨ (E_perm res.1).2 = s := by
      by_contra hc; have hlt := res.2.2; simp only [siteEdgeLen, if_neg hc] at hlt; exact Nat.not_lt_zero _ hlt
    dsimp only [slice]; rw [dif_pos hinc]; rfl

private noncomputable def cellAttLeft (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (pe : D.PostEdge G sub b) (isV : Bool)
    (hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x')) :
    ℕ × ℕ × ℕ × ℕ × ℕ :=
  match pe, isV, hdest with
  | Sum.inl tk, true, hdest =>
      have ha : D.isFrozen (D.tethActive tk).1 = false := D.tethActive_isActive tk
      have hc : D.cellOfIn sub b (D.tethActive tk).1 (D.tethActive tk).2 = (v', x') := by
        have h1 : D.postDest G sub b (Sum.inl (D.tethActive tk)) = (v', x') := hdest
        dsimp only [postDest] at h1
        rwa [dif_neg (by rw [ha]; exact Bool.false_ne_true)] at h1
      let q := (D.cellInEquiv sub b v' x').symm ⟨D.tethActive tk, ha, hc⟩
      let isDstA := D.isFrozen (D.src tk.1.1)
      (0, q.1, tk.1.1.1, if isDstA then 1 else 0, 0)
  | Sum.inl _, false, _ => (0, 0, 0, 0, 0)
  | Sum.inr (Sum.inl hk), isV, hdest =>
      have ha : D.isFrozen (D.hkEnd sub hk.1 isV).1 = false := D.hkEnd_active sub hk.1 isV
      have hc : D.cellOfIn sub b (D.hkEnd sub hk.1 isV).1 (D.hkEnd sub hk.1 isV).2 = (v', x') := by
        have h1 : D.postDest G sub b (Sum.inl (D.hkEnd sub hk.1 isV)) = (v', x') := by
          cases isV <;> exact hdest
        dsimp only [postDest] at h1; rwa [dif_neg (by rw [ha]; exact Bool.false_ne_true)] at h1
      let q := (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub hk.1 isV, ha, hc⟩
      (0, q.1, hk.1.1.1.1, if D.hkEndSide sub hk.1 isV then 1 else 0, D.hkStartBit hk.1)
  | Sum.inr (Sum.inr (Sum.inl (t, s4))), false, hdest =>
      let p := D.pairExtHK G sub t s4
      have ha : D.isFrozen (D.hkEnd sub p.1 p.2).1 = false := D.hkEnd_active sub p.1 p.2
      have hc : D.cellOfIn sub b (D.hkEnd sub p.1 p.2).1 (D.hkEnd sub p.1 p.2).2 = (v', x') := by
        have h1 : D.postDest G sub b (Sum.inl (D.hkEnd sub p.1 p.2)) = (v', x') := hdest
        dsimp only [postDest] at h1
        rwa [dif_neg (by rw [ha]; exact Bool.false_ne_true)] at h1
      let q := (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub p.1 p.2, ha, hc⟩
      (0, q.1, p.1.1.1.1, if D.hkEndSide sub p.1 p.2 then 1 else 0, D.hkStartBit p.1)
  | Sum.inr (Sum.inr (Sum.inl (t, s4))), true, hdest =>
      let s : Fin 6 := ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩
      have hs : D.siteDest G sub b t s = (v', x') := hdest
      let a := (D.cellAuxEquiv G sub b v' x').symm ⟨(t, s), hs⟩
      (1, a.1, 0, 0, 0)
  | Sum.inr (Sum.inr (Sum.inr te)), isV, hdest =>
      let s : Fin 6 := if isV then (E_perm te.1.2).2 else (E_perm te.1.2).1
      have hs : D.siteDest G sub b te.1.1 s = (v', x') := by cases isV <;> exact hdest
      let a := (D.cellAuxEquiv G sub b v' x').symm ⟨(te.1.1, s), hs⟩
      (1, a.1, 0, 0, D.siteEdgeOff (D.branchEquiv sub b te.1.1) s te.1.2)

private noncomputable def cellAttOf (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (z : D.CellAttType G sub b v' x') : Fin 7 → ℕ :=
  let eb := z.1
  let hdest := z.2.2
  let pe := eb.1; let isV := eb.2
  let isOuter : Bool := decide (D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe))
  let bunIdx : ℕ :=
    if hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) then
      ((D.outerEquiv G sub b).symm ⟨pe, hne⟩).1
    else
      have heq : D.postDest G sub b (D.postU G sub b pe) = D.postDest G sub b (D.postV G sub b pe) :=
        Classical.not_not.mp hne
      have hu : D.postDest G sub b (D.postU G sub b pe) = (v', x') := by
        have hdest' : D.postDest G sub b (if isV then D.postV G sub b pe else D.postU G sub b pe) = (v', x') := hdest
        by_cases his : isV = true
        · rw [if_pos his] at hdest'; exact heq.trans hdest'
        · rw [if_neg his] at hdest'; exact hdest'
      have hv : D.postDest G sub b (D.postV G sub b pe) = (v', x') := heq.symm.trans hu
      ((D.cellIntEquiv G sub b v' x').symm ⟨pe, hu, hv⟩).1
  let leftFields := D.cellAttLeft G sub b v' x' pe isV hdest
  fun idx : Fin 7 =>
    match idx.1 with
    | 0 => leftFields.1
    | 1 => leftFields.2.1
    | 2 => leftFields.2.2.1
    | 3 => leftFields.2.2.2.1
    | 4 => leftFields.2.2.2.2
    | 5 => if isOuter then 1 else 0
    | _ => bunIdx

private noncomputable def cellAtt (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (j : Fin (D.cellNumAtt G sub b v' x')) : Fin 7 → ℕ :=
  D.cellAttOf G sub b v' x' (D.cellAttEquiv G sub b v' x' j)

private abbrev OutPort (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  (Σ' (e' : Fin (D.E_out sub.1)) (_ : D.src_out sub.1 e' = v'), Fin (D.width_out G sub b e' x')) ⊕
  (Σ' (e' : Fin (D.E_out sub.1)) (_ : D.dst_out sub.1 e' = v'),
    Fin (D.width_out G sub b e' (xorVec x' (D.shift_out sub.1 e'))))

private noncomputable def wireOfPostEdge (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (pe : D.PostEdge G sub b) (isV : Bool)
    (hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x'))
    (off : Fin (D.postW G sub b pe)) :
    (Σ ib : Fin (D.cellNumIntBundles G sub b v' x'), Fin (D.cellIntBundleWidth G sub b v' x' ib)) ⊕
    D.OutPort G sub b v' x' :=
  if hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) then
    let ao : Fin (D.numAtomOuter G sub b) := (D.outerEquiv G sub b).symm ⟨pe, hne⟩
    have hao_eq : (D.outerEquiv G sub b ao).1 = pe := by simp [ao]
    have hw_eq : D.atomWidth G sub b ao = D.postW G sub b pe := by dsimp only [atomWidth]; rw [hao_eq]
    let e' := D.atomHostEdge G sub b ao
    have hsp := D.atomHostEdge_spec G sub b ao
    have hoff_lt : D.atomEdgeOff G sub b ao + off.1 < D.width_out G sub b e' (D.atomSrc G sub b ao).2 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq off.2 hw_eq.symm) _) (D.atomEdgeOff_add_le G sub b ao)
    if hisV : isV = true then
      have hdst_eq : D.atomDst G sub b ao = (v', x') := by
        dsimp only [atomDst]; rw [hao_eq]
        simpa [postEnd, hisV] using hdest
      have hdst1 : D.dst_out sub.1 e' = v' := hsp.2.1.symm.trans (congrArg Prod.fst hdst_eq)
      have hx_eq : xorVec x' (D.shift_out sub.1 e') = (D.atomSrc G sub b ao).2 := by
        have hx' : x' = (D.atomDst G sub b ao).2 := (congrArg Prod.snd hdst_eq).symm
        rw [hx', hsp.2.2, xorVec_self_right]
      Sum.inr (Sum.inr ⟨e', hdst1, ⟨D.atomEdgeOff G sub b ao + off.1, hx_eq ▸ hoff_lt⟩⟩)
    else
      have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
        dsimp only [atomSrc]; rw [hao_eq]
        simpa [postEnd, hisV] using hdest
      have hsrc1 : D.src_out sub.1 e' = v' := hsp.1.symm.trans (congrArg Prod.fst hsrc_eq)
      have hx_eq : x' = (D.atomSrc G sub b ao).2 := (congrArg Prod.snd hsrc_eq).symm
      Sum.inr (Sum.inl ⟨e', hsrc1, ⟨D.atomEdgeOff G sub b ao + off.1, hx_eq ▸ hoff_lt⟩⟩)
  else
    have heq : D.postDest G sub b (D.postU G sub b pe) = D.postDest G sub b (D.postV G sub b pe) :=
      Classical.not_not.mp hne
    have hu : D.postDest G sub b (D.postU G sub b pe) = (v', x') := by
      dsimp only [postEnd] at hdest; cases isV <;> simp only [↓reduceIte, Bool.false_eq_true] at hdest
      · exact hdest
      · exact heq.trans hdest
    have hv : D.postDest G sub b (D.postV G sub b pe) = (v', x') := heq.symm.trans hu
    let ib := (D.cellIntEquiv G sub b v' x').symm ⟨pe, hu, hv⟩
    have hib_eq : D.cellIntBundleWidth G sub b v' x' ib = D.postW G sub b pe := by
      dsimp only [cellIntBundleWidth, ib]; rw [Equiv.apply_symm_apply]
    Sum.inl ⟨ib, off.cast hib_eq.symm⟩

private lemma exists_tethDefaultEdge (sub : SubParam ϱ)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (e : Fin E) (isDst : Bool)
    (he : if isDst then D.dst e = vx.1.1 else D.src e = vx.1.1) :
    Nonempty (Fin (D.E_out sub.1)) := by
  have hv_f : D.isFrozen vx.1.1 = true := vx.2
  have hv_other_act : D.isFrozen (if isDst then D.src e else D.dst e) = false := by
    have hno := D.hnoFF e; cases isDst
    · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
      cases ha : D.isFrozen (D.dst e)
      · rfl
      · exact absurd ⟨he.symm ▸ hv_f, ha⟩ hno
    · simp only [↓reduceIte] at he ⊢
      cases ha : D.isFrozen (D.src e)
      · rfl
      · exact absurd ⟨ha, he.symm ▸ hv_f⟩ hno
  have hteth : D.isTether e = true := by
    dsimp only [isTether]; cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] at he hv_other_act
    · rw [he, hv_f, hv_other_act]; rfl
    · rw [he, hv_f, hv_other_act]; rfl
  rcases (D.htethInc_iff vx.1.1 e isDst).mp ⟨hteth, he⟩ with ⟨tIdx, hopt⟩
  set g_f := D.gOf vx.1.2; set i_f := D.iOf vx.1.2; set sl_f := D.colSlotOf sub.1 vx.1.1 g_f i_f
  set v_a := if isDst then D.src e else D.dst e
  set x_a := xorVec vx.1.2 (D.shift e); set g_a := D.gOf x_a; set i_a := D.iOf x_a
  set sl_a := D.colSlotOf sub.1 v_a g_a i_a
  have hga : g_a = ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩ := D.gOf_xor_shift vx.1.2 e
  have hia : i_a = ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ := D.iOf_xor_shift vx.1.2 e
  have hdiff : D.colDepth sub.1 vx.1.1 g_f i_f ≤ D.colDepth sub.1 v_a g_a i_a + sTeth D_full ∧
      D.colDepth sub.1 v_a g_a i_a ≤ D.colDepth sub.1 vx.1.1 g_f i_f + sTeth D_full := by
    have ht' : (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) = true := hteth
    cases isDst
    · simp only [Bool.false_eq_true, ↓reduceIte] at he; dsimp only [v_a]
      have hst := D.hcolStep sub.1 e g_f i_f
      change D.colDepth sub.1 (D.src e) g_f i_f ≤
          D.colDepth sub.1 (D.dst e) ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩
            ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth sub.1 (D.dst e) ⟨g_f.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_f.2 (D.shiftHi e).2⟩
            ⟨i_f.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_f.2 (D.shiftLo e).2⟩ ≤
          D.colDepth sub.1 (D.src e) g_f i_f +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [← hga, ← hia, ht', he] at hst; exact hst
    · simp only [↓reduceIte] at he; dsimp only [v_a]
      have hst := D.hcolStep sub.1 e g_a i_a
      have hg2 : (⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩ : Fin (2 ^ (μ - ϱ))) = g_f := by
        ext; rw [hga]; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hi2 : (⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ : Fin (2 ^ ϱ)) = i_f := by
        ext; rw [hia]; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      change D.colDepth sub.1 (D.src e) g_a i_a ≤
          D.colDepth sub.1 (D.dst e) ⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩
            ⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) ∧
        D.colDepth sub.1 (D.dst e) ⟨g_a.1 ^^^ (D.shiftHi e).1, Nat.xor_lt_two_pow g_a.2 (D.shiftHi e).2⟩
            ⟨i_a.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i_a.2 (D.shiftLo e).2⟩ ≤
          D.colDepth sub.1 (D.src e) g_a i_a +
          edgeStep Δ D_full (D.isFrozen (D.src e) != D.isFrozen (D.dst e)) at hst
      rw [hg2, hi2, ht', he] at hst; exact ⟨hst.2, hst.1⟩
  set j₁ := D.colDepth sub.1 vx.1.1 g_f i_f
  set j₂ := D.colDepth sub.1 v_a g_a i_a
  set p₂ := (D.αPerm sub.1 i_a).1 >>> (ϱ - j₂)
  set rc_tVal := relCodeOf ϱ (sTeth D_full) j₁ j₂ p₂ (D.αPerm sub.1 (D.shiftLo e)).1
  have hst_teth : (if D.isFrozen vx.1.1 = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1) then none
      else Option.elim (D.tethInc vx.1.1 tIdx) none fun p =>
        let e0 := p.1; let isDst0 := p.2
        let v_a0 := if isDst0 then D.src e0 else D.dst e0
        let lo_e0 : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => D.shift e0 ⟨j.1, Nat.lt_of_lt_of_le j.2 D.hϱμ⟩), bitsToNat_lt _⟩
        Option.elim (applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f) (D.αPerm sub.1 lo_e0).1 rc_tVal)
          none fun jp =>
            if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
              some (v_a0, colSlot jp.1 jp.2, fun j : Fin (μ - ϱ) => D.shift e0 ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩)
            else none) = some (v_a, sl_a, D.highBits (D.shift e)) := by
    have hsl_f : sl_f < 2 * 2 ^ ϱ - 1 := D.colSlotOf_lt sub.1 vx.1.1 g_f i_f
    have hcond : ¬(D.isFrozen vx.1.1 = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1)) := by
      rintro (h1 | h2)
      · rw [hv_f] at h1; exact Bool.noConfusion h1
      · simp [hsl_f] at h2
    rw [if_neg hcond, hopt]; dsimp only [Option.elim]
    rw [D.depthOfSlot_colSlotOf, D.prefixOfSlot_colSlotOf]
    have hp2_eq : p₂ = ((D.αPerm sub.1 i_f).1 ^^^ (D.αPerm sub.1 (D.shiftLo e)).1) >>> (ϱ - j₂) := by
      dsimp only [p₂]; rw [hia, D.hα_lin]
    have happ : applyRelCode ϱ (sTeth D_full) j₁ ((D.αPerm sub.1 i_f).1 >>> (ϱ - j₁))
        (D.αPerm sub.1 (D.shiftLo e)).1 rc_tVal = some (j₂, p₂) := by
      dsimp only [rc_tVal]; rw [hp2_eq]
      exact applyRelCode_relCodeOf (D.hcolLoad sub.1 vx.1.1 g_f i_f).1 (D.hcolLoad sub.1 v_a g_a i_a).1 hdiff.1 hdiff.2
    change Option.elim (applyRelCode ϱ (sTeth D_full) j₁ ((D.αPerm sub.1 i_f).1 >>> (ϱ - j₁))
        (D.αPerm sub.1 (D.shiftLo e)).1 rc_tVal) none _ = _
    rw [happ]; dsimp only [Option.elim]
    have hj2 := (D.hcolLoad sub.1 v_a g_a i_a).1
    have hp2_lt : p₂ < 2 ^ j₂ := by
      dsimp only [p₂]; rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ (ϱ - j₂) * 2 ^ j₂ = 2 ^ ϱ := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact (D.αPerm sub.1 i_a).2
    rw [if_pos ⟨hj2, hp2_lt⟩]; rfl
  have hst_a := D.stepAct1_idle sub.1 v_a sl_a (D.highBits (D.shift e)) hv_other_act (D.colSlotOf_lt sub.1 v_a g_a i_a)
  rcases D.hex_teth sub.1 vx.1.1 sl_f _ _ tIdx ⟨rc_tVal, relCodeOf_lt_K_rc hdiff.1 hdiff.2⟩ none ⟨0, K_rc_pos _⟩
    hst_teth hst_a with ⟨e', _⟩
  exact ⟨e'⟩

private noncomputable def activePortPostEdge (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v₀ : Fin H) (x₀ : Fin μ → Bool) (hv₀ : D.isFrozen v₀ = false)
    (e : Fin E) (isDst : Bool)
    (he : if isDst then D.dst e = v₀ else D.src e = v₀)
    (bit : Fin (D.width e (if isDst then xorVec x₀ (D.shift e) else x₀))) :
    Σ' (pe : D.PostEdge G sub b) (isV : Bool)
      (_ : D.postEnd G sub b pe isV = Sum.inl (v₀, x₀)), Fin (D.postW G sub b pe) :=
  let xE := if isDst then xorVec x₀ (D.shift e) else x₀
  if ht : D.isTether e = true then
    let hw_pos : 0 < D.width e xE := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
    let tk : D.TethKey := ⟨(e, xE), ht, hw_pos⟩
    have hact : D.tethActive tk = (v₀, x₀) := by
      dsimp only [tethActive, tk, xE]
      cases isDst
      · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
        rw [he, hv₀]; rfl
      · simp only [↓reduceIte] at he ⊢
        have hsf : D.isFrozen (D.src e) = true := by
          dsimp only [isTether] at ht; rw [he, hv₀] at ht
          cases hs : D.isFrozen (D.src e) <;> simp [hs] at ht ⊢
        rw [hsf, if_pos rfl, he, xorVec_self_right]
    ⟨Sum.inl tk, true, by dsimp only [postEnd, postV]; rw [if_pos rfl, hact], bit⟩
  else
    have hact : D.isActEdge e = true := by
      have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
      cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
    let bz := b_gad * D.zUnit
    have hbz_pos : 0 < bz := D.bgad_zUnit_pos
    let kCnt := D.width e xE / u
    have hw_eq : D.width e xE = 2 * kCnt * bz := by
      have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact)
      have h2 := D.two_mul_bgad_zUnit
      calc D.width e xE = kCnt * u := h1.symm
        _ = kCnt * (2 * bz) := by rw [← h2]
        _ = 2 * kCnt * bz := by ring
    let qBit := bit.1 / bz
    let rBit := bit.1 % bz
    have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
    have hr_lt : rBit < bz := Nat.mod_lt _ hbz_pos
    let side : Bool := decide (kCnt ≤ qBit)
    let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
    have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
    let hk : D.HalfKey := ⟨(e, xE, side, idx), hact, hidx_lt⟩
    let isV : Bool := xor isDst (xor (D.hkOwnerThick sub hk) side)
    have hside_eq : D.hkEndSide sub hk isV = isDst := by
      dsimp only [hkEndSide, isV, hk]
      generalize D.hkOwnerThick sub ⟨(e, xE, side, idx), hact, hidx_lt⟩ = th
      cases isDst <;> cases th <;> cases side <;> rfl
    have hend_eq : D.hkEnd sub hk isV = (v₀, x₀) := by
      rw [D.hkEnd_spec, hside_eq]; dsimp only [hk, xE]
      cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
      · exact Prod.ext he rfl
      · rw [xorVec_self_right]; exact Prod.ext he rfl
    if hp : D.isPaired G sub hk then
      let t := hp.choose
      have ht_eq := hp.choose_spec
      let s4 : Fin 4 :=
        if hk = D.pairE₁ G sub t then
          if isV then 1 else 0
        else
          if isV then 3 else 2
      have hp_eq : D.pairExtHK G sub t s4 = (hk, isV) := by
        dsimp only [s4]
        by_cases h1 : hk = D.pairE₁ G sub t
        · rw [if_pos h1]; cases isV <;> dsimp only [pairExtHK] <;> exact Prod.ext h1.symm rfl
        · rw [if_neg h1]
          have h2 : hk = D.pairE₂ sub t := ht_eq.resolve_left h1
          cases isV <;> dsimp only [pairExtHK] <;> exact Prod.ext h2.symm rfl
      ⟨Sum.inr (Sum.inr (Sum.inl (t, s4))), false,
        by dsimp only [postEnd, postU]; rw [if_neg Bool.false_ne_true, hp_eq, hend_eq], ⟨rBit, hr_lt⟩⟩
    else
      ⟨Sum.inr (Sum.inl ⟨hk, hp⟩), isV,
        by dsimp only [postEnd, postU, postV]; cases his : isV <;>
            simp only [his, Bool.false_eq_true, ↓reduceIte, hkEnd] at hend_eq ⊢ <;>
            exact congrArg Sum.inl hend_eq,
        ⟨rBit, hr_lt⟩⟩

private noncomputable def inPortWireOut (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (q : Fin (D.cellNumIn sub b v' x')) (e : Fin E)
    (he : D.src e = (D.cellInList sub b v' x' q).1)
    (bit : Fin (D.width e (D.cellInList sub b v' x' q).2)) :
    (Σ ib : Fin (D.cellNumIntBundles G sub b v' x'), Fin (D.cellIntBundleWidth G sub b v' x' ib)) ⊕
    D.OutPort G sub b v' x' :=
  let vx := D.cellInList sub b v' x' q
  have hvx_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
  have hvx_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
  let res := D.activePortPostEdge G sub b vx.1 vx.2 hvx_act e false he bit
  have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
    rw [res.2.2.1]; dsimp only [postDest]; rw [dif_neg (by rw [hvx_act]; exact Bool.false_ne_true)]; exact hvx_cell
  D.wireOfPostEdge G sub b v' x' res.1 res.2.1 hdest res.2.2.2

private noncomputable def inPortWireIn (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (q : Fin (D.cellNumIn sub b v' x')) (e : Fin E)
    (he : D.dst e = (D.cellInList sub b v' x' q).1)
    (bit : Fin (D.width e (xorVec (D.cellInList sub b v' x' q).2 (D.shift e)))) :
    (Σ ib : Fin (D.cellNumIntBundles G sub b v' x'), Fin (D.cellIntBundleWidth G sub b v' x' ib)) ⊕
    D.OutPort G sub b v' x' :=
  let vx := D.cellInList sub b v' x' q
  have hvx_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
  have hvx_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
  let res := D.activePortPostEdge G sub b vx.1 vx.2 hvx_act e true he bit
  have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
    rw [res.2.2.1]; dsimp only [postDest]; rw [dif_neg (by rw [hvx_act]; exact Bool.false_ne_true)]; exact hvx_cell
  D.wireOfPostEdge G sub b v' x' res.1 res.2.1 hdest res.2.2.2

private noncomputable def auxPortWire (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (a : Fin (D.cellNumAux G sub b v' x'))
    (p : Fin (siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2)) :
    (Σ ib : Fin (D.cellNumIntBundles G sub b v' x'), Fin (D.cellIntBundleWidth G sub b v' x' ib)) ⊕
    D.OutPort G sub b v' x' :=
  let ts := (D.cellAuxEquiv G sub b v' x' a).1
  have hts : D.siteDest G sub b ts.1 ts.2 = (v', x') := (D.cellAuxEquiv G sub b v' x' a).2
  match D.sitePortDecode (D.branchEquiv sub b ts.1) ts.2 p with
  | Sum.inl ⟨hs4, off⟩ =>
      let pe : D.PostEdge G sub b := Sum.inr (Sum.inr (Sum.inl (ts.1, ⟨ts.2.1, hs4⟩)))
      have hdest : D.postDest G sub b (D.postEnd G sub b pe true) = (v', x') := by
        dsimp only [postEnd, postV, postDest, pe]; simpa [Fin.eta] using hts
      D.wireOfPostEdge G sub b v' x' pe true hdest off
  | Sum.inr ⟨e8, hinc, hpos, off⟩ =>
      let pe : D.PostEdge G sub b := Sum.inr (Sum.inr (Sum.inr ⟨(ts.1, e8), hpos⟩))
      let isV : Bool := decide ((E_perm e8).2 = ts.2)
      have hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x') := by
        dsimp only [postEnd, postU, postV, postDest, pe, isV]
        by_cases h2 : (E_perm e8).2 = ts.2
        · rw [decide_eq_true h2, if_pos rfl, h2]; exact hts
        · rw [decide_eq_false h2, if_neg Bool.false_ne_true, hinc.resolve_right h2]; exact hts
      D.wireOfPostEdge G sub b v' x' pe isV hdest off

private noncomputable def tetherOut (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (hvx : D.frozenPos_out sub vx = (v', x'))
    (e : Fin E) (he : D.src e = vx.1.1) (bit : Fin (D.width e vx.1.2)) :
    D.OutPort G sub b v' x' :=
  have hw_pos : 0 < D.width e vx.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  have hteth : D.isTether e = true := by
    have hno := D.hnoFF e; have hf := vx.2; rw [← he] at hf
    dsimp only [isTether]; cases hd : D.isFrozen (D.dst e)
    · rw [hf]; rfl
    · exact absurd ⟨hf, hd⟩ hno
  let tk : D.TethKey := ⟨(e, vx.1.2), hteth, hw_pos⟩
  have htf : D.tethFrozen tk = vx.1 := by
    dsimp only [tethFrozen, tk]; rw [he, vx.2, if_pos rfl]
  let ao : Fin (D.numAtomOuter G sub b) := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
  have hao_eq : (D.outerEquiv G sub b ao).1 = Sum.inl tk := by simp [ao]
  have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
    dsimp only [atomSrc]; rw [hao_eq]; dsimp only [postU, postDest]
    rw [dif_pos (D.tethFrozen_isFrozen tk)]
    exact (congrArg (D.frozenPos_out sub) (Subtype.ext htf)).trans hvx
  let e' := D.atomHostEdge G sub b ao
  have hsp := D.atomHostEdge_spec G sub b ao
  have hsrc1 : D.src_out sub.1 e' = v' := hsp.1.symm.trans (congrArg Prod.fst hsrc_eq)
  have hx_eq : x' = (D.atomSrc G sub b ao).2 := (congrArg Prod.snd hsrc_eq).symm
  have hoff_lt : D.atomEdgeOff G sub b ao + bit.1 < D.width_out G sub b e' x' := by
    rw [hx_eq]
    have hw_eq : D.atomWidth G sub b ao = D.width e vx.1.2 := by dsimp only [atomWidth]; rw [hao_eq]; rfl
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq bit.2 hw_eq.symm) _) (D.atomEdgeOff_add_le G sub b ao)
  Sum.inl ⟨e', hsrc1, ⟨D.atomEdgeOff G sub b ao + bit.1, hoff_lt⟩⟩

private noncomputable def tetherIn (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (hvx : D.frozenPos_out sub vx = (v', x'))
    (e : Fin E) (he : D.dst e = vx.1.1) (bit : Fin (D.width e (xorVec vx.1.2 (D.shift e)))) :
    D.OutPort G sub b v' x' :=
  have hw_pos : 0 < D.width e (xorVec vx.1.2 (D.shift e)) := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  have hsf : D.isFrozen (D.src e) = false := by
    have hno := D.hnoFF e; have hf := vx.2; rw [← he] at hf
    cases hs : D.isFrozen (D.src e)
    · rfl
    · exact absurd ⟨hs, hf⟩ hno
  have hteth : D.isTether e = true := by
    dsimp only [isTether]; rw [hsf, he, vx.2]; rfl
  let tk : D.TethKey := ⟨(e, xorVec vx.1.2 (D.shift e)), hteth, hw_pos⟩
  have htf : D.tethFrozen tk = vx.1 := by
    dsimp only [tethFrozen, tk]; rw [hsf, if_neg Bool.false_ne_true, he, xorVec_self_right]
  let ao : Fin (D.numAtomOuter G sub b) := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
  have hao_eq : (D.outerEquiv G sub b ao).1 = Sum.inl tk := by simp [ao]
  have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
    dsimp only [atomSrc]; rw [hao_eq]; dsimp only [postU, postDest]
    rw [dif_pos (D.tethFrozen_isFrozen tk)]
    exact (congrArg (D.frozenPos_out sub) (Subtype.ext htf)).trans hvx
  let e' := D.atomHostEdge G sub b ao
  have hsp := D.atomHostEdge_spec G sub b ao
  have hsrc1 : D.src_out sub.1 e' = v' := hsp.1.symm.trans (congrArg Prod.fst hsrc_eq)
  have hx_eq : x' = (D.atomSrc G sub b ao).2 := (congrArg Prod.snd hsrc_eq).symm
  have hoff_lt : D.atomEdgeOff G sub b ao + bit.1 < D.width_out G sub b e' x' := by
    rw [hx_eq]
    have hw_eq : D.atomWidth G sub b ao = D.width e (xorVec vx.1.2 (D.shift e)) := by
      dsimp only [atomWidth]; rw [hao_eq]; rfl
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq bit.2 hw_eq.symm) _) (D.atomEdgeOff_add_le G sub b ao)
  Sum.inl ⟨e', hsrc1, ⟨D.atomEdgeOff G sub b ao + bit.1, hoff_lt⟩⟩

private noncomputable def tetherOutSlice (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (e : Fin E) (he : D.src e = vx.1.1) : Fin (D.E_out sub.1) × ℕ :=
  if hw : 0 < D.width e vx.1.2 then
    have hteth : D.isTether e = true := by
      have hno := D.hnoFF e; have hf := vx.2; rw [← he] at hf
      dsimp only [isTether]; cases hd : D.isFrozen (D.dst e)
      · rw [hf]; rfl
      · exact absurd ⟨hf, hd⟩ hno
    let tk : D.TethKey := ⟨(e, vx.1.2), hteth, hw⟩
    let ao := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
    (D.atomHostEdge G sub b ao, D.atomEdgeOff G sub b ao)
  else
    ((D.exists_tethDefaultEdge sub vx e false he).some, 0)

private noncomputable def tetherInSlice (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (e : Fin E) (he : D.dst e = vx.1.1) : Fin (D.E_out sub.1) × ℕ :=
  if hw : 0 < D.width e (xorVec vx.1.2 (D.shift e)) then
    have hsf : D.isFrozen (D.src e) = false := by
      have hno := D.hnoFF e; have hf := vx.2; rw [← he] at hf
      cases hs : D.isFrozen (D.src e)
      · rfl
      · exact absurd ⟨hs, hf⟩ hno
    have hteth : D.isTether e = true := by dsimp only [isTether]; rw [hsf, he, vx.2]; rfl
    let tk : D.TethKey := ⟨(e, xorVec vx.1.2 (D.shift e)), hteth, hw⟩
    let ao := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
    (D.atomHostEdge G sub b ao, D.atomEdgeOff G sub b ao)
  else
    ((D.exists_tethDefaultEdge sub vx e true he).some, 0)

/-! ### Section 4C: Clause (2) Uniform Bounds & Clause (4) Worst-Branch Contraction -/

private noncomputable def outWidth_out (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' => D.src_out sub.1 e' = v'), D.width_out G sub b e' x'

private noncomputable def inWidth_out (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' => D.dst_out sub.1 e' = v'),
    D.width_out G sub b e' (xorVec x' (D.shift_out sub.1 e'))

private noncomputable def X_out (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' =>
      (!D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.src_out sub.1 e')) &&
       !D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.dst_out sub.1 e'))) = true),
    ∑ x' : Fin (μ - ϱ) → Bool, D.width_out G sub b e' x'

private def X_in : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => D.isActEdge e = true), ∑ x : Fin μ → Bool, D.width e x

private def ttIntHalf (sub : SubParam ϱ) : ℕ :=
  let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
  ∑ e ∈ Finset.univ.filter (fun e => D.isActEdge e = true ∧ D.src e = D.dst e ∧
      (D.shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (D.shiftLo e).1) = false),
    ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
      if affineColor ϱ φ b₀ i.1 = true ∧
         D.colSlotOf α (D.src e) g i = D.colSlotOf α (D.src e) g i' then
        D.width e (D.xOf g i)
      else 0

private lemma cellAtt_eq_of_equiv (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (j : Fin (D.cellNumAtt G sub b v' x'))
    (pe : D.PostEdge G sub b) (isV : Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false)
    (hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x'))
    (hj : D.cellAttEquiv G sub b v' x' j = ⟨(pe, isV), hact, hdest⟩) :
    let L := D.cellAttLeft G sub b v' x' pe isV hdest
    D.cellAtt G sub b v' x' j 0 = L.1 ∧
    D.cellAtt G sub b v' x' j 1 = L.2.1 ∧
    D.cellAtt G sub b v' x' j 2 = L.2.2.1 ∧
    D.cellAtt G sub b v' x' j 3 = L.2.2.2.1 ∧
    D.cellAtt G sub b v' x' j 4 = L.2.2.2.2 ∧
    D.cellAtt G sub b v' x' j 5 =
      (if decide (D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) then 1 else 0) ∧
    D.cellAtt G sub b v' x' j 6 =
      (if hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) then
         ((D.outerEquiv G sub b).symm ⟨pe, hne⟩).1
       else
         have heq := Classical.not_not.mp hne
         have hu : D.postDest G sub b (D.postU G sub b pe) = (v', x') := by
           have hdest' : D.postDest G sub b (if isV then D.postV G sub b pe else D.postU G sub b pe) = (v', x') := hdest
           by_cases his : isV = true
           · rw [if_pos his] at hdest'; exact heq.trans hdest'
           · rw [if_neg his] at hdest'; exact hdest'
         ((D.cellIntEquiv G sub b v' x').symm ⟨pe, hu, heq.symm.trans hu⟩).1) := by
  rw [cellAtt, hj]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma outer_fanout_le_two (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (a : Fin (D.numAtomOuter G sub b)) :
    (Finset.univ.filter fun c : Σ (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool),
        Fin (D.cellNumAtt G sub b v' x') =>
      D.cellAtt G sub b c.1 c.2.1 c.2.2 5 = 1 ∧
      D.cellAtt G sub b c.1 c.2.1 c.2.2 6 = a.1).card ≤ 2 := by
  set S := Finset.univ.filter fun c : Σ (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool),
      Fin (D.cellNumAtt G sub b v' x') =>
    D.cellAtt G sub b c.1 c.2.1 c.2.2 5 = 1 ∧ D.cellAtt G sub b c.1 c.2.1 c.2.2 6 = a.1
  have hinj : ∀ c₁ ∈ S, ∀ c₂ ∈ S,
      (D.cellAttEquiv G sub b c₁.1 c₁.2.1 c₁.2.2).1.2 =
      (D.cellAttEquiv G sub b c₂.1 c₂.2.1 c₂.2.2).1.2 → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ his
    have hmem1 := (Finset.mem_filter.mp hc₁).2
    have hmem2 := (Finset.mem_filter.mp hc₂).2
    have extract : ∀ c : Σ (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool),
        Fin (D.cellNumAtt G sub b v' x'),
        D.cellAtt G sub b c.1 c.2.1 c.2.2 5 = 1 →
        D.cellAtt G sub b c.1 c.2.1 c.2.2 6 = a.1 →
        (D.cellAttEquiv G sub b c.1 c.2.1 c.2.2).1.1 = (D.outerEquiv G sub b a).1 := by
      intro c h5 h6
      rcases hze : D.cellAttEquiv G sub b c.1 c.2.1 c.2.2 with ⟨⟨pe, isV⟩, hact, hdest⟩
      have hspec := D.cellAtt_eq_of_equiv G sub b c.1 c.2.1 c.2.2 pe isV hact hdest hze
      rw [hspec.2.2.2.2.2.1] at h5; rw [hspec.2.2.2.2.2.2] at h6
      have hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) := by
        intro h; have h' : ¬(D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) := not_not.mpr h
        rw [decide_eq_false h', if_neg Bool.false_ne_true] at h5; omega
      rw [dif_pos hne] at h6
      have ha_eq : (D.outerEquiv G sub b).symm ⟨pe, hne⟩ = a := Fin.ext h6
      have := congrArg (fun x => (D.outerEquiv G sub b x).1) ha_eq
      simpa using this
    have hpe1 := extract c₁ hmem1.1 hmem1.2
    have hpe2 := extract c₂ hmem2.1 hmem2.2
    have hpe : (D.cellAttEquiv G sub b c₁.1 c₁.2.1 c₁.2.2).1.1 =
        (D.cellAttEquiv G sub b c₂.1 c₂.2.1 c₂.2.2).1.1 := hpe1.trans hpe2.symm
    have hdest1 := (D.cellAttEquiv G sub b c₁.1 c₁.2.1 c₁.2.2).2.2
    have hdest2 := (D.cellAttEquiv G sub b c₂.1 c₂.2.1 c₂.2.2).2.2
    have hvx : (c₁.1, c₁.2.1) = (c₂.1, c₂.2.1) := by
      rw [← hdest1, ← hdest2, hpe, his]
    rcases c₁ with ⟨v₁, x₁, j₁⟩; rcases c₂ with ⟨v₂, x₂, j₂⟩
    cases (congrArg Prod.fst hvx); cases (congrArg Prod.snd hvx)
    congr 1; congr 1
    apply (D.cellAttEquiv G sub b v₁ x₁).injective
    exact Subtype.ext (Prod.ext hpe his)
  calc S.card ≤ (Finset.univ : Finset Bool).card :=
        Finset.card_le_card_of_injOn
          (fun c => (D.cellAttEquiv G sub b c.1 c.2.1 c.2.2).1.2)
          (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 := by decide

private lemma int_fanout_le_two (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (ib : Fin (D.cellNumIntBundles G sub b v' x')) :
    (Finset.univ.filter fun j : Fin (D.cellNumAtt G sub b v' x') =>
      D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1).card ≤ 2 := by
  set S := Finset.univ.filter fun j : Fin (D.cellNumAtt G sub b v' x') =>
    D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1
  have extract : ∀ j ∈ S, (D.cellAttEquiv G sub b v' x' j).1.1 = (D.cellIntEquiv G sub b v' x' ib).1 := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨h5, h6⟩
    rcases hze : D.cellAttEquiv G sub b v' x' j with ⟨⟨pe, isV⟩, hact, hdest⟩
    have hspec := D.cellAtt_eq_of_equiv G sub b v' x' j pe isV hact hdest hze
    rw [hspec.2.2.2.2.2.1] at h5; rw [hspec.2.2.2.2.2.2] at h6
    have hne : ¬(D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) := by
      intro h; rw [decide_eq_true h, if_pos rfl] at h5; omega
    rw [dif_neg hne] at h6
    have hib_eq := Fin.ext h6
    have := congrArg (fun x => (D.cellIntEquiv G sub b v' x' x).1) hib_eq
    simpa using this
  calc S.card ≤ (Finset.univ : Finset Bool).card :=
        Finset.card_le_card_of_injOn
          (fun j => (D.cellAttEquiv G sub b v' x' j).1.2)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ his => (D.cellAttEquiv G sub b v' x').injective
            (Subtype.ext (Prod.ext ((extract j₁ hj₁).trans (extract j₂ hj₂).symm) his)))
    _ = 2 := by decide

private lemma outWidth_out_eq_sum_atom (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    D.outWidth_out G sub b v' x' =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) => D.atomSrc G sub b a = (v', x')),
        D.atomWidth G sub b a := by
  dsimp only [outWidth_out, width_out]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => D.atomHostEdge G sub b a)
    (t := Finset.univ.filter (fun e' => D.src_out sub.1 e' = v'))]
  · apply Finset.sum_congr rfl; intro e' he'
    have hse' : D.src_out sub.1 e' = v' := (Finset.mem_filter.mp he').2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha1, ha2⟩
      refine ⟨Prod.ext ?_ ha2, ha1⟩
      rw [(D.atomHostEdge_spec G sub b a).1, ha1, hse']
    · rintro ⟨hsrc, heq⟩
      exact ⟨heq, congrArg Prod.snd hsrc⟩
  · intro a ha
    have hsrc : D.atomSrc G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.atomHostEdge_spec G sub b a).1.symm.trans (congrArg Prod.fst hsrc)⟩

private lemma inWidth_out_eq_sum_atom (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    D.inWidth_out G sub b v' x' =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) => D.atomDst G sub b a = (v', x')),
        D.atomWidth G sub b a := by
  dsimp only [inWidth_out, width_out]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => D.atomHostEdge G sub b a)
    (t := Finset.univ.filter (fun e' => D.dst_out sub.1 e' = v'))]
  · apply Finset.sum_congr rfl; intro e' he'
    have hde' : D.dst_out sub.1 e' = v' := (Finset.mem_filter.mp he').2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsp := D.atomHostEdge_spec G sub b a
    constructor
    · rintro ⟨ha1, ha2⟩
      refine ⟨Prod.ext ?_ ?_, ha1⟩
      · rw [hsp.2.1, ha1, hde']
      · rw [hsp.2.2, ha1, ha2, xorVec_self_right]
    · rintro ⟨hdst, heq⟩
      refine ⟨heq, ?_⟩
      have hx2 : (D.atomDst G sub b a).2 = x' := congrArg Prod.snd hdst
      rw [← hx2, hsp.2.2, heq, xorVec_self_right]
  · intro a ha
    have hdst : D.atomDst G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.atomHostEdge_spec G sub b a).2.1.symm.trans (congrArg Prod.fst hdst)⟩

private lemma frozen_pos_props (sub : SubParam ϱ)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true }) :
    originPos (H := H) (ϱ := ϱ) (D.frozenPos_out sub vx).1 = vx.1.1 ∧
    (D.frozenPos_out sub vx).2 = D.highBits vx.1.2 :=
  ⟨originPos_mkHostPos vx.1.1 _, rfl⟩

private lemma finset_sum_le_of_injOn {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → ℕ) (g : β → ℕ) (φ : α → β)
    (hmap : ∀ a ∈ s, φ a ∈ t)
    (hinj : Set.InjOn φ s)
    (hle : ∀ a ∈ s, f a ≤ g (φ a)) :
    (∑ a ∈ s, f a) ≤ ∑ b ∈ t, g b := by
  calc (∑ a ∈ s, f a) ≤ ∑ a ∈ s, g (φ a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image φ, g b := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmap) (fun _ _ _ => Nat.zero_le _)

private lemma fin_foldl_inv {n : ℕ} {α : Type*} (P : α → Prop)
    (f : α → Fin n → α) (init : α) (h0 : P init)
    (hstep : ∀ (st : α) (i : Fin n), P st → P (f st i)) :
    P (Fin.foldl n f init) := by
  induction n generalizing init with
  | zero => simpa using h0
  | succ k ih =>
      rw [Fin.foldl_succ]
      exact ih (fun st i => f st i.succ) (f init 0) (hstep init 0 h0) (fun st i h => hstep st i.succ h)

private lemma greedyAssign_some_packHalfCount_pos (sub : SubParam ϱ)
    (v : Fin H) (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) (m : Fin A_param)
    (h : (D.greedyAssign sub v g sl m).isSome = true) :
    0 < D.packHalfCount sub v g sl m.1 := by
  let P : ((Fin (K1Of Δ) → ℕ) × (Fin (K1Of Δ) → ℕ) × (Fin A_param → Option (Fin (K1Of Δ) × ℕ)) × Bool) → Prop :=
    fun st => ∀ m' : Fin A_param, (st.2.2.1 m').isSome = true → 0 < D.packHalfCount sub v g sl m'.1
  have hind : P
      (Fin.foldl A_param
        (fun (st : (Fin (K1Of Δ) → ℕ) × (Fin (K1Of Δ) → ℕ) × (Fin A_param → Option (Fin (K1Of Δ) × ℕ)) × Bool)
            (m : Fin A_param) =>
          let remCap := st.1; let usedH := st.2.1; let asgn := st.2.2.1; let stopped := st.2.2.2
          let km := D.packHalfCount sub v g sl m.1
          let dm := D.packDem sub v g sl m.1
          if stopped || decide (km = 0) then st
          else Option.elim ((List.finRange (K1Of Δ)).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
            (remCap, usedH, asgn, true)
            fun rIdx =>
              (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
               fun r' => if r' = rIdx then usedH r' + km else usedH r',
               fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
               false))
        (fun rIdx => S_scale * u * D.ttHalfCount sub v g sl rIdx,
         fun _ => 0, fun _ => none, false)) := by
    apply fin_foldl_inv P
    · intro m' hm'; simp at hm'
    · intro st i hst m' hm'
      dsimp only at hm' ⊢
      by_cases hstop : (st.2.2.2 || decide (D.packHalfCount sub v g sl i.1 = 0)) = true
      · rw [if_pos hstop] at hm'; exact hst m' hm'
      · rw [if_neg hstop] at hm'
        have hkm : 0 < D.packHalfCount sub v g sl i.1 := by
          have h2 : decide (D.packHalfCount sub v g sl i.1 = 0) = false := by
            cases hst2 : st.2.2.2 <;> cases hd : decide (D.packHalfCount sub v g sl i.1 = 0) <;>
              simp [hst2, hd] at hstop ⊢
          have hne : D.packHalfCount sub v g sl i.1 ≠ 0 := by simpa using h2
          omega
        cases hf : (List.finRange (K1Of Δ)).find? (fun rIdx => decide (D.packDem sub v g sl i.1 ≤ st.1 rIdx)) with
        | none => rw [hf] at hm'; dsimp only [Option.elim] at hm'; exact hst m' hm'
        | some rIdx =>
            rw [hf] at hm'; dsimp only [Option.elim] at hm'
            by_cases hmi : m' = i
            · rwa [hmi]
            · rw [if_neg hmi] at hm'; exact hst m' hm'
  exact hind m h

private lemma slotTarget_sl_lt_of_greedyAssign (G : SRGreedy D) (sub : SubParam ϱ)
    (v₀ : Fin H) (hv₀ : D.isFrozen v₀ = false) (g₀ : Fin (2 ^ (μ - ϱ))) (sl₀ : ℕ)
    (m : Fin A_param) (rIdx : Fin (K1Of Δ)) (off : ℕ)
    (hga : D.greedyAssign sub v₀ g₀ sl₀ m = some (rIdx, off))
    (v₁ : Fin H) (g₁ : Fin (2 ^ (μ - ϱ))) (sl₁ : ℕ)
    (hst : D.slotTarget sub.1 v₀ g₀ sl₀ rIdx = some (v₁, g₁, sl₁)) :
    sl₁ < 2 * 2 ^ ϱ - 1 := by
  have hkm : 0 < D.packHalfCount sub v₀ g₀ sl₀ m.1 :=
    D.greedyAssign_some_packHalfCount_pos sub v₀ g₀ sl₀ m (by rw [hga]; rfl)
  have hoff := (G.hgreedy_off sub v₀ g₀ sl₀ hv₀ m rIdx off hga).1
  have htt_pos : 0 < D.ttHalfCount sub v₀ g₀ sl₀ rIdx := by omega
  have hcard : 0 < Fintype.card (D.TTHalfs sub v₀ g₀ sl₀ rIdx) := by
    rw [D.card_ttHalfs sub v₀ hv₀ g₀ sl₀ rIdx]; exact htt_pos
  rcases Fintype.card_pos_iff.mp hcard with ⟨hk, hhk⟩
  dsimp only [slotTarget] at hst
  set aIdx : Fin Δ := ⟨rIdx.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
    have h := rIdx.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩
  set rc : ℕ := rIdx.1 % K_rc (sAct Δ)
  rw [hhk.2.2.2.2.1] at hst; dsimp only [Option.elim] at hst
  rcases hhk.2.2.2.2.2.2 with ⟨j', p', happ, _, hcol_other, _⟩
  rw [happ] at hst; dsimp only [Option.elim] at hst
  have hsl_eq : colSlot j' p' = sl₁ := by
    have := Option.some.inj hst
    exact (congrArg (fun x => x.2.2) this)
  rw [← hsl_eq, ← hcol_other]
  exact D.colSlotOf_lt sub.1 _ _ _

private lemma frozen_load_and_width_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hfv' : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = true) :
    let grp := Finset.univ.filter (fun vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } =>
      D.frozenPos_out sub vx = (v', x'))
    (∑ vx ∈ grp, D.loadNat vx.1.1 vx.1.2) ≤ A_param * S_scale * B ∧
    D.outWidth_out G sub b v' x' + D.inWidth_out G sub b v' x' ≤
      ∑ vx ∈ grp,
        ((∑ e ∈ Finset.univ.filter (fun e => D.isTether e = true ∧ D.src e = vx.1.1),
          D.width e vx.1.2) +
        (∑ e ∈ Finset.univ.filter (fun e => D.isTether e = true ∧ D.dst e = vx.1.1),
          D.width e (xorVec vx.1.2 (D.shift e)))) := by
  intro grp
  set v := originPos (H := H) (ϱ := ϱ) v'
  set g : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat x', bitsToNat_lt x'⟩
  set sl := v'.1 % (3 * 2 ^ ϱ)
  have hhr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
  have hsl_lt : sl < 3 * 2 ^ ϱ := Nat.mod_lt _ hhr
  have hmk_v' : mkHostPos (H := H) (ϱ := ϱ) v sl = v' := by
    ext; dsimp only [mkHostPos, v, originPos, sl]
    rw [min_eq_left (by omega), Nat.mul_comm, Nat.div_add_mod]
  constructor
  · have hsum_le : (∑ vx ∈ grp, D.loadNat vx.1.1 vx.1.2) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
          D.loadNat v (D.xOf g i) := by
      refine finset_sum_le_of_injOn grp _ _ _ (fun vx => D.iOf vx.1.2) ?_ ?_ ?_
      · intro vx hvx
        have heq : D.frozenPos_out sub vx = (v', x') := (Finset.mem_filter.mp hvx).2
        have hv_eq : vx.1.1 = v := (originPos_mkHostPos vx.1.1 _).symm.trans (congrArg (fun p => originPos p.1) heq)
        have hx_eq : D.highBits vx.1.2 = x' := congrArg Prod.snd heq
        have hg_eq : D.gOf vx.1.2 = g := Fin.ext (by dsimp only [gOf, g]; rw [hx_eq])
        have hmk : mkHostPos (H := H) (ϱ := ϱ) vx.1.1 (D.colSlotOf sub.1 vx.1.1 (D.gOf vx.1.2) (D.iOf vx.1.2)) =
            mkHostPos (H := H) (ϱ := ϱ) v sl := (congrArg Prod.fst heq).trans hmk_v'.symm
        have hcol_lt : D.colSlotOf sub.1 vx.1.1 (D.gOf vx.1.2) (D.iOf vx.1.2) < 3 * 2 ^ ϱ :=
          Nat.lt_of_lt_of_le (D.colSlotOf_lt sub.1 _ _ _) (by omega)
        have hsl_eq := (mkHostPos_inj hcol_lt hsl_lt hmk).2
        rw [hv_eq, hg_eq] at hsl_eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl_eq⟩
      · intro vx₁ hvx₁ vx₂ hvx₂ hi
        have heq1 : D.frozenPos_out sub vx₁ = (v', x') := (Finset.mem_filter.mp hvx₁).2
        have heq2 : D.frozenPos_out sub vx₂ = (v', x') := (Finset.mem_filter.mp hvx₂).2
        have hv1 : vx₁.1.1 = v := (originPos_mkHostPos vx₁.1.1 _).symm.trans (congrArg (fun p => originPos p.1) heq1)
        have hv2 : vx₂.1.1 = v := (originPos_mkHostPos vx₂.1.1 _).symm.trans (congrArg (fun p => originPos p.1) heq2)
        have hx1 : D.highBits vx₁.1.2 = x' := congrArg Prod.snd heq1
        have hx2 : D.highBits vx₂.1.2 = x' := congrArg Prod.snd heq2
        have hg1 : D.gOf vx₁.1.2 = g := Fin.ext (by dsimp only [gOf, g]; rw [hx1])
        have hg2 : D.gOf vx₂.1.2 = g := Fin.ext (by dsimp only [gOf, g]; rw [hx2])
        have hi' : D.iOf vx₁.1.2 = D.iOf vx₂.1.2 := hi
        apply Subtype.ext; apply Prod.ext (hv1.trans hv2.symm)
        rw [← D.xOf_gOf_iOf vx₁.1.2, ← D.xOf_gOf_iOf vx₂.1.2, hg1, hg2, hi']
      · intro vx hvx
        have heq : D.frozenPos_out sub vx = (v', x') := (Finset.mem_filter.mp hvx).2
        have hv_eq : vx.1.1 = v := (originPos_mkHostPos vx.1.1 _).symm.trans (congrArg (fun p => originPos p.1) heq)
        have hx_eq : D.highBits vx.1.2 = x' := congrArg Prod.snd heq
        have hg_eq : D.gOf vx.1.2 = g := Fin.ext (by dsimp only [gOf, g]; rw [hx_eq])
        rw [hv_eq, ← hg_eq, D.xOf_gOf_iOf]
    exact le_trans hsum_le (D.colSlot_sum_loadNat_le sub.1 v g sl)
  · rw [D.outWidth_out_eq_sum_atom, D.inWidth_out_eq_sum_atom]
    have hin0 : (∑ a ∈ Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) => D.atomDst G sub b a = (v', x')),
        D.atomWidth G sub b a) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hdst : D.atomDst G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
      have hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.atomDst G sub b a).1) = false :=
        (D.atom_not_frozen_of_nonTeth G sub b a).1
      rw [hdst, hfv'] at hact; exact Bool.noConfusion hact
    rw [hin0, add_zero]
    set S_out := Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) => D.atomSrc G sub b a = (v', x'))
    have hsplit : ∀ a ∈ S_out, ∃ tk : D.TethKey, (D.outerEquiv G sub b a).1 = Sum.inl tk ∧
        D.frozenPos_out sub ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩ = (v', x') := by
      intro a ha
      have hsrc : D.atomSrc G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
      have hsf_src : D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.atomSrc G sub b a).1) = true := by
        rw [hsrc]; exact hfv'
      rcases (D.atom_not_frozen_of_nonTeth G sub b a).2 hsf_src with ⟨tk, hpe⟩
      refine ⟨tk, hpe, ?_⟩
      have h1 : D.atomSrc G sub b a = D.frozenPos_out sub ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩ := by
        dsimp only [atomSrc]; rw [hpe]; dsimp only [postU, postDest]
        rw [dif_pos (D.tethFrozen_isFrozen tk)]
      exact h1.symm.trans hsrc
    let T_rhs : Finset (({ vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true }) × (Fin E ⊕ Fin E)) :=
      grp.biUnion fun vx =>
        ((Finset.univ.filter (fun e => D.isTether e = true ∧ D.src e = vx.1.1)).image (fun e => (vx, Sum.inl e))) ∪
        ((Finset.univ.filter (fun e => D.isTether e = true ∧ D.dst e = vx.1.1)).image (fun e => (vx, Sum.inr e)))
    let wRhs : ({ vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true }) × (Fin E ⊕ Fin E) → ℕ :=
      fun p => match p.2 with
        | Sum.inl e => D.width e p.1.1.2
        | Sum.inr e => D.width e (xorVec p.1.1.2 (D.shift e))
    have hT_sum : ∑ p ∈ T_rhs, wRhs p =
        ∑ vx ∈ grp,
          ((∑ e ∈ Finset.univ.filter (fun e => D.isTether e = true ∧ D.src e = vx.1.1), D.width e vx.1.2) +
           (∑ e ∈ Finset.univ.filter (fun e => D.isTether e = true ∧ D.dst e = vx.1.1),
              D.width e (xorVec vx.1.2 (D.shift e)))) := by
      dsimp only [T_rhs]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro vx _
        rw [Finset.sum_union]
        · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (congrArg Prod.snd h)),
              Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (congrArg Prod.snd h))]
        · rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨e1, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨e2, _, h⟩
          cases h
      · intro vx1 _ vx2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 : p.1 = vx1 := by
          rcases Finset.mem_union.mp hp1 with h | h <;>
            rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩ <;> rfl
        have h2 : p.1 = vx2 := by
          rcases Finset.mem_union.mp hp2 with h | h <;>
            rcases Finset.mem_image.mp h with ⟨e, _, rfl⟩ <;> rfl
        exact hne (h1.symm.trans h2)
    rw [← hT_sum]
    have hattach : (∑ a ∈ S_out, D.atomWidth G sub b a) = ∑ a ∈ S_out.attach, D.atomWidth G sub b a.1 :=
      (Finset.sum_attach S_out (fun a => D.atomWidth G sub b a)).symm
    rw [hattach]
    let φ : { a : Fin (D.numAtomOuter G sub b) // a ∈ S_out } →
        ({ vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true }) × (Fin E ⊕ Fin E) := fun a =>
      let tk := (hsplit a.1 a.2).choose
      let vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } :=
        ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩
      if D.isFrozen (D.src tk.1.1) then (vx, Sum.inl tk.1.1) else (vx, Sum.inr tk.1.1)
    refine finset_sum_le_of_injOn S_out.attach T_rhs (fun a => D.atomWidth G sub b a.1) wRhs φ ?_ ?_ ?_
    · intro a _
      dsimp only [φ, T_rhs]
      set tk := (hsplit a.1 a.2).choose
      have htk := (hsplit a.1 a.2).choose_spec
      set vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } :=
        ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩
      have hvx_mem : vx ∈ grp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk.2⟩
      refine Finset.mem_biUnion.mpr ⟨vx, hvx_mem, ?_⟩
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · rw [if_pos hsf]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tk.1.1, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tk.2.1, ?_⟩
        dsimp only [vx, tethFrozen]; rw [if_pos hsf]
      · rw [if_neg hsf]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tk.1.1, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tk.2.1, ?_⟩
        dsimp only [vx, tethFrozen]; rw [if_neg hsf]
    · intro a₁ _ a₂ _ hφ
      dsimp only [φ] at hφ
      set tk₁ := (hsplit a₁.1 a₁.2).choose
      set tk₂ := (hsplit a₂.1 a₂.2).choose
      have htk1 : (D.outerEquiv G sub b a₁.1).1 = Sum.inl tk₁ := (hsplit a₁.1 a₁.2).choose_spec.1
      have htk2 : (D.outerEquiv G sub b a₂.1).1 = Sum.inl tk₂ := (hsplit a₂.1 a₂.2).choose_spec.1
      have htk_eq : tk₁ = tk₂ := by
        by_cases h1 : D.isFrozen (D.src tk₁.1.1) = true <;> by_cases h2 : D.isFrozen (D.src tk₂.1.1) = true
        · rw [if_pos h1, if_pos h2] at hφ
          have hvx : D.tethFrozen tk₁ = D.tethFrozen tk₂ := congrArg (fun p => p.1.1) hφ
          have he : tk₁.1.1 = tk₂.1.1 := Sum.inl.inj (Prod.mk.inj hφ).2
          dsimp only [tethFrozen] at hvx; rw [if_pos h1, if_pos h2] at hvx
          have hx : tk₁.1.2 = tk₂.1.2 := (Prod.mk.inj hvx).2
          exact Subtype.ext (Prod.ext he hx)
        · rw [if_pos h1, if_neg h2] at hφ; have hc := (Prod.mk.inj hφ).2; cases hc
        · rw [if_neg h1, if_pos h2] at hφ; have hc := (Prod.mk.inj hφ).2; cases hc
        · rw [if_neg h1, if_neg h2] at hφ
          have hvx : D.tethFrozen tk₁ = D.tethFrozen tk₂ := congrArg (fun p => p.1.1) hφ
          have he : tk₁.1.1 = tk₂.1.1 := Sum.inr.inj (Prod.mk.inj hφ).2
          dsimp only [tethFrozen] at hvx; rw [if_neg h1, if_neg h2] at hvx
          have hx : tk₁.1.2 = tk₂.1.2 := by
            have hx0 : xorVec tk₁.1.2 (D.shift tk₁.1.1) = xorVec tk₂.1.2 (D.shift tk₂.1.1) := (Prod.mk.inj hvx).2
            rw [he] at hx0
            have := congrArg (fun z => xorVec z (D.shift tk₂.1.1)) hx0
            rwa [xorVec_self_right, xorVec_self_right] at this
          exact Subtype.ext (Prod.ext he hx)
      apply Subtype.ext
      apply (D.outerEquiv G sub b).injective
      apply Subtype.ext
      rw [htk1, htk2, htk_eq]
    · intro a _
      dsimp only [φ, wRhs]
      set tk := (hsplit a.1 a.2).choose
      have htk := (hsplit a.1 a.2).choose_spec
      have haw : D.atomWidth G sub b a.1 = D.width tk.1.1 tk.1.2 := by
        dsimp only [atomWidth]; rw [htk.1]; rfl
      rw [haw]
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · rw [if_pos hsf]; dsimp only [tethFrozen]; rw [if_pos hsf]
      · rw [if_neg hsf]; dsimp only [tethFrozen]; rw [if_neg hsf, xorVec_self_right]

private lemma halfKey_other_card_mul_u_le (v : Fin H) (x : Fin μ → Bool) :
    u * (Finset.univ.filter (fun hk : D.HalfKey => D.hkOther hk = (v, x))).card ≤
      D.outWidth v x + D.inWidth v x := by
  set S := Finset.univ.filter (fun hk : D.HalfKey => D.hkOther hk = (v, x))
  set S_src := S.filter (fun hk : D.HalfKey => hk.1.2.2.1 = true)
  set S_dst := S.filter (fun hk : D.HalfKey => hk.1.2.2.1 = false)
  have hdisj : Disjoint S_src S_dst := by
    rw [Finset.disjoint_left]; intro hk h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rw [a1] at a2; exact Bool.noConfusion a2
  have hunion : S_src ∪ S_dst = S := by
    ext hk; simp only [S_src, S_dst, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hb : hk.1.2.2.1 <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
  have hcard_split : S.card = S_src.card + S_dst.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard_split, mul_add]
  apply add_le_add
  · -- `u * S_src.card ≤ outWidth v x`
    have hfib : S_src.card =
        ∑ e ∈ Finset.univ.filter (fun e => D.src e = v),
          (S_src.filter (fun hk => hk.1.1 = e)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => hk.1.1)]
      · apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_eq_sum_ones]
      · intro hk hhk
        have h1 : D.hkOther hk = (v, x) := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
        have h2 : hk.1.2.2.1 = true := (Finset.mem_filter.mp hhk).2
        dsimp only [hkOther] at h1; rw [h2, if_pos rfl] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h1⟩
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro e _
    have hle : (S_src.filter (fun hk => hk.1.1 = e)).card ≤ D.width e x / u := by
      calc (S_src.filter (fun hk => hk.1.1 = e)).card
          ≤ (Finset.range (D.width e x / u)).card := by
            refine Finset.card_le_card_of_injOn (fun hk : D.HalfKey => hk.1.2.2.2) ?_ ?_
            · intro hk hhk
              have h1 : D.hkOther hk = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).1).2
              have h2 : hk.1.2.2.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
              have h3 : hk.1.1 = e := (Finset.mem_filter.mp hhk).2
              dsimp only [hkOther] at h1; rw [h2, if_pos rfl] at h1
              have hx : hk.1.2.1 = x := congrArg Prod.snd h1
              exact Finset.mem_range.mpr (by rw [← h3, ← hx]; exact hk.2.2)
            · intro hk₁ h₁ hk₂ h₂ hidx
              have he1 : hk₁.1.1 = e := (Finset.mem_filter.mp h₁).2
              have he2 : hk₂.1.1 = e := (Finset.mem_filter.mp h₂).2
              have hs1 : hk₁.1.2.2.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
              have hs2 : hk₂.1.2.2.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
              have ho1 : D.hkOther hk₁ = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
              have ho2 : D.hkOther hk₂ = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
              dsimp only [hkOther] at ho1 ho2; rw [hs1, if_pos rfl] at ho1; rw [hs2, if_pos rfl] at ho2
              have hx1 : hk₁.1.2.1 = x := congrArg Prod.snd ho1
              have hx2 : hk₂.1.2.1 = x := congrArg Prod.snd ho2
              apply Subtype.ext; apply Prod.ext (he1.trans he2.symm)
              apply Prod.ext (hx1.trans hx2.symm)
              exact Prod.ext (hs1.trans hs2.symm) hidx
        _ = D.width e x / u := Finset.card_range _
    exact le_trans (Nat.mul_le_mul_left u hle) (Nat.mul_div_le (D.width e x) u)
  · -- `u * S_dst.card ≤ inWidth v x`
    have hfib : S_dst.card =
        ∑ e ∈ Finset.univ.filter (fun e => D.dst e = v),
          (S_dst.filter (fun hk => hk.1.1 = e)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => hk.1.1)]
      · apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_eq_sum_ones]
      · intro hk hhk
        have h1 : D.hkOther hk = (v, x) := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
        have h2 : hk.1.2.2.1 = false := (Finset.mem_filter.mp hhk).2
        dsimp only [hkOther] at h1; rw [h2, if_neg Bool.false_ne_true] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h1⟩
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro e _
    have hle : (S_dst.filter (fun hk => hk.1.1 = e)).card ≤ D.width e (xorVec x (D.shift e)) / u := by
      calc (S_dst.filter (fun hk => hk.1.1 = e)).card
          ≤ (Finset.range (D.width e (xorVec x (D.shift e)) / u)).card := by
            refine Finset.card_le_card_of_injOn (fun hk : D.HalfKey => hk.1.2.2.2) ?_ ?_
            · intro hk hhk
              have h1 : D.hkOther hk = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).1).2
              have h2 : hk.1.2.2.1 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
              have h3 : hk.1.1 = e := (Finset.mem_filter.mp hhk).2
              dsimp only [hkOther] at h1; rw [h2, if_neg Bool.false_ne_true] at h1
              have hx : hk.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec hk.1.2.1 (D.shift hk.1.1) = x := congrArg Prod.snd h1
                rw [h3] at hx0; rw [← hx0, xorVec_self_right]
              exact Finset.mem_range.mpr (by rw [← hx, ← h3]; exact hk.2.2)
            · intro hk₁ h₁ hk₂ h₂ hidx
              have he1 : hk₁.1.1 = e := (Finset.mem_filter.mp h₁).2
              have he2 : hk₂.1.1 = e := (Finset.mem_filter.mp h₂).2
              have hs1 : hk₁.1.2.2.1 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
              have hs2 : hk₂.1.2.2.1 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
              have ho1 : D.hkOther hk₁ = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
              have ho2 : D.hkOther hk₂ = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
              dsimp only [hkOther] at ho1 ho2
              rw [hs1, if_neg Bool.false_ne_true] at ho1; rw [hs2, if_neg Bool.false_ne_true] at ho2
              have hx1 : hk₁.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec hk₁.1.2.1 (D.shift hk₁.1.1) = x := congrArg Prod.snd ho1
                rw [he1] at hx0; rw [← hx0, xorVec_self_right]
              have hx2 : hk₂.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec hk₂.1.2.1 (D.shift hk₂.1.1) = x := congrArg Prod.snd ho2
                rw [he2] at hx0; rw [← hx0, xorVec_self_right]
              apply Subtype.ext; apply Prod.ext (he1.trans he2.symm)
              apply Prod.ext (hx1.trans hx2.symm)
              exact Prod.ext (hs1.trans hs2.symm) hidx
        _ = D.width e (xorVec x (D.shift e)) / u := Finset.card_range _
    exact le_trans (Nat.mul_le_mul_left u hle) (Nat.mul_div_le _ u)

private lemma ttHalfs_to_other_bound (sub : SubParam ϱ) (v : Fin H) (hv : D.isFrozen v = false)
    (g : Fin (2 ^ (μ - ϱ))) (sl : ℕ) :
    let SrcPacks := Finset.univ.filter
      (fun p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin (K1Of Δ) =>
        D.isFrozen p.1 = false ∧ D.slotTarget sub.1 p.1 p.2.1 p.2.2.1.1 p.2.2.2 = some (v, g, sl))
    S_scale * u * (∑ p ∈ SrcPacks, D.ttHalfCount sub p.1 p.2.1 p.2.2.1.1 p.2.2.2) ≤
      A_param * S_scale * B := by
  intro SrcPacks
  set T_hk := Finset.univ.filter (fun hk : D.HalfKey =>
    (D.hkOther hk).1 = v ∧ D.gOf (D.hkOther hk).2 = g ∧
    D.colSlotOf sub.1 v g (D.iOf (D.hkOther hk).2) = sl)
  have hsum_le_card : (∑ p ∈ SrcPacks, D.ttHalfCount sub p.1 p.2.1 p.2.2.1.1 p.2.2.2) ≤ T_hk.card := by
    have h1 : (∑ p ∈ SrcPacks, D.ttHalfCount sub p.1 p.2.1 p.2.2.1.1 p.2.2.2) =
        Fintype.card (Σ p : { p // p ∈ SrcPacks }, D.TTHalfs sub p.1.1 p.1.2.1 p.1.2.2.1.1 p.1.2.2.2) := by
      rw [Fintype.card_sigma, ← Finset.sum_attach SrcPacks]
      apply Finset.sum_congr rfl; intro p _
      exact (D.card_ttHalfs sub p.1.1 (Finset.mem_filter.mp p.2).2.1 p.1.2.1 p.1.2.2.1.1 p.1.2.2.2).symm
    rw [h1]
    have hcard_T : T_hk.card = Fintype.card { hk : D.HalfKey // hk ∈ T_hk } := (Fintype.card_coe T_hk).symm
    rw [hcard_T]
    have hmemT : ∀ (p : { p // p ∈ SrcPacks }) (q : D.TTHalfs sub p.1.1 p.1.2.1 p.1.2.2.1.1 p.1.2.2.2), q.1 ∈ T_hk := by
      intro p q
      have hp := (Finset.mem_filter.mp p.2).2
      have hst := hp.2; dsimp only [slotTarget] at hst
      have hhk := q.2
      rw [hhk.2.2.2.2.1] at hst; dsimp only [Option.elim] at hst
      rcases hhk.2.2.2.2.2.2 with ⟨j', p', happ, _, hcol_o, _⟩
      rw [happ] at hst; dsimp only [Option.elim] at hst
      have hpair := Option.some.inj hst
      have hv_eq : (D.hkOther q.1).1 = v := by
        have := D.hkOther_from_owner q.1
        rw [congrArg Prod.fst this]
        exact congrArg Prod.fst hpair
      have hg_eq : D.gOf (D.hkOther q.1).2 = g := by
        have := D.hkOther_from_owner q.1
        rw [congrArg Prod.snd this, D.gOf_xor_shift, hhk.2.1]
        exact congrArg (fun z => z.2.1) hpair
      have hsl_eq : colSlot j' p' = sl := congrArg (fun z => z.2.2) hpair
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq, hg_eq, ?_⟩
      rw [hv_eq, hg_eq] at hcol_o; exact hcol_o.trans hsl_eq
    refine Fintype.card_le_of_injective
      (fun q : Σ p : { p // p ∈ SrcPacks }, D.TTHalfs sub p.1.1 p.1.2.1 p.1.2.2.1.1 p.1.2.2.2 =>
        (⟨q.2.1, hmemT q.1 q.2⟩ : { hk : D.HalfKey // hk ∈ T_hk })) ?_
    rintro ⟨⟨⟨v1, g1, sl1, r1⟩, hp1⟩, ⟨hk1, h1⟩⟩ ⟨⟨⟨v2, g2, sl2, r2⟩, hp2⟩, ⟨hk2, h2⟩⟩ hEq
    have hhk_eq : hk1 = hk2 := congrArg Subtype.val hEq
    subst hhk_eq
    have hp1_eq : v1 = v2 := h1.1.symm.trans h2.1
    have hp2_eq : g1 = g2 := h1.2.1.symm.trans h2.2.1
    have hp3_eq : sl1 = sl2 := by
      have hc1 : D.colSlotOf sub.1 v1 g1 (D.iOf (D.hkOwner hk1).2) = sl1.1 := h1.2.2.2.1
      have hc2 : D.colSlotOf sub.1 v2 g2 (D.iOf (D.hkOwner hk1).2) = sl2.1 := h2.2.2.2.1
      apply Fin.ext; rw [← hc1, ← hc2, hp1_eq, hp2_eq]
    have hp4_eq : r1 = r2 := by
      have ha1 : D.actInc v1 ⟨r1.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
          have h := r1.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩ =
          some (hk1.1.1, hk1.1.2.2.1) := h1.2.2.2.2.1
      have ha2 : D.actInc v2 ⟨r2.1 / K_rc (sAct Δ), Nat.div_lt_of_lt_mul (by
          have h := r2.2; dsimp only [K1Of] at h; rw [Nat.mul_comm]; exact h)⟩ =
          some (hk1.1.1, hk1.1.2.2.1) := h2.2.2.2.2.1
      rw [hp1_eq] at ha1
      have ha_eq := D.hactInc_inj v2 _ _ _ ha1 ha2
      rcases h1.2.2.2.2.2 with ⟨_, _, _, _, _, hrc1⟩
      rcases h2.2.2.2.2.2 with ⟨_, _, _, _, _, hrc2⟩
      dsimp only at hrc1 hrc2
      have hrc_eq : r1.1 % K_rc (sAct Δ) = r2.1 % K_rc (sAct Δ) := by
        rw [← hrc1.2, ← hrc2.2, hp1_eq, hp2_eq]
      apply Fin.ext
      have hdiv_eq : r1.1 / K_rc (sAct Δ) = r2.1 / K_rc (sAct Δ) := congrArg Fin.val ha_eq
      have hd1 := Nat.div_add_mod r1.1 (K_rc (sAct Δ))
      have hd2 := Nat.div_add_mod r2.1 (K_rc (sAct Δ))
      rw [← hd1, ← hd2, hdiv_eq, hrc_eq]
    subst hp1_eq; subst hp2_eq; subst hp3_eq; subst hp4_eq
    rfl
  have hT_bound : u * T_hk.card ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
        (D.outWidth v (D.xOf g i) + D.inWidth v (D.xOf g i)) := by
    have hfib : T_hk.card =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
          (T_hk.filter (fun hk => D.iOf (D.hkOther hk).2 = i)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => D.iOf (D.hkOther hk).2)]
      · apply Finset.sum_congr rfl; intro i _; rw [← Finset.card_eq_sum_ones]
      · intro hk hhk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hhk).2.2.2⟩
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hsub : T_hk.filter (fun hk => D.iOf (D.hkOther hk).2 = i) ⊆
        Finset.univ.filter (fun hk : D.HalfKey => D.hkOther hk = (v, D.xOf g i)) := by
      intro hk hhk
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
      have h2 := (Finset.mem_filter.mp hhk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext h1.1 ?_⟩
      rw [← D.xOf_gOf_iOf (D.hkOther hk).2, h1.2.1, h2]
    exact le_trans (Nat.mul_le_mul_left u (Finset.card_le_card hsub)) (D.halfKey_other_card_mul_u_le v (D.xOf g i))
  calc S_scale * u * (∑ p ∈ SrcPacks, D.ttHalfCount sub p.1 p.2.1 p.2.2.1.1 p.2.2.2)
      ≤ S_scale * (u * T_hk.card) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S_scale (Nat.mul_le_mul_left u hsum_le_card)
    _ ≤ S_scale * ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
          (D.outWidth v (D.xOf g i) + D.inWidth v (D.xOf g i)) := Nat.mul_le_mul_left S_scale hT_bound
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
          S_scale * (D.outWidth v (D.xOf g i) + D.inWidth v (D.xOf g i)) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
          D.loadNat v (D.xOf g i) := Finset.sum_le_sum fun i _ => D.hload_ge v (D.xOf g i) hv
    _ ≤ A_param * S_scale * B := D.colSlot_sum_loadNat_le sub.1 v g sl

private lemma cellOfIn_sl_lt_of_not_zeroAct (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v₀ : Fin H) (x₀ : Fin μ → Bool)
    (hv₀ : D.isFrozen v₀ = false)
    (hnz : D.isZeroAct v₀ (D.gOf x₀) (D.iOf x₀) = false) :
    (D.cellOfIn sub b v₀ x₀).1.1 % (3 * 2 ^ ϱ) < 2 * 2 ^ ϱ := by
  have hr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
  have hmod : ∀ (v1 : Fin H) (sl1 : ℕ), sl1 < 2 * 2 ^ ϱ →
      (mkHostPos (H := H) (ϱ := ϱ) v1 sl1).1 % (3 * 2 ^ ϱ) < 2 * 2 ^ ϱ := by
    intro v1 sl1 hsl1
    dsimp only [mkHostPos]
    rw [min_eq_left (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hsl1
  have hcol : D.colSlotOf sub.1 v₀ (D.gOf x₀) (D.iOf x₀) < 2 * 2 ^ ϱ :=
    Nat.lt_of_lt_of_le (D.colSlotOf_lt sub.1 _ _ _) (by omega)
  dsimp only [cellOfIn]; rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hthin : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf x₀).1 = false
  · rw [if_pos hthin]
    by_cases hsm : D.colSlotOf sub.1 v₀ (D.gOf x₀) (D.iOf x₀) < 2 * 2 ^ ϱ ∧
        D.packIdx sub v₀ (D.gOf x₀) (D.iOf x₀) < A_param
    · rw [dif_pos hsm]
      cases hga : D.greedyAssign sub v₀ (D.gOf x₀) (D.colSlotOf sub.1 v₀ (D.gOf x₀) (D.iOf x₀))
          ⟨D.packIdx sub v₀ (D.gOf x₀) (D.iOf x₀), hsm.2⟩ with
      | none => exact hmod v₀ _ hcol
      | some ro =>
          dsimp only [Option.elim]
          by_cases htc : D.takeCol sub b v₀ (D.gOf x₀) ⟨_, hsm.1⟩ ⟨_, hsm.2⟩ = true
          · rw [if_pos htc]
            cases hst : D.slotTarget sub.1 v₀ (D.gOf x₀) (D.colSlotOf sub.1 v₀ (D.gOf x₀) (D.iOf x₀)) ro.1 with
            | none => exact hmod v₀ _ hcol
            | some tgt =>
                dsimp only [Option.elim]
                have hsl1 := D.slotTarget_sl_lt_of_greedyAssign G sub v₀ hv₀ _ _ _ ro.1 ro.2 hga tgt.1 tgt.2.1 tgt.2.2 hst
                exact hmod tgt.1 tgt.2.2 (by omega)
          · rw [if_neg htc]; exact hmod v₀ _ hcol
    · rw [dif_neg hsm]; exact hmod v₀ _ hcol
  · rw [if_neg hthin]; exact hmod v₀ _ hcol

private lemma cell_zeroAct_card_le_one (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hsl : 2 * 2 ^ ϱ ≤ v'.1 % (3 * 2 ^ ϱ)) :
    D.cellNumIn sub b v' x' ≤ 1 ∧
    ∀ q : Fin (D.cellNumIn sub b v' x'),
      let vx := D.cellInList sub b v' x' q
      D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = true := by
  have hall : ∀ q : Fin (D.cellNumIn sub b v' x'),
      D.isZeroAct (D.cellInList sub b v' x' q).1 (D.gOf (D.cellInList sub b v' x' q).2)
        (D.iOf (D.cellInList sub b v' x' q).2) = true := by
    intro q
    set vx := D.cellInList sub b v' x' q
    have hq_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
    have hq_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
    by_contra hnz
    have hnz' : D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = false := Bool.eq_false_iff.mpr hnz
    have hlt := D.cellOfIn_sl_lt_of_not_zeroAct G sub b vx.1 vx.2 hq_act hnz'
    rw [hq_cell] at hlt; dsimp only at hlt; omega
  refine ⟨?_, hall⟩
  by_contra hgt
  have h2 : 1 < D.cellNumIn sub b v' x' := by omega
  let q0 : Fin (D.cellNumIn sub b v' x') := ⟨0, by omega⟩
  let q1 : Fin (D.cellNumIn sub b v' x') := ⟨1, h2⟩
  have hneq : q0 ≠ q1 := by intro h; have := congrArg Fin.val h; dsimp only [q0, q1] at this; omega
  have heq : D.cellInList sub b v' x' q0 = D.cellInList sub b v' x' q1 := by
    have extract : ∀ q : Fin (D.cellNumIn sub b v' x'),
        let vx := D.cellInList sub b v' x' q
        vx.1 = originPos (H := H) (ϱ := ϱ) v' ∧
        D.highBits vx.2 = x' ∧
        2 * 2 ^ ϱ + (D.αPerm sub.1 (D.iOf vx.2)).1 = v'.1 % (3 * 2 ^ ϱ) := by
      intro q
      set vx := D.cellInList sub b v' x' q
      have hz : D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = true := hall q
      have hc : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
      dsimp only [cellOfIn] at hc; rw [hz, if_pos rfl] at hc
      have h1 : (mkHostPos (H := H) (ϱ := ϱ) vx.1
          (2 * 2 ^ ϱ + (D.αPerm sub.1 (D.iOf vx.2)).1)) = v' := congrArg Prod.fst hc
      have hlt : 2 * 2 ^ ϱ + (D.αPerm sub.1 (D.iOf vx.2)).1 < 3 * 2 ^ ϱ := by
        have := (D.αPerm sub.1 (D.iOf vx.2)).2; omega
      refine ⟨(originPos_mkHostPos _ _).symm.trans (congrArg originPos h1), congrArg Prod.snd hc, ?_⟩
      have hmod := congrArg (fun p : Fin (3 * 2 ^ ϱ * H) => p.1 % (3 * 2 ^ ϱ)) h1
      dsimp only [mkHostPos] at hmod
      rw [min_eq_left (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    have e0 := extract q0; have e1 := extract q1
    apply Prod.ext (e0.1.trans e1.1.symm)
    have hg0 : D.gOf (D.cellInList sub b v' x' q0).2 = D.gOf (D.cellInList sub b v' x' q1).2 := by
      apply Fin.ext; dsimp only [gOf]; rw [e0.2.1, e1.2.1]
    have hi0 : D.iOf (D.cellInList sub b v' x' q0).2 = D.iOf (D.cellInList sub b v' x' q1).2 := by
      apply (D.αPerm sub.1).injective; apply Fin.ext; omega
    rw [← D.xOf_gOf_iOf (D.cellInList sub b v' x' q0).2, ← D.xOf_gOf_iOf (D.cellInList sub b v' x' q1).2, hg0, hi0]
  exact hneq ((D.cellInEquiv sub b v' x').injective (Subtype.ext heq))

private lemma cell_loadNat_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    (∑ q : Fin (D.cellNumIn sub b v' x'),
      D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) ≤
      2 * A_param * S_scale * B := by
  set v := originPos (H := H) (ϱ := ϱ) v'
  set g : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat x', bitsToNat_lt x'⟩
  set sl := v'.1 % (3 * 2 ^ ϱ)
  by_cases hsl : 2 * 2 ^ ϱ ≤ sl
  · have hcard := (D.cell_zeroAct_card_le_one G sub b v' x' hsl).1
    calc (∑ q : Fin (D.cellNumIn sub b v' x'),
          D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2)
        ≤ ∑ _q : Fin (D.cellNumIn sub b v' x'), S_scale * B := Finset.sum_le_sum fun q _ => D.hload_le _ _
      _ = D.cellNumIn sub b v' x' * (S_scale * B) := by simp
      _ ≤ 1 * (S_scale * B) := Nat.mul_le_mul_right _ hcard
      _ ≤ (2 * A_param) * (S_scale * B) := Nat.mul_le_mul_right _ (by have := D.hA_pos; omega)
      _ = 2 * A_param * S_scale * B := by ring
  · have hsl_lt : sl < 2 * 2 ^ ϱ := by omega
    have hhr : 0 < 3 * 2 ^ ϱ := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
    have hmk_v' : mkHostPos (H := H) (ϱ := ϱ) v sl = v' := by
      ext; dsimp only [mkHostPos, v, originPos, sl]
      rw [min_eq_left (by omega), Nat.mul_comm, Nat.div_add_mod]
    let isHome (q : Fin (D.cellNumIn sub b v' x')) : Prop :=
      let vx := D.cellInList sub b v' x' q
      vx.1 = v ∧ D.gOf vx.2 = g ∧ D.colSlotOf sub.1 v g (D.iOf vx.2) = sl
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isHome]
    have hhome : (∑ q ∈ Finset.univ.filter isHome,
        D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) ≤ A_param * S_scale * B := by
      have h1 : (∑ q ∈ Finset.univ.filter isHome,
          D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => D.colSlotOf sub.1 v g i = sl),
            D.loadNat v (D.xOf g i) := by
        refine finset_sum_le_of_injOn _ _ _ _ (fun q => D.iOf (D.cellInList sub b v' x' q).2) ?_ ?_ ?_
        · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2.2⟩
        · intro q₁ h₁ q₂ h₂ hi
          have m1 := (Finset.mem_filter.mp h₁).2; have m2 := (Finset.mem_filter.mp h₂).2
          have hi' : D.iOf (D.cellInList sub b v' x' q₁).2 = D.iOf (D.cellInList sub b v' x' q₂).2 := hi
          apply (D.cellInEquiv sub b v' x').injective; apply Subtype.ext
          apply Prod.ext (m1.1.trans m2.1.symm)
          rw [← D.xOf_gOf_iOf (D.cellInList sub b v' x' q₁).2,
              ← D.xOf_gOf_iOf (D.cellInList sub b v' x' q₂).2, m1.2.1, m2.2.1, hi']
        · intro q hq
          have m := (Finset.mem_filter.mp hq).2
          rw [m.1, ← m.2.1, D.xOf_gOf_iOf]
      exact le_trans h1 (D.colSlot_sum_loadNat_le sub.1 v g sl)
    set SrcPacks := Finset.univ.filter
      (fun p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin (K1Of Δ) =>
        D.isFrozen p.1 = false ∧ D.slotTarget sub.1 p.1 p.2.1 p.2.2.1.1 p.2.2.2 = some (v, g, sl))
    have hmoved_props : ∀ q : Fin (D.cellNumIn sub b v' x'), ¬isHome q →
        let vx := D.cellInList sub b v' x' q
        let g₀ := D.gOf vx.2; let i₀ := D.iOf vx.2; let sl₀ := D.colSlotOf sub.1 vx.1 g₀ i₀
        D.isZeroAct vx.1 g₀ i₀ = false ∧
        affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i₀.1 = false ∧
        sl₀ < 2 * 2 ^ ϱ ∧
        ∃ hm : D.packIdx sub vx.1 g₀ i₀ < A_param,
        ∃ rIdx off,
          D.greedyAssign sub vx.1 g₀ sl₀ ⟨D.packIdx sub vx.1 g₀ i₀, hm⟩ = some (rIdx, off) ∧
          D.slotTarget sub.1 vx.1 g₀ sl₀ rIdx = some (v, g, sl) := by
      intro q hnh
      set vx := D.cellInList sub b v' x' q
      set g₀ := D.gOf vx.2; set i₀ := D.iOf vx.2; set sl₀ := D.colSlotOf sub.1 vx.1 g₀ i₀
      have hq_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
      have hq_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
      have hcol_lt : sl₀ < 2 * 2 ^ ϱ := Nat.lt_of_lt_of_le (D.colSlotOf_lt sub.1 _ _ _) (by omega)
      have hnot_stay : (mkHostPos (H := H) (ϱ := ϱ) vx.1 sl₀, D.highBits vx.2) ≠ (v', x') := by
        intro hstay; apply hnh
        have hmk : mkHostPos (H := H) (ϱ := ϱ) vx.1 sl₀ = mkHostPos (H := H) (ϱ := ϱ) v sl :=
          (congrArg Prod.fst hstay).trans hmk_v'.symm
        have hinj := mkHostPos_inj (by omega) (by omega) hmk
        have hhb : D.highBits vx.2 = x' := congrArg Prod.snd hstay
        have hg_eq : g₀ = g := Fin.ext (by dsimp only [g₀, gOf, g]; rw [hhb])
        refine ⟨hinj.1, hg_eq, ?_⟩
        rw [← hinj.1, ← hg_eq]; exact hinj.2
      have hnz : D.isZeroAct vx.1 g₀ i₀ = false := by
        by_contra hz
        have hz' : D.isZeroAct vx.1 g₀ i₀ = true := Bool.eq_true_of_not_eq_false hz
        have hc := hq_cell; dsimp only [cellOfIn] at hc; rw [hz', if_pos rfl] at hc
        have h1 := congrArg (fun p : Fin (3 * 2 ^ ϱ * H) × _ => p.1.1 % (3 * 2 ^ ϱ)) hc
        dsimp only [mkHostPos] at h1
        have hlt : 2 * 2 ^ ϱ + (D.αPerm sub.1 i₀).1 < 3 * 2 ^ ϱ := by have := (D.αPerm sub.1 i₀).2; omega
        rw [min_eq_left (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h1
        omega
      have hm_lt : D.packIdx sub vx.1 g₀ i₀ < A_param := G.hpack_lt sub vx.1 g₀ i₀ hq_act hnz
      have hc := hq_cell; dsimp only [cellOfIn] at hc; rw [hnz, if_neg Bool.false_ne_true] at hc
      have hthin : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i₀.1 = false := by
        by_contra ht; rw [if_neg ht] at hc; exact hnot_stay hc
      rw [if_pos hthin, dif_pos ⟨hcol_lt, hm_lt⟩] at hc
      cases hga : D.greedyAssign sub vx.1 g₀ sl₀ ⟨D.packIdx sub vx.1 g₀ i₀, hm_lt⟩ with
      | none => rw [hga] at hc; dsimp only [Option.elim] at hc; exact absurd hc hnot_stay
      | some ro =>
          rw [hga] at hc; dsimp only [Option.elim] at hc
          by_cases htc : D.takeCol sub b vx.1 g₀ ⟨sl₀, hcol_lt⟩ ⟨_, hm_lt⟩ = true
          · rw [if_pos htc] at hc
            cases hst : D.slotTarget sub.1 vx.1 g₀ sl₀ ro.1 with
            | none => rw [hst] at hc; dsimp only [Option.elim] at hc; exact absurd hc hnot_stay
            | some tgt =>
                rw [hst] at hc; dsimp only [Option.elim] at hc
                have hsl1 := D.slotTarget_sl_lt_of_greedyAssign G sub vx.1 hq_act g₀ sl₀ _ ro.1 ro.2 hga
                  tgt.1 tgt.2.1 tgt.2.2 hst
                have hmk : mkHostPos (H := H) (ϱ := ϱ) tgt.1 tgt.2.2 = mkHostPos (H := H) (ϱ := ϱ) v sl :=
                  (congrArg Prod.fst hc).trans hmk_v'.symm
                have hinj := mkHostPos_inj (by omega) (by omega) hmk
                have hg1 : tgt.2.1 = g := by
                  have hsnd : natToBits (n := μ - ϱ) tgt.2.1.1 = x' := congrArg Prod.snd hc
                  apply Fin.ext; dsimp only [g]
                  rw [← hsnd, bitsToNat_natToBits tgt.2.1.2]
                refine ⟨hnz, hthin, hcol_lt, hm_lt, ro.1, ro.2, hga, ?_⟩
                rw [hst]; exact congrArg some (Prod.ext hinj.1 (Prod.ext hg1 hinj.2))
          · rw [if_neg htc] at hc; exact absurd hc hnot_stay
    set M_set := Finset.univ.filter (fun q : Fin (D.cellNumIn sub b v' x') => ¬isHome q)
    have hmoved : (∑ q ∈ M_set, D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) ≤
        A_param * S_scale * B := by
      let packKey : { q // q ∈ M_set } →
          (Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin (K1Of Δ)) × Fin A_param := fun q =>
        let vx := D.cellInList sub b v' x' q.1
        let pr := hmoved_props q.1 (Finset.mem_filter.mp q.2).2
        let hm := pr.2.2.2.choose
        let rIdx := pr.2.2.2.choose_spec.choose
        ((vx.1, D.gOf vx.2, ⟨D.colSlotOf sub.1 vx.1 (D.gOf vx.2) (D.iOf vx.2), pr.2.2.1⟩, rIdx),
         ⟨D.packIdx sub vx.1 (D.gOf vx.2) (D.iOf vx.2), hm⟩)
      let T_pm : Finset ((Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin (K1Of Δ)) × Fin A_param) :=
        SrcPacks.biUnion fun p =>
          (Finset.univ.filter (fun m : Fin A_param =>
            ∃ off, D.greedyAssign sub p.1 p.2.1 p.2.2.1.1 m = some (p.2.2.2, off))).image (fun m => (p, m))
      rw [← Finset.sum_attach M_set]
      have hfib : (∑ q ∈ M_set.attach,
          D.loadNat (D.cellInList sub b v' x' q.1).1 (D.cellInList sub b v' x' q.1).2) =
          ∑ pm ∈ T_pm, ∑ q ∈ M_set.attach.filter (fun q => packKey q = pm),
            D.loadNat (D.cellInList sub b v' x' q.1).1 (D.cellInList sub b v' x' q.1).2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := packKey) (t := T_pm)]
        intro q _
        dsimp only [packKey, T_pm]
        set vx := D.cellInList sub b v' x' q.1
        have pr := hmoved_props q.1 (Finset.mem_filter.mp q.2).2
        have hm := pr.2.2.2.choose
        have hga_st := pr.2.2.2.choose_spec.choose_spec
        set rIdx := pr.2.2.2.choose_spec.choose
        set p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin (K1Of Δ) :=
          (vx.1, D.gOf vx.2, ⟨D.colSlotOf sub.1 vx.1 (D.gOf vx.2) (D.iOf vx.2), pr.2.2.1⟩, rIdx)
        refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_image.mpr ⟨⟨D.packIdx sub vx.1 (D.gOf vx.2) (D.iOf vx.2), hm⟩, ?_, rfl⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cellInEquiv sub b v' x' q.1).2.1, hga_st.choose_spec.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga_st.choose, hga_st.choose_spec.1⟩
      rw [hfib]
      have hle_dem : (∑ pm ∈ T_pm, ∑ q ∈ M_set.attach.filter (fun q => packKey q = pm),
          D.loadNat (D.cellInList sub b v' x' q.1).1 (D.cellInList sub b v' x' q.1).2) ≤
          ∑ pm ∈ T_pm, D.packDem sub pm.1.1 pm.1.2.1 pm.1.2.2.1.1 pm.2.1 := by
        apply Finset.sum_le_sum; intro pm _
        dsimp only [packDem]
        refine finset_sum_le_of_injOn _ _ _ _ (fun q => D.iOf (D.cellInList sub b v' x' q.1).2) ?_ ?_ ?_
        · intro q hq
          have heq : packKey q = pm := (Finset.mem_filter.mp hq).2
          have pr := hmoved_props q.1 (Finset.mem_filter.mp q.2).2
          have hv1 : (D.cellInList sub b v' x' q.1).1 = pm.1.1 := congrArg (fun z => z.1.1) heq
          have hg1 : D.gOf (D.cellInList sub b v' x' q.1).2 = pm.1.2.1 := congrArg (fun z => z.1.2.1) heq
          have hsl1 : D.colSlotOf sub.1 (D.cellInList sub b v' x' q.1).1 (D.gOf (D.cellInList sub b v' x' q.1).2)
              (D.iOf (D.cellInList sub b v' x' q.1).2) = pm.1.2.2.1.1 := congrArg (fun z => z.1.2.2.1.1) heq
          have hm1 : D.packIdx sub (D.cellInList sub b v' x' q.1).1 (D.gOf (D.cellInList sub b v' x' q.1).2)
              (D.iOf (D.cellInList sub b v' x' q.1).2) = pm.2.1 := congrArg (fun z => z.2.1) heq
          rw [hv1, hg1] at hsl1 hm1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, pr.2.1, hsl1, hm1⟩
          rw [← hv1, ← hg1]; exact pr.1
        · intro q₁ h₁ q₂ h₂ hi
          have e1 : packKey q₁ = pm := (Finset.mem_filter.mp h₁).2
          have e2 : packKey q₂ = pm := (Finset.mem_filter.mp h₂).2
          have hv1 : (D.cellInList sub b v' x' q₁.1).1 = (D.cellInList sub b v' x' q₂.1).1 :=
            (congrArg (fun z => z.1.1) e1).trans (congrArg (fun z => z.1.1) e2).symm
          have hg1 : D.gOf (D.cellInList sub b v' x' q₁.1).2 = D.gOf (D.cellInList sub b v' x' q₂.1).2 :=
            (congrArg (fun z => z.1.2.1) e1).trans (congrArg (fun z => z.1.2.1) e2).symm
          have hi' : D.iOf (D.cellInList sub b v' x' q₁.1).2 = D.iOf (D.cellInList sub b v' x' q₂.1).2 := hi
          apply Subtype.ext; apply (D.cellInEquiv sub b v' x').injective; apply Subtype.ext
          apply Prod.ext hv1
          rw [← D.xOf_gOf_iOf (D.cellInList sub b v' x' q₁.1).2,
              ← D.xOf_gOf_iOf (D.cellInList sub b v' x' q₂.1).2, hg1, hi']
        · intro q hq
          have heq : packKey q = pm := (Finset.mem_filter.mp hq).2
          have hv1 : (D.cellInList sub b v' x' q.1).1 = pm.1.1 := congrArg (fun z => z.1.1) heq
          have hg1 : D.gOf (D.cellInList sub b v' x' q.1).2 = pm.1.2.1 := congrArg (fun z => z.1.2.1) heq
          rw [hv1, ← hg1, D.xOf_gOf_iOf]
      have hT_dem : (∑ pm ∈ T_pm, D.packDem sub pm.1.1 pm.1.2.1 pm.1.2.2.1.1 pm.2.1) ≤
          S_scale * u * ∑ p ∈ SrcPacks, D.ttHalfCount sub p.1 p.2.1 p.2.2.1.1 p.2.2.2 := by
        dsimp only [T_pm]
        rw [Finset.sum_biUnion, Finset.mul_sum]
        · apply Finset.sum_le_sum; intro p hp
          rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
          exact G.hgreedy_dem sub p.1 p.2.1 p.2.2.1.1 (Finset.mem_filter.mp hp).2.1 p.2.2.2
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro pm h1 h2
          rcases Finset.mem_image.mp h1 with ⟨m1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨m2, _, h⟩
          exact hne (congrArg Prod.fst h).symm
      exact le_trans (le_trans hle_dem hT_dem) (D.ttHalfs_to_other_bound sub v hact g sl)
    calc (∑ q ∈ Finset.univ.filter isHome, _) + (∑ q ∈ Finset.univ.filter (fun q => ¬isHome q), _)
        ≤ A_param * S_scale * B + A_param * S_scale * B := add_le_add hhome hmoved
      _ = 2 * A_param * S_scale * B := by ring

private lemma cell_Win_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    (∑ q : Fin (D.cellNumIn sub b v' x'),
      (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
       D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2)) ≤
      2 * A_param * B := by
  have h1 : S_scale * (∑ q : Fin (D.cellNumIn sub b v' x'),
      (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
       D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2)) ≤
      S_scale * (2 * A_param * B) := by
    calc S_scale * _
        = ∑ q : Fin (D.cellNumIn sub b v' x'),
            S_scale * (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
              D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) := Finset.mul_sum ..
      _ ≤ ∑ q : Fin (D.cellNumIn sub b v' x'),
            D.loadNat (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 :=
          Finset.sum_le_sum fun q _ => D.hload_ge _ _ (D.cellInEquiv sub b v' x' q).2.1
      _ ≤ 2 * A_param * S_scale * B := D.cell_loadNat_le G sub b v' x' hact
      _ = S_scale * (2 * A_param * B) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (by have := D.hS; omega)

private abbrev CellHEnd (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :=
  { p : D.HalfKey × Bool // D.cellOfIn sub b (D.hkEnd sub p.1 p.2).1 (D.hkEnd sub p.1 p.2).2 = (v', x') }

private noncomputable instance (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) : Fintype (D.CellHEnd sub b v' x') :=
  Subtype.fintype _

private lemma hkEnd_count_mul_bz_le (sub : SubParam ϱ) (v : Fin H) (x : Fin μ → Bool) :
    (Finset.univ.filter (fun p : D.HalfKey × Bool => D.hkEnd sub p.1 p.2 = (v, x))).card * (b_gad * D.zUnit) ≤
      D.outWidth v x + D.inWidth v x := by
  set S := Finset.univ.filter (fun p : D.HalfKey × Bool => D.hkEnd sub p.1 p.2 = (v, x))
  set S_src := S.filter (fun p => D.hkEndSide sub p.1 p.2 = false)
  set S_dst := S.filter (fun p => D.hkEndSide sub p.1 p.2 = true)
  have hdisj : Disjoint S_src S_dst := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rw [a1] at a2; exact Bool.noConfusion a2
  have hunion : S_src ∪ S_dst = S := by
    ext p; simp only [S_src, S_dst, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hb : D.hkEndSide sub p.1 p.2 <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]
  have hcard : S.card = S_src.card + S_dst.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard, add_mul]
  have hside_inj : ∀ (hk : D.HalfKey) (b1 b2 : Bool),
      D.hkEndSide sub hk b1 = D.hkEndSide sub hk b2 → b1 = b2 := by
    intro hk b1 b2 h; dsimp only [hkEndSide] at h
    cases b1 <;> cases b2 <;> cases D.hkOwnerThick sub hk <;> cases hk.1.2.2.1 <;> simp at h ⊢
  apply add_le_add
  · have hfib : S_src.card =
        ∑ e ∈ Finset.univ.filter (fun e => D.src e = v), (S_src.filter (fun p => p.1.1.1 = e)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun p : D.HalfKey × Bool => p.1.1.1)]
      · apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_eq_sum_ones]
      · intro p hp
        have h1 : D.hkEnd sub p.1 p.2 = (v, x) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 : D.hkEndSide sub p.1 p.2 = false := (Finset.mem_filter.mp hp).2
        rw [D.hkEnd_spec, h2, if_neg Bool.false_ne_true] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h1⟩
    rw [hfib, Finset.sum_mul]
    apply Finset.sum_le_sum; intro e _
    have hle : (S_src.filter (fun p => p.1.1.1 = e)).card ≤ 2 * (D.width e x / u) := by
      calc (S_src.filter (fun p => p.1.1.1 = e)).card
          ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (D.width e x / u)).card := by
            refine Finset.card_le_card_of_injOn (fun p : D.HalfKey × Bool => (p.1.1.2.2.1, p.1.1.2.2.2)) ?_ ?_
            · intro p hp
              have h1 : D.hkEnd sub p.1 p.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              have h2 : D.hkEndSide sub p.1 p.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h3 : p.1.1.1 = e := (Finset.mem_filter.mp hp).2
              rw [D.hkEnd_spec, h2, if_neg Bool.false_ne_true] at h1
              have hx : p.1.1.2.1 = x := congrArg Prod.snd h1
              refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
              rw [← h3, ← hx]; exact p.1.2.2
            · intro p₁ h₁ p₂ h₂ hEq
              have he1 : p₁.1.1.1 = e := (Finset.mem_filter.mp h₁).2
              have he2 : p₂.1.1.1 = e := (Finset.mem_filter.mp h₂).2
              have hs1 : D.hkEndSide sub p₁.1 p₁.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
              have hs2 : D.hkEndSide sub p₂.1 p₂.2 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
              have ho1 : D.hkEnd sub p₁.1 p₁.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
              have ho2 : D.hkEnd sub p₂.1 p₂.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
              rw [D.hkEnd_spec, hs1, if_neg Bool.false_ne_true] at ho1
              rw [D.hkEnd_spec, hs2, if_neg Bool.false_ne_true] at ho2
              have hx1 : p₁.1.1.2.1 = x := congrArg Prod.snd ho1
              have hx2 : p₂.1.1.2.1 = x := congrArg Prod.snd ho2
              have hhk : p₁.1 = p₂.1 := Subtype.ext (Prod.ext (he1.trans he2.symm)
                (Prod.ext (hx1.trans hx2.symm) hEq))
              have hsb : D.hkEndSide sub p₁.1 p₁.2 = D.hkEndSide sub p₁.1 p₂.2 := by rw [hs1, hhk, hs2]
              exact Prod.ext hhk (hside_inj p₁.1 p₁.2 p₂.2 hsb)
        _ = 2 * (D.width e x / u) := by simp
    calc (S_src.filter (fun p => p.1.1.1 = e)).card * (b_gad * D.zUnit)
        ≤ 2 * (D.width e x / u) * (b_gad * D.zUnit) := Nat.mul_le_mul_right _ hle
      _ = (D.width e x / u) * (2 * (b_gad * D.zUnit)) := by ring
      _ = (D.width e x / u) * u := by rw [D.two_mul_bgad_zUnit]
      _ ≤ D.width e x := Nat.div_mul_le_self _ _
  · have hfib : S_dst.card =
        ∑ e ∈ Finset.univ.filter (fun e => D.dst e = v), (S_dst.filter (fun p => p.1.1.1 = e)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun p : D.HalfKey × Bool => p.1.1.1)]
      · apply Finset.sum_congr rfl; intro e _; rw [← Finset.card_eq_sum_ones]
      · intro p hp
        have h1 : D.hkEnd sub p.1 p.2 = (v, x) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 : D.hkEndSide sub p.1 p.2 = true := (Finset.mem_filter.mp hp).2
        rw [D.hkEnd_spec, h2, if_pos rfl] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h1⟩
    rw [hfib, Finset.sum_mul]
    apply Finset.sum_le_sum; intro e _
    have hle : (S_dst.filter (fun p => p.1.1.1 = e)).card ≤ 2 * (D.width e (xorVec x (D.shift e)) / u) := by
      calc (S_dst.filter (fun p => p.1.1.1 = e)).card
          ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (D.width e (xorVec x (D.shift e)) / u)).card := by
            refine Finset.card_le_card_of_injOn (fun p : D.HalfKey × Bool => (p.1.1.2.2.1, p.1.1.2.2.2)) ?_ ?_
            · intro p hp
              have h1 : D.hkEnd sub p.1 p.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              have h2 : D.hkEndSide sub p.1 p.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h3 : p.1.1.1 = e := (Finset.mem_filter.mp hp).2
              rw [D.hkEnd_spec, h2, if_pos rfl] at h1
              have hx : p.1.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec p.1.1.2.1 (D.shift p.1.1.1) = x := congrArg Prod.snd h1
                rw [h3] at hx0; rw [← hx0, xorVec_self_right]
              refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
              rw [← hx, ← h3]; exact p.1.2.2
            · intro p₁ h₁ p₂ h₂ hEq
              have he1 : p₁.1.1.1 = e := (Finset.mem_filter.mp h₁).2
              have he2 : p₂.1.1.1 = e := (Finset.mem_filter.mp h₂).2
              have hs1 : D.hkEndSide sub p₁.1 p₁.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
              have hs2 : D.hkEndSide sub p₂.1 p₂.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
              have ho1 : D.hkEnd sub p₁.1 p₁.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
              have ho2 : D.hkEnd sub p₂.1 p₂.2 = (v, x) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
              rw [D.hkEnd_spec, hs1, if_pos rfl] at ho1
              rw [D.hkEnd_spec, hs2, if_pos rfl] at ho2
              have hx1 : p₁.1.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec p₁.1.1.2.1 (D.shift p₁.1.1.1) = x := congrArg Prod.snd ho1
                rw [he1] at hx0; rw [← hx0, xorVec_self_right]
              have hx2 : p₂.1.1.2.1 = xorVec x (D.shift e) := by
                have hx0 : xorVec p₂.1.1.2.1 (D.shift p₂.1.1.1) = x := congrArg Prod.snd ho2
                rw [he2] at hx0; rw [← hx0, xorVec_self_right]
              have hhk : p₁.1 = p₂.1 := Subtype.ext (Prod.ext (he1.trans he2.symm)
                (Prod.ext (hx1.trans hx2.symm) hEq))
              have hsb : D.hkEndSide sub p₁.1 p₁.2 = D.hkEndSide sub p₁.1 p₂.2 := by rw [hs1, hhk, hs2]
              exact Prod.ext hhk (hside_inj p₁.1 p₁.2 p₂.2 hsb)
        _ = 2 * (D.width e (xorVec x (D.shift e)) / u) := by simp
    calc (S_dst.filter (fun p => p.1.1.1 = e)).card * (b_gad * D.zUnit)
        ≤ 2 * (D.width e (xorVec x (D.shift e)) / u) * (b_gad * D.zUnit) := Nat.mul_le_mul_right _ hle
      _ = (D.width e (xorVec x (D.shift e)) / u) * (2 * (b_gad * D.zUnit)) := by ring
      _ = (D.width e (xorVec x (D.shift e)) / u) * u := by rw [D.two_mul_bgad_zUnit]
      _ ≤ D.width e (xorVec x (D.shift e)) := Nat.div_mul_le_self _ _

private lemma cell_Hend_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    Fintype.card (D.CellHEnd sub b v' x') * (b_gad * D.zUnit) ≤ 2 * A_param * B ∧
    Fintype.card (D.CellHEnd sub b v' x') ≤ 8 * A_param * (B / u) := by
  have h1 : Fintype.card (D.CellHEnd sub b v' x') * (b_gad * D.zUnit) ≤ 2 * A_param * B := by
    have hcard : Fintype.card (D.CellHEnd sub b v' x') =
        ∑ q : Fin (D.cellNumIn sub b v' x'),
          (Finset.univ.filter (fun p : D.CellHEnd sub b v' x' =>
            (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub p.1.1 p.1.2, D.hkEnd_active sub p.1.1 p.1.2, p.2⟩ = q)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun p : D.CellHEnd sub b v' x' =>
            (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub p.1.1 p.1.2, D.hkEnd_active sub p.1.1 p.1.2, p.2⟩)
          (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro q _; rw [← Finset.card_eq_sum_ones]
    rw [hcard, Finset.sum_mul]
    calc (∑ q : Fin (D.cellNumIn sub b v' x'),
          (Finset.univ.filter (fun p : D.CellHEnd sub b v' x' =>
            (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub p.1.1 p.1.2, D.hkEnd_active sub p.1.1 p.1.2, p.2⟩ = q)).card *
          (b_gad * D.zUnit))
        ≤ ∑ q : Fin (D.cellNumIn sub b v' x'),
            (Finset.univ.filter (fun p : D.HalfKey × Bool =>
              D.hkEnd sub p.1 p.2 = D.cellInList sub b v' x' q)).card * (b_gad * D.zUnit) := by
          apply Finset.sum_le_sum; intro q _
          apply Nat.mul_le_mul_right
          refine Finset.card_le_card_of_injOn (fun p : D.CellHEnd sub b v' x' => p.1) ?_
            (fun _ _ _ _ h => Subtype.ext h)
          intro p hp
          have heq : (D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub p.1.1 p.1.2, D.hkEnd_active sub p.1.1 p.1.2, p.2⟩ = q :=
            (Finset.mem_filter.mp hp).2
          have h2 : D.hkEnd sub p.1.1 p.1.2 = D.cellInList sub b v' x' q := by
            have := congrArg (fun r => (D.cellInEquiv sub b v' x' r).1) heq
            simpa [cellInList] using this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      _ ≤ ∑ q : Fin (D.cellNumIn sub b v' x'),
            (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
             D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) :=
          Finset.sum_le_sum fun q _ => D.hkEnd_count_mul_bz_le sub _ _
      _ ≤ 2 * A_param * B := D.cell_Win_le G sub b v' x' hact
  have hBu : B ≤ 2 * (B / u) * u := by
    have h1 : 1 ≤ B / u := Nat.div_pos D.huB D.hu_pos
    have h2 : B = (B / u) * u + B % u := by rw [Nat.mul_comm, Nat.div_add_mod]
    have h3 : B % u < u := Nat.mod_lt B D.hu_pos
    nlinarith
  have h2 : Fintype.card (D.CellHEnd sub b v' x') ≤ 8 * A_param * (B / u) := by
    have hu2 : u = 2 * (b_gad * D.zUnit) := D.two_mul_bgad_zUnit.symm
    have hmul : Fintype.card (D.CellHEnd sub b v' x') * u ≤ 8 * A_param * (B / u) * u := by
      calc Fintype.card (D.CellHEnd sub b v' x') * u
          = Fintype.card (D.CellHEnd sub b v' x') * (2 * (b_gad * D.zUnit)) := congrArg (Fintype.card _ * ·) hu2
        _ = 2 * (Fintype.card (D.CellHEnd sub b v' x') * (b_gad * D.zUnit)) := by ring
        _ ≤ 2 * (2 * A_param * B) := Nat.mul_le_mul_left 2 h1
        _ ≤ 2 * (2 * A_param * (2 * (B / u) * u)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hBu)
        _ = 8 * A_param * (B / u) * u := by ring
    exact Nat.le_of_mul_le_mul_right hmul D.hu_pos
  exact ⟨h1, h2⟩

private lemma pairExtHK_inj (G : SRGreedy D) (sub : SubParam ϱ)
    {t1 t2 : D.PairIdx sub} {s1 s2 : Fin 4}
    (h : D.pairExtHK G sub t1 s1 = D.pairExtHK G sub t2 s2) : t1 = t2 ∧ s1 = s2 := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  fin_cases s1 <;> fin_cases s2 <;> dsimp only [pairExtHK] at h1 h2
  · exact ⟨D.pairE₁_inj G sub h1, rfl⟩
  · exact False.elim (Bool.noConfusion h2)
  · exact False.elim (D.pairE_disj G sub t1 t2 h1)
  · exact False.elim (Bool.noConfusion h2)
  · exact False.elim (Bool.noConfusion h2)
  · exact ⟨D.pairE₁_inj G sub h1, rfl⟩
  · exact False.elim (Bool.noConfusion h2)
  · exact False.elim (D.pairE_disj G sub t1 t2 h1)
  · exact False.elim (D.pairE_disj G sub t2 t1 h1.symm)
  · exact False.elim (Bool.noConfusion h2)
  · exact ⟨D.pairE₂_inj sub h1, rfl⟩
  · exact False.elim (Bool.noConfusion h2)
  · exact False.elim (Bool.noConfusion h2)
  · exact False.elim (D.pairE_disj G sub t2 t1 h1.symm)
  · exact False.elim (Bool.noConfusion h2)
  · exact ⟨D.pairE₂_inj sub h1, rfl⟩

private def auxKeyOf6 (tc : Bool) (s : Fin 6) : Bool × Bool × Bool :=
  match s.1 with
  | 0 => (false, false, false)
  | 1 => (false, true, false)
  | 2 => (true, false, false)
  | 3 => (true, true, false)
  | 4 => if tc then (true, true, true) else (false, true, true)
  | _ => if tc then (false, false, true) else (true, true, true)

private lemma auxKeyOf6_inj (tc : Bool) (s1 s2 : Fin 6)
    (h : auxKeyOf6 tc s1 = auxKeyOf6 tc s2) : s1 = s2 := by
  revert tc s1 s2 h; decide

private lemma hkEnd_cell_of_postDest (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) {v' : Fin (3 * 2 ^ ϱ * H)} {x' : Fin (μ - ϱ) → Bool}
    (hk : D.HalfKey) (isV : Bool)
    (hd : D.postDest G sub b (Sum.inl (D.hkEnd sub hk isV)) = (v', x')) :
    D.cellOfIn sub b (D.hkEnd sub hk isV).1 (D.hkEnd sub hk isV).2 = (v', x') := by
  dsimp only [postDest] at hd
  rwa [dif_neg (by rw [D.hkEnd_active sub hk isV]; exact Bool.false_ne_true)] at hd

private lemma cell_aux_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    D.cellNumAux G sub b v' x' ≤ 2 * Fintype.card (D.CellHEnd sub b v' x') ∧
    D.cellNumAux G sub b v' x' ≤ 100 * A_param * (B / u) ∧
    (∑ a : Fin (D.cellNumAux G sub b v' x'),
      siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2) ≤
      20 * A_param * B := by
  have haux_le : D.cellNumAux G sub b v' x' ≤ 2 * Fintype.card (D.CellHEnd sub b v' x') := by
    dsimp only [cellNumAux]
    have h2 : 2 * Fintype.card (D.CellHEnd sub b v' x') = Fintype.card (D.CellHEnd sub b v' x' × Bool) := by
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    rw [h2]
    let mapKey (t : D.PairIdx sub) (s : Fin 6) : (D.HalfKey × Bool) × Bool :=
      let k := auxKeyOf6 (D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1) s
      ((if k.1 then D.pairE₂ sub t else D.pairE₁ G sub t, k.2.1), k.2.2)
    have hmap_cell : ∀ (t : D.PairIdx sub) (s : Fin 6),
        D.cellOfIn sub b (D.hkEnd sub (mapKey t s).1.1 (mapKey t s).1.2).1
          (D.hkEnd sub (mapKey t s).1.1 (mapKey t s).1.2).2 = D.siteDest G sub b t s := by
      intro t s
      fin_cases s <;> dsimp only [mapKey, auxKeyOf6, siteDest]
      · rfl
      · rfl
      · rfl
      · rfl
      · by_cases hc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = true <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] <;> rfl
      · by_cases hc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = true <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] <;> rfl
    have hmap_inj : ∀ t1 s1 t2 s2, mapKey t1 s1 = mapKey t2 s2 → t1 = t2 ∧ s1 = s2 := by
      intro t1 s1 t2 s2 hEq
      set k1 := auxKeyOf6 (D.takeCol sub b t1.1.1 t1.1.2.1 t1.1.2.2.1 t1.1.2.2.2.1) s1
      set k2 := auxKeyOf6 (D.takeCol sub b t2.1.1 t2.1.2.1 t2.1.2.2.1 t2.1.2.2.2.1) s2
      have hhk : (if k1.1 then D.pairE₂ sub t1 else D.pairE₁ G sub t1) =
          (if k2.1 then D.pairE₂ sub t2 else D.pairE₁ G sub t2) := congrArg (fun p => p.1.1) hEq
      have hisV : k1.2.1 = k2.2.1 := congrArg (fun p => p.1.2) hEq
      have htag : k1.2.2 = k2.2.2 := (Prod.mk.inj hEq).2
      have htb : t1 = t2 ∧ k1.1 = k2.1 := by
        cases hb1 : k1.1 <;> cases hb2 : k2.1 <;> simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hhk
        · exact ⟨D.pairE₁_inj G sub hhk, rfl⟩
        · exact False.elim (D.pairE_disj G sub t1 t2 hhk)
        · exact False.elim (D.pairE_disj G sub t2 t1 hhk.symm)
        · exact ⟨D.pairE₂_inj sub hhk, rfl⟩
      rcases htb with ⟨rfl, hk1_eq⟩
      refine ⟨rfl, auxKeyOf6_inj _ s1 s2 (Prod.ext hk1_eq (Prod.ext hisV htag))⟩
    let φ : D.CellAuxType G sub b v' x' → D.CellHEnd sub b v' x' × Bool := fun ts =>
      (⟨(mapKey ts.1.1 ts.1.2).1, (hmap_cell ts.1.1 ts.1.2).trans ts.2⟩, (mapKey ts.1.1 ts.1.2).2)
    refine Fintype.card_le_of_injective φ ?_
    intro x1 x2 hEq
    have hm : mapKey x1.1.1 x1.1.2 = mapKey x2.1.1 x2.1.2 :=
      Prod.ext (congrArg (fun p => p.1.1) hEq) (Prod.mk.inj hEq).2
    have hp := hmap_inj x1.1.1 x1.1.2 x2.1.1 x2.1.2 hm
    exact Subtype.ext (Prod.ext hp.1 hp.2)
  have hH := D.cell_Hend_bounds G sub b v' x' hact
  have hH2 := hH.2
  refine ⟨haux_le, by linarith, ?_⟩
  calc (∑ a : Fin (D.cellNumAux G sub b v' x'),
        siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2)
      ≤ ∑ _a : Fin (D.cellNumAux G sub b v' x'), 5 * (b_gad * D.zUnit) :=
        Finset.sum_le_sum fun a _ => D.siteArity_le_five_bgad_z _ _
    _ = D.cellNumAux G sub b v' x' * (5 * (b_gad * D.zUnit)) := by simp
    _ ≤ (2 * Fintype.card (D.CellHEnd sub b v' x')) * (5 * (b_gad * D.zUnit)) := Nat.mul_le_mul_right _ haux_le
    _ = 10 * (Fintype.card (D.CellHEnd sub b v' x') * (b_gad * D.zUnit)) := by ring
    _ ≤ 10 * (2 * A_param * B) := Nat.mul_le_mul_left 10 hH.1
    _ = 20 * A_param * B := by ring

private def e8FirstTag : Fin 8 → Bool := ![false, false, true, false, false, true, true, false]

private lemma e8FirstTag_inj (a b : Fin 8)
    (h1 : (E_perm a).1 = (E_perm b).1) (h2 : e8FirstTag a = e8FirstTag b) : a = b := by
  revert a b h1 h2; decide

private def e8EndTag : Fin 8 → Bool → Fin 4 := fun e8 isV =>
  match e8.1, isV with
  | 0, false => 0 | 0, true => 0
  | 1, false => 0 | 1, true => 0
  | 2, false => 1 | 2, true => 0
  | 3, false => 1 | 3, true => 1
  | 4, false => 0 | 4, true => 1
  | 5, false => 1 | 5, true => 2
  | 6, false => 2 | 6, true => 3
  | _, false => 1 | _, true => 2

private lemma e8EndTag_inj (a b : Fin 8 × Bool)
    (h1 : (if a.2 then (E_perm a.1).2 else (E_perm a.1).1) = (if b.2 then (E_perm b.1).2 else (E_perm b.1).1))
    (h2 : e8EndTag a.1 a.2 = e8EndTag b.1 b.2) : a = b := by
  revert a b h1 h2; decide

private lemma cell_teth_att_sum_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    (∑ j ∈ Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
        match j.1.1 with | Sum.inl _ => true | _ => false),
      D.postW G sub b j.1.1) ≤ 2 * A_param * B := by
  set S := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
    match j.1.1 with | Sum.inl _ => true | _ => false)
  have h1 : (∑ j ∈ S, D.postW G sub b j.1.1) ≤
      ∑ q : Fin (D.cellNumIn sub b v' x'),
        (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
         D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) := by
    let T_rhs : Finset (Fin (D.cellNumIn sub b v' x') × (Fin E ⊕ Fin E)) :=
      Finset.univ.biUnion fun q =>
        ((Finset.univ.filter (fun e => D.src e = (D.cellInList sub b v' x' q).1)).image (fun e => (q, Sum.inl e))) ∪
        ((Finset.univ.filter (fun e => D.dst e = (D.cellInList sub b v' x' q).1)).image (fun e => (q, Sum.inr e)))
    let wRhs : Fin (D.cellNumIn sub b v' x') × (Fin E ⊕ Fin E) → ℕ := fun p =>
      let vx := D.cellInList sub b v' x' p.1
      match p.2 with
      | Sum.inl e => D.width e vx.2
      | Sum.inr e => D.width e (xorVec vx.2 (D.shift e))
    have hT : ∑ p ∈ T_rhs, wRhs p =
        ∑ q : Fin (D.cellNumIn sub b v' x'),
          (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
           D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) := by
      dsimp only [T_rhs, outWidth, inWidth]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_union]
        · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (congrArg Prod.snd h)),
              Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (congrArg Prod.snd h))]
        · rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          cases h
      · intro q1 _ q2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        have a1 : p.1 = q1 := by rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
        have a2 : p.1 = q2 := by rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
        exact hne (a1.symm.trans a2)
    rw [← hT, ← Finset.sum_attach S]
    have htk_of : ∀ j : { j // j ∈ S }, ∃ tk : D.TethKey, j.1.1 = (Sum.inl tk, true) := by
      intro j
      have hm := (Finset.mem_filter.mp j.2).2
      rcases hpe : j.1.1.1 with tk | _
      · refine ⟨tk, Prod.ext hpe ?_⟩
        cases his : j.1.1.2
        · exfalso
          have hd : D.postDest G sub b (D.postEnd G sub b (Sum.inl tk) false) = (v', x') := by
            have := j.1.2.2; rw [hpe, his] at this; exact this
          have hd2 : D.frozenPos_out sub ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩ = (v', x') := by
            dsimp only [postEnd, postU, postDest] at hd
            rw [if_neg Bool.false_ne_true] at hd; dsimp only at hd
            rwa [dif_pos (D.tethFrozen_isFrozen tk)] at hd
          have h1 := congrArg (fun p => D.isFrozen (originPos p.1)) hd2
          dsimp only [frozenPos_out] at h1
          rw [originPos_mkHostPos, D.tethFrozen_isFrozen tk, hact] at h1; exact Bool.noConfusion h1
        · rfl
      · rw [hpe] at hm; exact Bool.noConfusion hm
    have hc_of : ∀ j : { j // j ∈ S },
        D.cellOfIn sub b (D.tethActive (htk_of j).choose).1 (D.tethActive (htk_of j).choose).2 = (v', x') := by
      intro j
      have htk := (htk_of j).choose_spec
      have hd : D.postDest G sub b (D.postEnd G sub b (Sum.inl (htk_of j).choose) true) = (v', x') := by
        have := j.1.2.2; rw [congrArg Prod.fst htk, congrArg Prod.snd htk] at this; exact this
      have hd2 : D.postDest G sub b (Sum.inl (D.tethActive (htk_of j).choose)) = (v', x') := hd
      dsimp only [postDest] at hd2
      rwa [dif_neg (by rw [D.tethActive_isActive (htk_of j).choose]; exact Bool.false_ne_true)] at hd2
    let φ : { j // j ∈ S } → Fin (D.cellNumIn sub b v' x') × (Fin E ⊕ Fin E) := fun j =>
      let tk := (htk_of j).choose
      let q := (D.cellInEquiv sub b v' x').symm ⟨D.tethActive tk, D.tethActive_isActive tk, hc_of j⟩
      if D.isFrozen (D.src tk.1.1) then (q, Sum.inr tk.1.1) else (q, Sum.inl tk.1.1)
    refine finset_sum_le_of_injOn S.attach T_rhs (fun j => D.postW G sub b j.1.1.1) wRhs φ ?_ ?_ ?_
    · intro j _
      dsimp only [φ, T_rhs]
      set tk := (htk_of j).choose
      set q := (D.cellInEquiv sub b v' x').symm ⟨D.tethActive tk, D.tethActive_isActive tk, hc_of j⟩
      have hq_val : D.cellInList sub b v' x' q = D.tethActive tk := by
        dsimp only [cellInList, q]; rw [Equiv.apply_symm_apply]
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, ?_⟩
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · rw [if_pos hsf]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tk.1.1, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hq_val]; dsimp only [tethActive]; rw [if_pos hsf]
      · rw [if_neg hsf]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tk.1.1, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hq_val]; dsimp only [tethActive]; rw [if_neg hsf]
    · intro j1 _ j2 _ hφ
      dsimp only [φ] at hφ
      set tk1 := (htk_of j1).choose; set tk2 := (htk_of j2).choose
      have htk1 : j1.1.1 = (Sum.inl tk1, true) := (htk_of j1).choose_spec
      have htk2 : j2.1.1 = (Sum.inl tk2, true) := (htk_of j2).choose_spec
      have htk_eq : tk1 = tk2 := by
        by_cases h1 : D.isFrozen (D.src tk1.1.1) = true <;> by_cases h2 : D.isFrozen (D.src tk2.1.1) = true
        · rw [if_pos h1, if_pos h2] at hφ
          have hq := (Prod.mk.inj hφ).1
          have hvx : D.tethActive tk1 = D.tethActive tk2 := by
            have := congrArg (fun r => (D.cellInEquiv sub b v' x' r).1) hq; simpa using this
          have he : tk1.1.1 = tk2.1.1 := Sum.inr.inj (Prod.mk.inj hφ).2
          dsimp only [tethActive] at hvx; rw [if_pos h1, if_pos h2] at hvx
          have hx : tk1.1.2 = tk2.1.2 := by
            have hx0 : xorVec tk1.1.2 (D.shift tk1.1.1) = xorVec tk2.1.2 (D.shift tk2.1.1) := (Prod.mk.inj hvx).2
            rw [he] at hx0
            have := congrArg (fun z => xorVec z (D.shift tk2.1.1)) hx0
            rwa [xorVec_self_right, xorVec_self_right] at this
          exact Subtype.ext (Prod.ext he hx)
        · rw [if_pos h1, if_neg h2] at hφ; have hc := (Prod.mk.inj hφ).2; cases hc
        · rw [if_neg h1, if_pos h2] at hφ; have hc := (Prod.mk.inj hφ).2; cases hc
        · rw [if_neg h1, if_neg h2] at hφ
          have hq := (Prod.mk.inj hφ).1
          have hvx : D.tethActive tk1 = D.tethActive tk2 := by
            have := congrArg (fun r => (D.cellInEquiv sub b v' x' r).1) hq; simpa using this
          have he : tk1.1.1 = tk2.1.1 := Sum.inl.inj (Prod.mk.inj hφ).2
          dsimp only [tethActive] at hvx; rw [if_neg h1, if_neg h2] at hvx
          have hx : tk1.1.2 = tk2.1.2 := (Prod.mk.inj hvx).2
          exact Subtype.ext (Prod.ext he hx)
      apply Subtype.ext; apply Subtype.ext
      rw [htk1, htk2, htk_eq]
    · intro j _
      dsimp only [φ, wRhs]
      set tk := (htk_of j).choose; have htk := (htk_of j).choose_spec
      have hw : D.postW G sub b j.1.1.1 = D.width tk.1.1 tk.1.2 := by rw [congrArg Prod.fst htk]; rfl
      rw [hw]
      set q := (D.cellInEquiv sub b v' x').symm ⟨D.tethActive tk, D.tethActive_isActive tk, hc_of j⟩
      have hq_val : D.cellInList sub b v' x' q = D.tethActive tk := by
        dsimp only [cellInList, q]; rw [Equiv.apply_symm_apply]
      by_cases hsf : D.isFrozen (D.src tk.1.1) = true
      · rw [if_pos hsf]; dsimp only; rw [hq_val]; dsimp only [tethActive]; rw [if_pos hsf, xorVec_self_right]
      · rw [if_neg hsf]; dsimp only; rw [hq_val]; dsimp only [tethActive]; rw [if_neg hsf]
  exact le_trans h1 (D.cell_Win_le G sub b v' x' hact)

private lemma cell_sum_att_eq (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    (∑ j : D.CellAttType G sub b v' x', D.postW G sub b j.1.1) =
      (D.outWidth_out G sub b v' x' + D.inWidth_out G sub b v' x') +
      2 * (∑ ib : Fin (D.cellNumIntBundles G sub b v' x'), D.cellIntBundleWidth G sub b v' x' ib) := by
  let isOut (j : D.CellAttType G sub b v' x') : Prop :=
    D.postDest G sub b (D.postU G sub b j.1.1) ≠ D.postDest G sub b (D.postV G sub b j.1.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isOut]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter isOut) (fun j => j.1.2 = false)]
    rw [D.outWidth_out_eq_sum_atom, D.inWidth_out_eq_sum_atom]
    congr 1
    · refine Finset.sum_bij
        (fun j hj => (D.outerEquiv G sub b).symm ⟨j.1.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        have his : j.1.2 = false := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [atomSrc]; rw [Equiv.apply_symm_apply]
        have hd := j.2.2; dsimp only [postEnd] at hd; rw [his, if_neg Bool.false_ne_true] at hd; exact hd
      · intro j1 hj1 j2 hj2 hEq
        have hpe : j1.1.1 = j2.1.1 := by
          have := congrArg (fun a => (D.outerEquiv G sub b a).1) hEq; simpa using this
        exact Subtype.ext (Prod.ext hpe ((Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp hj2).2.symm))
      · intro a ha
        have hsrc : D.atomSrc G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
        let pe := (D.outerEquiv G sub b a).1
        have hne := (D.outerEquiv G sub b a).2
        refine ⟨⟨(pe, false), hact, hsrc⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩, ?_⟩
        simp [pe]
      · intro j _; dsimp only [atomWidth]; rw [Equiv.apply_symm_apply]
    · refine Finset.sum_bij
        (fun j hj => (D.outerEquiv G sub b).symm ⟨j.1.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        have his : j.1.2 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [atomDst]; rw [Equiv.apply_symm_apply]
        have hd := j.2.2; dsimp only [postEnd] at hd; rw [his, if_pos rfl] at hd; exact hd
      · intro j1 hj1 j2 hj2 hEq
        have hpe : j1.1.1 = j2.1.1 := by
          have := congrArg (fun a => (D.outerEquiv G sub b a).1) hEq; simpa using this
        have s1 : j1.1.2 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hj1).2
        have s2 : j2.1.2 = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hj2).2
        exact Subtype.ext (Prod.ext hpe (s1.trans s2.symm))
      · intro a ha
        have hdst : D.atomDst G sub b a = (v', x') := (Finset.mem_filter.mp ha).2
        let pe := (D.outerEquiv G sub b a).1
        have hne := (D.outerEquiv G sub b a).2
        refine ⟨⟨(pe, true), hact, hdst⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, by simp⟩, ?_⟩
        simp [pe]
      · intro j _; dsimp only [atomWidth]; rw [Equiv.apply_symm_apply]
  · have h2sum : 2 * (∑ ib : Fin (D.cellNumIntBundles G sub b v' x'), D.cellIntBundleWidth G sub b v' x' ib) =
        ∑ p : Fin (D.cellNumIntBundles G sub b v' x') × Bool, D.cellIntBundleWidth G sub b v' x' p.1 := by
      rw [Fintype.sum_prod_type, two_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ib _; simp [two_mul]
    rw [h2sum]
    refine Finset.sum_bij
      (fun j hj =>
        have heq : D.postDest G sub b (D.postU G sub b j.1.1) = D.postDest G sub b (D.postV G sub b j.1.1) :=
          Classical.not_not.mp (Finset.mem_filter.mp hj).2
        have hu : D.postDest G sub b (D.postU G sub b j.1.1) = (v', x') := by
          have hd := j.2.2; dsimp only [postEnd] at hd
          cases his : j.1.2 <;> simp only [his, Bool.false_eq_true, ↓reduceIte] at hd
          · exact hd
          · exact heq.trans hd
        ((D.cellIntEquiv G sub b v' x').symm ⟨j.1.1, hu, heq.symm.trans hu⟩, j.1.2))
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ hEq => by
        dsimp only at hEq
        have hpe : j1.1.1 = j2.1.1 := by
          have := congrArg (fun p => (D.cellIntEquiv G sub b v' x' p.1).1) hEq; simpa using this
        have hs : j1.1.2 = j2.1.2 := (Prod.mk.inj hEq).2
        exact Subtype.ext (Prod.ext hpe hs))
      ?_ (fun j _ => by dsimp only [cellIntBundleWidth]; rw [Equiv.apply_symm_apply])
    intro p _
    let pe := (D.cellIntEquiv G sub b v' x' p.1).1
    have hpe : D.postDest G sub b (D.postU G sub b pe) = (v', x') ∧
        D.postDest G sub b (D.postV G sub b pe) = (v', x') := (D.cellIntEquiv G sub b v' x' p.1).2
    have hd : D.postDest G sub b (D.postEnd G sub b pe p.2) = (v', x') := by
      dsimp only [postEnd]; cases p.2
      · rw [if_neg Bool.false_ne_true]; exact hpe.1
      · rw [if_pos rfl]; exact hpe.2
    refine ⟨⟨(pe, p.2), hact, hd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hne => hne (hpe.1.trans hpe.2.symm)⟩, ?_⟩
    dsimp only; refine Prod.ext ?_ rfl; simp [pe]

private lemma cell_hk_att_card_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) :
    (Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      match j.1.1, j.1.2 with
      | Sum.inr (Sum.inl _), _ => true
      | Sum.inr (Sum.inr (Sum.inl _)), false => true
      | _, _ => false)).card ≤ Fintype.card (D.CellHEnd sub b v' x') := by
  set S_h := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
    match j.1.1, j.1.2 with
    | Sum.inr (Sum.inl _), _ => true
    | Sum.inr (Sum.inr (Sum.inl _)), false => true
    | _, _ => false)
  let isH (pe : D.PostEdge G sub b) (isV : Bool) : Bool :=
    match pe, isV with
    | Sum.inr (Sum.inl _), _ => true
    | Sum.inr (Sum.inr (Sum.inl _)), false => true
    | _, _ => false
  let mapH : (pe : D.PostEdge G sub b) → (isV : Bool) →
      (D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x')) →
      (isH pe isV = true) → D.CellHEnd sub b v' x'
    | Sum.inr (Sum.inl hk), false, hd, _ => ⟨(hk.1, false), D.hkEnd_cell_of_postDest G sub b hk.1 false hd⟩
    | Sum.inr (Sum.inl hk), true, hd, _ => ⟨(hk.1, true), D.hkEnd_cell_of_postDest G sub b hk.1 true hd⟩
    | Sum.inr (Sum.inr (Sum.inl (t, s4))), false, hd, _ => ⟨D.pairExtHK G sub t s4, D.hkEnd_cell_of_postDest G sub b _ _ hd⟩
    | Sum.inl _, _, _, hm => False.elim (Bool.noConfusion hm)
    | Sum.inr (Sum.inr (Sum.inl _)), true, _, hm => False.elim (Bool.noConfusion hm)
    | Sum.inr (Sum.inr (Sum.inr _)), _, _, hm => False.elim (Bool.noConfusion hm)
  have hmem_isH : ∀ (pe : D.PostEdge G sub b) (isV : Bool),
      (match pe, isV with
       | Sum.inr (Sum.inl _), _ => true = true
       | Sum.inr (Sum.inr (Sum.inl _)), false => true = true
       | _, _ => false = true) → isH pe isV = true := by
    intro pe isV hm; rcases pe with _ | _ | _ | _ <;> cases isV <;> exact hm
  rw [← Finset.card_attach, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun j : { j // j ∈ S_h } => mapH j.1.1.1 j.1.1.2 j.1.2.2 (hmem_isH j.1.1.1 j.1.1.2 (Finset.mem_filter.mp j.2).2))
    (fun _ _ => Finset.mem_univ _) ?_
  intro j1 _ j2 _ hEq
  rcases j1 with ⟨⟨⟨pe1, isV1⟩, hact1, hd1⟩, hm1⟩
  rcases j2 with ⟨⟨⟨pe2, isV2⟩, hact2, hd2⟩, hm2⟩
  have h1 : isH pe1 isV1 = true := hmem_isH pe1 isV1 (Finset.mem_filter.mp hm1).2
  have h2 : isH pe2 isV2 = true := hmem_isH pe2 isV2 (Finset.mem_filter.mp hm2).2
  have hv : (mapH pe1 isV1 hd1 h1).1 = (mapH pe2 isV2 hd2 h2).1 := congrArg Subtype.val hEq
  cases pe1 with
  | inl _ => exact False.elim (Bool.noConfusion h1)
  | inr r1 => cases r1 with
    | inl hk1 => cases pe2 with
      | inl _ => exact False.elim (Bool.noConfusion h2)
      | inr r2 => cases r2 with
        | inl hk2 =>
            cases isV1 <;> cases isV2 <;> dsimp only [mapH] at hv
            · have := (Prod.mk.inj hv).1; exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext this)) rfl))
            · exact False.elim (Bool.noConfusion (Prod.mk.inj hv).2)
            · exact False.elim (Bool.noConfusion (Prod.mk.inj hv).2)
            · have := (Prod.mk.inj hv).1; exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext this)) rfl))
        | inr r2' => cases r2' with
          | inl ts2 =>
              cases isV2
              · exfalso; apply hk1.2
                rcases ts2 with ⟨t2, s2⟩
                cases isV1 <;> dsimp only [mapH] at hv <;>
                  exact ⟨t2, by rw [(Prod.mk.inj hv).1]; fin_cases s2 <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl]⟩
              · exact False.elim (Bool.noConfusion h2)
          | inr _ => exact False.elim (Bool.noConfusion h2)
    | inr r1' => cases r1' with
      | inl ts1 =>
          cases isV1
          · cases pe2 with
            | inl _ => exact False.elim (Bool.noConfusion h2)
            | inr r2 => cases r2 with
              | inl hk2 =>
                  exfalso; apply hk2.2
                  rcases ts1 with ⟨t1, s1⟩
                  cases isV2 <;> dsimp only [mapH] at hv <;>
                    exact ⟨t1, by rw [← (Prod.mk.inj hv).1]; fin_cases s1 <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl]⟩
              | inr r2' => cases r2' with
                | inl ts2 =>
                    cases isV2
                    · dsimp only [mapH] at hv
                      have hp := D.pairExtHK_inj G sub hv
                      have hts : ts1 = ts2 := Prod.ext hp.1 hp.2
                      subst hts; rfl
                    · exact False.elim (Bool.noConfusion h2)
                | inr _ => exact False.elim (Bool.noConfusion h2)
          · exact False.elim (Bool.noConfusion h1)
      | inr _ => exact False.elim (Bool.noConfusion h1)

private lemma cell_aux_att_sum_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    (∑ j ∈ Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
        (match j.1.1 with | Sum.inl _ => true | _ => false) = false ∧
        (match j.1.1, j.1.2 with
         | Sum.inr (Sum.inl _), _ => true
         | Sum.inr (Sum.inr (Sum.inl _)), false => true
         | _, _ => false) = false),
      D.postW G sub b j.1.1) ≤ 20 * A_param * B := by
  set S_a := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
    (match j.1.1 with | Sum.inl _ => true | _ => false) = false ∧
    (match j.1.1, j.1.2 with
     | Sum.inr (Sum.inl _), _ => true
     | Sum.inr (Sum.inr (Sum.inl _)), false => true
     | _, _ => false) = false)
  let T_a : Finset (Fin (D.cellNumAux G sub b v' x') × (Unit ⊕ Fin 8)) := Finset.univ
  let wA : Fin (D.cellNumAux G sub b v' x') × (Unit ⊕ Fin 8) → ℕ := fun p =>
    let γ := (D.cellAuxType G sub b v' x' p.1).1
    let s := (D.cellAuxType G sub b v' x' p.1).2
    match p.2 with
    | Sum.inl () => if s.1 < 4 then b_gad * D.zUnit else 0
    | Sum.inr e8 => D.siteEdgeLen γ s e8
  have hTa_sum : ∑ p ∈ T_a, wA p =
      ∑ a : Fin (D.cellNumAux G sub b v' x'),
        siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2 := by
    dsimp only [T_a]; rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_eight]
    dsimp only [wA, siteArityOf, siteEdgeLen]; omega
  let mapA : (pe : D.PostEdge G sub b) → (isV : Bool) →
      (D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x')) →
      ((match pe with | Sum.inl _ => true | _ => false) = false ∧
       (match pe, isV with
        | Sum.inr (Sum.inl _), _ => true
        | Sum.inr (Sum.inr (Sum.inl _)), false => true
        | _, _ => false) = false) → Fin (D.cellNumAux G sub b v' x') × (Unit ⊕ Fin 8)
    | Sum.inr (Sum.inr (Sum.inl (t, s4))), true, hd, _ =>
        ((D.cellAuxEquiv G sub b v' x').symm ⟨(t, ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩), hd⟩, Sum.inl ())
    | Sum.inr (Sum.inr (Sum.inr te)), false, hd, _ =>
        ((D.cellAuxEquiv G sub b v' x').symm ⟨(te.1.1, (E_perm te.1.2).1), hd⟩, Sum.inr te.1.2)
    | Sum.inr (Sum.inr (Sum.inr te)), true, hd, _ =>
        ((D.cellAuxEquiv G sub b v' x').symm ⟨(te.1.1, (E_perm te.1.2).2), hd⟩, Sum.inr te.1.2)
    | Sum.inl _, _, _, hm => False.elim (Bool.noConfusion hm.1)
    | Sum.inr (Sum.inl _), _, _, hm => False.elim (Bool.noConfusion hm.2)
    | Sum.inr (Sum.inr (Sum.inl _)), false, _, hm => False.elim (Bool.noConfusion hm.2)
  rw [← Finset.sum_attach S_a]
  have hle_Ta : (∑ j ∈ S_a.attach, D.postW G sub b j.1.1.1) ≤ ∑ p ∈ T_a, wA p := by
    refine finset_sum_le_of_injOn S_a.attach T_a (fun j => D.postW G sub b j.1.1.1) wA
      (fun j => mapA j.1.1.1 j.1.1.2 j.1.2.2 (Finset.mem_filter.mp j.2).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro j1 _ j2 _ hEq
      rcases j1 with ⟨⟨⟨pe1, isV1⟩, hact1, hd1⟩, hm1⟩
      rcases j2 with ⟨⟨⟨pe2, isV2⟩, hact2, hd2⟩, hm2⟩
      have h1 := (Finset.mem_filter.mp hm1).2; have h2 := (Finset.mem_filter.mp hm2).2
      have ha : (D.cellAuxEquiv G sub b v' x' (mapA pe1 isV1 hd1 h1).1).1 =
          (D.cellAuxEquiv G sub b v' x' (mapA pe2 isV2 hd2 h2).1).1 := congrArg (fun p => (D.cellAuxEquiv G sub b v' x' p.1).1) hEq
      have hb : (mapA pe1 isV1 hd1 h1).2 = (mapA pe2 isV2 hd2 h2).2 := congrArg Prod.snd hEq
      cases pe1 with
      | inl _ => exact False.elim (Bool.noConfusion h1.1)
      | inr r1 => cases r1 with
        | inl _ => exact False.elim (Bool.noConfusion h1.2)
        | inr r1' => cases r1' with
          | inl ts1 => cases isV1 with
            | false => exact False.elim (Bool.noConfusion h1.2)
            | true => cases pe2 with
              | inl _ => exact False.elim (Bool.noConfusion h2.1)
              | inr r2 => cases r2 with
                | inl _ => exact False.elim (Bool.noConfusion h2.2)
                | inr r2' => cases r2' with
                  | inl ts2 => cases isV2 with
                    | false => exact False.elim (Bool.noConfusion h2.2)
                    | true =>
                        dsimp only [mapA] at ha; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ha
                        have hs : ts1.2 = ts2.2 := Fin.ext (congrArg (Fin.val (n := 6)) (Prod.mk.inj ha).2)
                        have hts : ts1 = ts2 := Prod.ext (Prod.mk.inj ha).1 hs
                        subst hts; rfl
                  | inr te2 => cases isV2 <;> cases hb
          | inr te1 => cases pe2 with
            | inl _ => exact False.elim (Bool.noConfusion h2.1)
            | inr r2 => cases r2 with
              | inl _ => exact False.elim (Bool.noConfusion h2.2)
              | inr r2' => cases r2' with
                | inl ts2 => cases isV2 with
                  | false => exact False.elim (Bool.noConfusion h2.2)
                  | true => cases isV1 <;> cases hb
                | inr te2 =>
                    cases isV1 <;> cases isV2 <;> dsimp only [mapA] at ha hb <;>
                      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ha
                    · have hte : te1 = te2 := Subtype.ext (Prod.ext (Prod.mk.inj ha).1 (Sum.inr.inj hb))
                      subst hte; rfl
                    · have he8 : te1.1.2 = te2.1.2 := Sum.inr.inj hb
                      have hs := (Prod.mk.inj ha).2; rw [he8] at hs; exact False.elim (E_perm_ne te2.1.2 hs)
                    · have he8 : te1.1.2 = te2.1.2 := Sum.inr.inj hb
                      have hs := (Prod.mk.inj ha).2; rw [he8] at hs; exact False.elim (E_perm_ne te2.1.2 hs.symm)
                    · have hte : te1 = te2 := Subtype.ext (Prod.ext (Prod.mk.inj ha).1 (Sum.inr.inj hb))
                      subst hte; rfl
    · intro j _
      rcases j with ⟨⟨⟨pe, isV⟩, hactj, hdj⟩, hmj⟩
      have hm := (Finset.mem_filter.mp hmj).2
      cases pe with
      | inl _ => exact False.elim (Bool.noConfusion hm.1)
      | inr r => cases r with
        | inl _ => exact False.elim (Bool.noConfusion hm.2)
        | inr r' => cases r' with
          | inl ts => cases isV with
            | false => exact False.elim (Bool.noConfusion hm.2)
            | true =>
                dsimp only [mapA, wA, cellAuxType, postW]; rw [Equiv.apply_symm_apply]; simp [ts.2.2]
          | inr te => cases isV <;> (dsimp only [mapA, wA, cellAuxType, postW, siteEdgeLen]; rw [Equiv.apply_symm_apply]; simp)
  exact le_trans hle_Ta (by rw [hTa_sum]; exact (D.cell_aux_bounds G sub b v' x' hact).2.2)

private lemma cell_width_and_int_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) :
    D.outWidth_out G sub b v' x' + D.inWidth_out G sub b v' x' ≤ 100 * A_param * B ∧
    (∑ ib : Fin (D.cellNumIntBundles G sub b v' x'), D.cellIntBundleWidth G sub b v' x' ib) ≤ 100 * A_param * B ∧
    D.cellNumIntBundles G sub b v' x' ≤ 100 * A_param * (B / u) := by
  have hsum_att_eq := D.cell_sum_att_eq G sub b v' x' hact
  have hsum_att_le : (∑ j : D.CellAttType G sub b v' x', D.postW G sub b j.1.1) ≤ 24 * A_param * B := by
    let S_t := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      match j.1.1 with | Sum.inl _ => true | _ => false)
    let S_h := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      match j.1.1, j.1.2 with
      | Sum.inr (Sum.inl _), _ => true
      | Sum.inr (Sum.inr (Sum.inl _)), false => true
      | _, _ => false)
    let S_a := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      (match j.1.1 with | Sum.inl _ => true | _ => false) = false ∧
      (match j.1.1, j.1.2 with
       | Sum.inr (Sum.inl _), _ => true
       | Sum.inr (Sum.inr (Sum.inl _)), false => true
       | _, _ => false) = false)
    have hsplit : (∑ j : D.CellAttType G sub b v' x', D.postW G sub b j.1.1) =
        (∑ j ∈ S_t, D.postW G sub b j.1.1) + (∑ j ∈ S_h, D.postW G sub b j.1.1) + (∑ j ∈ S_a, D.postW G sub b j.1.1) := by
      have hdisj_ha : Disjoint S_h S_a := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2.2
        rcases j with ⟨⟨pe, isV⟩, _, _⟩
        rcases pe with _ | _ | _ | _ <;> cases isV
        · exact Bool.noConfusion a1
        · exact Bool.noConfusion a1
        · exact Bool.noConfusion a2
        · exact Bool.noConfusion a2
        · exact Bool.noConfusion a2
        · exact Bool.noConfusion a1
        · exact Bool.noConfusion a1
        · exact Bool.noConfusion a1
      have hdisj_t : Disjoint S_t (S_h ∪ S_a) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h
        · have a2 := (Finset.mem_filter.mp h).2
          rcases j with ⟨⟨pe, isV⟩, _, _⟩
          rcases pe with _ | _ | _ | _ <;> cases isV <;> first | exact Bool.noConfusion a1 | exact Bool.noConfusion a2
        · have a2 := (Finset.mem_filter.mp h).2.1
          rcases j with ⟨⟨pe, isV⟩, _, _⟩
          rcases pe with _ | _ | _ | _ <;> first | exact Bool.noConfusion a1 | exact Bool.noConfusion a2
      have hunion : Finset.univ = S_t ∪ (S_h ∪ S_a) := by
        ext j; simp only [S_t, S_h, S_a, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases j with ⟨⟨pe, isV⟩, _, _⟩
        rcases pe with _ | _ | _ | _
        · exact Or.inl trivial
        · exact Or.inr (Or.inl trivial)
        · cases isV
          · exact Or.inr (Or.inl trivial)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      calc (∑ j : D.CellAttType G sub b v' x', D.postW G sub b j.1.1)
          = ∑ j ∈ S_t ∪ (S_h ∪ S_a), D.postW G sub b j.1.1 := by rw [← hunion]
        _ = (∑ j ∈ S_t, _) + ((∑ j ∈ S_h, _) + ∑ j ∈ S_a, _) := by
            rw [Finset.sum_union hdisj_t, Finset.sum_union hdisj_ha]
        _ = _ := by ring
    have hSt_le : (∑ j ∈ S_t, D.postW G sub b j.1.1) ≤ 2 * A_param * B :=
      D.cell_teth_att_sum_le G sub b v' x' hact
    have hSh_le : (∑ j ∈ S_h, D.postW G sub b j.1.1) ≤ 2 * A_param * B := by
      have hW_eq : ∀ j ∈ S_h, D.postW G sub b j.1.1 = b_gad * D.zUnit := by
        intro j hj; have hm := (Finset.mem_filter.mp hj).2
        cases hpe : j.1.1 with
        | inl _ => rw [hpe] at hm; exact Bool.noConfusion hm
        | inr r => cases r with
          | inl _ => rfl
          | inr r2 => cases r2 with
            | inl _ => rfl
            | inr _ => rw [hpe] at hm; exact Bool.noConfusion hm
      calc (∑ j ∈ S_h, D.postW G sub b j.1.1)
          = ∑ _j ∈ S_h, (b_gad * D.zUnit) := Finset.sum_congr rfl hW_eq
        _ = S_h.card * (b_gad * D.zUnit) := by simp
        _ ≤ Fintype.card (D.CellHEnd sub b v' x') * (b_gad * D.zUnit) :=
            Nat.mul_le_mul_right _ (D.cell_hk_att_card_le G sub b v' x')
        _ ≤ 2 * A_param * B := (D.cell_Hend_bounds G sub b v' x' hact).1
    have hSa_le : (∑ j ∈ S_a, D.postW G sub b j.1.1) ≤ 20 * A_param * B :=
      D.cell_aux_att_sum_le G sub b v' x' hact
    linarith
  -- 3. Bound `cellNumIntBundles ≤ 7 * card CellHEnd ≤ 100 * A_param * (B / u)`
  have hint_card : D.cellNumIntBundles G sub b v' x' ≤ 7 * Fintype.card (D.CellHEnd sub b v' x') := by
    dsimp only [cellNumIntBundles]
    have hcard_rhs : 7 * Fintype.card (D.CellHEnd sub b v' x') ≥
        Fintype.card (D.CellHEnd sub b v' x' ⊕ (D.CellAuxType G sub b v' x' ⊕ (D.CellAuxType G sub b v' x' × Bool))) := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      have haux := (D.cell_aux_bounds G sub b v' x' hact).1
      dsimp only [cellNumAux] at haux; omega
    refine le_trans ?_ hcard_rhs
    refine Fintype.card_le_of_injective
      (fun p : D.CellIntType G sub b v' x' =>
        match hpe : p.1 with
        | Sum.inl tk => False.elim (D.postDest_teth_ne G sub b tk (by rw [← hpe]; exact p.2.1.trans p.2.2.symm))
        | Sum.inr (Sum.inl hk) =>
            Sum.inl ⟨(hk.1, false), by
              have hu := p.2.1; rw [hpe] at hu; dsimp only [postU, postDest] at hu
              change (if hf : D.isFrozen (D.hkEnd sub hk.1 false).1 = true then _ else D.cellOfIn sub b (D.hkEnd sub hk.1 false).1 (D.hkEnd sub hk.1 false).2) = _ at hu
              rw [dif_neg (by rw [D.hkEnd_active sub hk.1 false]; exact Bool.false_ne_true)] at hu
              exact hu⟩
        | Sum.inr (Sum.inr (Sum.inl (t, s4))) =>
            Sum.inr (Sum.inl ⟨(t, ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩), by
              have hv := p.2.2; rw [hpe] at hv; exact hv⟩)
        | Sum.inr (Sum.inr (Sum.inr te)) =>
            Sum.inr (Sum.inr (⟨(te.1.1, (E_perm te.1.2).1), by
              have hu := p.2.1; rw [hpe] at hu; exact hu⟩, e8FirstTag te.1.2))) ?_
    intro p1 p2 hEq
    rcases p1 with ⟨pe1, hu1, hv1⟩; rcases p2 with ⟨pe2, hu2, hv2⟩
    rcases pe1 with tk1 | hk1 | ⟨t1, s1⟩ | te1
    · exact False.elim (D.postDest_teth_ne G sub b tk1 (hu1.trans hv1.symm))
    · rcases pe2 with tk2 | hk2 | ⟨t2, s2⟩ | te2
      · exact False.elim (D.postDest_teth_ne G sub b tk2 (hu2.trans hv2.symm))
      · have hhk : hk1.1 = hk2.1 := congrArg (fun z : D.CellHEnd sub b v' x' => z.1.1) (Sum.inl.inj hEq)
        have hsub : hk1 = hk2 := Subtype.ext hhk
        subst hsub; rfl
      · cases hEq
      · cases hEq
    · rcases pe2 with tk2 | hk2 | ⟨t2, s2⟩ | te2
      · exact False.elim (D.postDest_teth_ne G sub b tk2 (hu2.trans hv2.symm))
      · cases hEq
      · have hts := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hEq))
        have ht : t1 = t2 := (Prod.mk.inj hts).1
        have hs : s1 = s2 := Fin.ext (congrArg (Fin.val (n := 6)) (Prod.mk.inj hts).2)
        subst ht; subst hs; rfl
      · cases (Sum.inr.inj hEq)
    · rcases pe2 with tk2 | hk2 | ⟨t2, s2⟩ | te2
      · exact False.elim (D.postDest_teth_ne G sub b tk2 (hu2.trans hv2.symm))
      · cases hEq
      · cases (Sum.inr.inj hEq)
      · have hp := Sum.inr.inj (Sum.inr.inj hEq)
        have hts := congrArg Subtype.val (Prod.mk.inj hp).1
        have he8 := e8FirstTag_inj te1.1.2 te2.1.2 (Prod.mk.inj hts).2 (Prod.mk.inj hp).2
        have hte : te1 = te2 := Subtype.ext (Prod.ext (Prod.mk.inj hts).1 he8)
        subst hte; rfl
  have hH := (D.cell_Hend_bounds G sub b v' x' hact).2
  have h24 : 24 * A_param * B ≤ 100 * A_param * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right A_param (by decide))
  refine ⟨by omega, by omega, by linarith⟩

private lemma cell_guard_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false)
    (hguard : ∀ e x, D.width e x = 0 ∨ u ≤ D.width e x) :
    D.cellNumIn sub b v' x' ≤ 100 * A_param * (B / u) ∧
    D.cellNumAtt G sub b v' x' ≤ 100 * A_param * (B / u) := by
  have hBu : B ≤ 2 * (B / u) * u := by
    have h1 : 1 ≤ B / u := Nat.div_pos D.huB D.hu_pos
    have h2 : B = (B / u) * u + B % u := by rw [Nat.mul_comm, Nat.div_add_mod]
    have h3 : B % u < u := Nat.mod_lt B D.hu_pos
    nlinarith
  have hBu_pos : 1 ≤ B / u := Nat.div_pos D.huB D.hu_pos
  have hA_pos : 1 ≤ A_param := D.hA_pos
  have hIn : D.cellNumIn sub b v' x' ≤ 4 * A_param * (B / u) := by
    by_cases hsl : 2 * 2 ^ ϱ ≤ v'.1 % (3 * 2 ^ ϱ)
    · have h1 := (D.cell_zeroAct_card_le_one G sub b v' x' hsl).1
      nlinarith
    · have hge_u : ∀ q : Fin (D.cellNumIn sub b v' x'),
          u ≤ D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
              D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 := by
        intro q
        set vx := D.cellInList sub b v' x' q
        have hq_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
        have hq_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
        have hnz : D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = false := by
          by_contra hz
          have hz' : D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = true := Bool.eq_true_of_not_eq_false hz
          have hc := hq_cell; dsimp only [cellOfIn] at hc; rw [hz', if_pos rfl] at hc
          have h1 := congrArg (fun p : Fin (3 * 2 ^ ϱ * H) × _ => p.1.1 % (3 * 2 ^ ϱ)) hc
          dsimp only [mkHostPos] at h1
          have hlt : 2 * 2 ^ ϱ + (D.αPerm sub.1 (D.iOf vx.2)).1 < 3 * 2 ^ ϱ := by
            have := (D.αPerm sub.1 (D.iOf vx.2)).2; omega
          rw [min_eq_left (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h1
          omega
        dsimp only [isZeroAct] at hnz; rw [hq_act, D.xOf_gOf_iOf] at hnz
        have hpos : 0 < D.outWidth vx.1 vx.2 + D.inWidth vx.1 vx.2 := by
          simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hnz; omega
        by_cases h1 : 0 < D.outWidth vx.1 vx.2
        · dsimp only [outWidth] at h1
          rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1) with ⟨e, he, hw⟩
          have hge : u ≤ D.width e vx.2 := (hguard e vx.2).resolve_left hw
          exact le_trans hge (le_trans (Finset.single_le_sum (f := fun e => D.width e vx.2) (fun _ _ => Nat.zero_le _) he) (Nat.le_add_right _ _))
        · have h2 : 0 < D.inWidth vx.1 vx.2 := by omega
          dsimp only [inWidth] at h2
          rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2)
            with ⟨e, he, hw⟩
          have hge : u ≤ D.width e (xorVec vx.2 (D.shift e)) := (hguard e _).resolve_left hw
          exact le_trans hge (le_trans (Finset.single_le_sum (f := fun e => D.width e (xorVec vx.2 (D.shift e))) (fun _ _ => Nat.zero_le _) he) (Nat.le_add_left _ _))
      have hmul : D.cellNumIn sub b v' x' * u ≤ 4 * A_param * (B / u) * u := by
        calc D.cellNumIn sub b v' x' * u
            = ∑ _q : Fin (D.cellNumIn sub b v' x'), u := by simp
          _ ≤ ∑ q : Fin (D.cellNumIn sub b v' x'),
                (D.outWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 +
                 D.inWidth (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2) :=
              Finset.sum_le_sum fun q _ => hge_u q
          _ ≤ 2 * A_param * B := D.cell_Win_le G sub b v' x' hact
          _ ≤ 2 * A_param * (2 * (B / u) * u) := Nat.mul_le_mul_left _ hBu
          _ = 4 * A_param * (B / u) * u := by ring
      exact Nat.le_of_mul_le_mul_right hmul D.hu_pos
  -- Count `cellNumAtt` by splitting into tether (≤ 4*A*(B/u)), half-key (≤ H_end), aux-ext (≤ aux), aux-int (≤ 4*aux)
  have hAtt : D.cellNumAtt G sub b v' x' ≤ 100 * A_param * (B / u) := by
    let S_t := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      match j.1.1 with | Sum.inl _ => true | _ => false)
    let S_rest := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
      match j.1.1 with | Sum.inl _ => false | _ => true)
    have hsplit : D.cellNumAtt G sub b v' x' = S_t.card + S_rest.card := by
      dsimp only [cellNumAtt]
      rw [← Finset.card_univ, ← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [S_t, S_rest, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        cases j.1.1 <;> simp
      · rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        cases h : j.1.1 <;> rw [h] at a1 a2 <;> simp at a1 a2
    have hSt_card : S_t.card ≤ 4 * A_param * (B / u) := by
      have hmul : S_t.card * u ≤ 4 * A_param * (B / u) * u := by
        calc S_t.card * u
            = ∑ _j ∈ S_t, u := by simp
          _ ≤ ∑ j ∈ S_t, D.postW G sub b j.1.1 := by
              apply Finset.sum_le_sum; intro j hj
              have hm := (Finset.mem_filter.mp hj).2
              cases hpe : j.1.1 with
              | inl tk =>
                  dsimp only [postW]; exact (hguard tk.1.1 tk.1.2).resolve_left (by have := tk.2.2; omega)
              | inr _ => rw [hpe] at hm; exact Bool.noConfusion hm
          _ ≤ 2 * A_param * B := D.cell_teth_att_sum_le G sub b v' x' hact
          _ ≤ 2 * A_param * (2 * (B / u) * u) := Nat.mul_le_mul_left _ hBu
          _ = 4 * A_param * (B / u) * u := by ring
      exact Nat.le_of_mul_le_mul_right hmul D.hu_pos
    have hSrest_card : S_rest.card ≤ Fintype.card (D.CellHEnd sub b v' x') + 5 * D.cellNumAux G sub b v' x' := by
      let S_h := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
        match j.1.1, j.1.2 with
        | Sum.inr (Sum.inl _), _ => true
        | Sum.inr (Sum.inr (Sum.inl _)), false => true
        | _, _ => false)
      let S_a := Finset.univ.filter (fun j : D.CellAttType G sub b v' x' =>
        (match j.1.1 with | Sum.inl _ => true | _ => false) = false ∧
        (match j.1.1, j.1.2 with
         | Sum.inr (Sum.inl _), _ => true
         | Sum.inr (Sum.inr (Sum.inl _)), false => true
         | _, _ => false) = false)
      have hsub_rest : S_rest ⊆ S_h ∪ S_a := by
        intro j hj; have hm := (Finset.mem_filter.mp hj).2
        cases hpe : j.1.1 with
        | inl _ => rw [hpe] at hm; exact Bool.noConfusion hm
        | inr r => cases r with
          | inl _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpe]⟩)
          | inr r' => cases r' with
            | inl _ => cases his : j.1.2 with
              | false => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpe, his]⟩)
              | true => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpe], by rw [hpe, his]⟩)
            | inr _ => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpe], by rw [hpe]⟩)
      have hSa_card : S_a.card ≤ 5 * D.cellNumAux G sub b v' x' := by
        have hcard_rhs : 5 * D.cellNumAux G sub b v' x' =
            Fintype.card (D.CellAuxType G sub b v' x' ⊕ (D.CellAuxType G sub b v' x' × Fin 4)) := by
          rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; dsimp only [cellNumAux]; ring
        rw [hcard_rhs, ← Finset.card_attach, ← Finset.card_univ]
        let mapA2 : (pe : D.PostEdge G sub b) → (isV : Bool) →
            (D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x')) →
            ((match pe with | Sum.inl _ => true | _ => false) = false ∧
             (match pe, isV with
              | Sum.inr (Sum.inl _), _ => true
              | Sum.inr (Sum.inr (Sum.inl _)), false => true
              | _, _ => false) = false) →
            D.CellAuxType G sub b v' x' ⊕ (D.CellAuxType G sub b v' x' × Fin 4)
          | Sum.inr (Sum.inr (Sum.inl (t, s4))), true, hd, _ =>
              Sum.inl ⟨(t, ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩), hd⟩
          | Sum.inr (Sum.inr (Sum.inr te)), false, hd, _ =>
              Sum.inr (⟨(te.1.1, (E_perm te.1.2).1), hd⟩, e8EndTag te.1.2 false)
          | Sum.inr (Sum.inr (Sum.inr te)), true, hd, _ =>
              Sum.inr (⟨(te.1.1, (E_perm te.1.2).2), hd⟩, e8EndTag te.1.2 true)
          | Sum.inl _, _, _, hm => False.elim (Bool.noConfusion hm.1)
          | Sum.inr (Sum.inl _), _, _, hm => False.elim (Bool.noConfusion hm.2)
          | Sum.inr (Sum.inr (Sum.inl _)), false, _, hm => False.elim (Bool.noConfusion hm.2)
        refine Finset.card_le_card_of_injOn
          (fun j : { j // j ∈ S_a } => mapA2 j.1.1.1 j.1.1.2 j.1.2.2 (Finset.mem_filter.mp j.2).2)
          (fun _ _ => Finset.mem_univ _) ?_
        intro j1 _ j2 _ hEq
        rcases j1 with ⟨⟨⟨pe1, isV1⟩, hact1, hd1⟩, hm1⟩
        rcases j2 with ⟨⟨⟨pe2, isV2⟩, hact2, hd2⟩, hm2⟩
        have h1 := (Finset.mem_filter.mp hm1).2; have h2 := (Finset.mem_filter.mp hm2).2
        cases pe1 with
        | inl _ => exact False.elim (Bool.noConfusion h1.1)
        | inr r1 => cases r1 with
          | inl _ => exact False.elim (Bool.noConfusion h1.2)
          | inr r1' => cases r1' with
            | inl ts1 => cases isV1 with
              | false => exact False.elim (Bool.noConfusion h1.2)
              | true => cases pe2 with
                | inl _ => exact False.elim (Bool.noConfusion h2.1)
                | inr r2 => cases r2 with
                  | inl _ => exact False.elim (Bool.noConfusion h2.2)
                  | inr r2' => cases r2' with
                    | inl ts2 => cases isV2 with
                      | false => exact False.elim (Bool.noConfusion h2.2)
                      | true =>
                          have ha := congrArg Subtype.val (Sum.inl.inj hEq)
                          have hs : ts1.2 = ts2.2 := Fin.ext (congrArg (Fin.val (n := 6)) (Prod.mk.inj ha).2)
                          have hts : ts1 = ts2 := Prod.ext (Prod.mk.inj ha).1 hs
                          subst hts; rfl
                    | inr _ => cases isV2 <;> cases hEq
            | inr te1 => cases pe2 with
              | inl _ => exact False.elim (Bool.noConfusion h2.1)
              | inr r2 => cases r2 with
                | inl _ => exact False.elim (Bool.noConfusion h2.2)
                | inr r2' => cases r2' with
                  | inl _ => cases isV2 with
                    | false => exact False.elim (Bool.noConfusion h2.2)
                    | true => cases isV1 <;> cases hEq
                  | inr te2 =>
                      cases isV1 <;> cases isV2 <;>
                        (have hp := Sum.inr.inj hEq; have hts := congrArg Subtype.val (Prod.mk.inj hp).1)
                      · have he8 := e8EndTag_inj (te1.1.2, false) (te2.1.2, false) (Prod.mk.inj hts).2 (Prod.mk.inj hp).2
                        have hte : te1 = te2 := Subtype.ext (Prod.ext (Prod.mk.inj hts).1 (Prod.mk.inj he8).1)
                        subst hte; rfl
                      · have he8 := e8EndTag_inj (te1.1.2, false) (te2.1.2, true) (Prod.mk.inj hts).2 (Prod.mk.inj hp).2
                        exact False.elim (Bool.noConfusion (Prod.mk.inj he8).2)
                      · have he8 := e8EndTag_inj (te1.1.2, true) (te2.1.2, false) (Prod.mk.inj hts).2 (Prod.mk.inj hp).2
                        exact False.elim (Bool.noConfusion (Prod.mk.inj he8).2)
                      · have he8 := e8EndTag_inj (te1.1.2, true) (te2.1.2, true) (Prod.mk.inj hts).2 (Prod.mk.inj hp).2
                        have hte : te1 = te2 := Subtype.ext (Prod.ext (Prod.mk.inj hts).1 (Prod.mk.inj he8).1)
                        subst hte; rfl
      have hSh_card : S_h.card ≤ Fintype.card (D.CellHEnd sub b v' x') := D.cell_hk_att_card_le G sub b v' x'
      exact le_trans (Finset.card_le_card hsub_rest) (le_trans (Finset.card_union_le S_h S_a) (add_le_add hSh_card hSa_card))
    have hH := (D.cell_Hend_bounds G sub b v' x' hact).2
    have haux := (D.cell_aux_bounds G sub b v' x' hact).1
    linarith
  exact ⟨by linarith, hAtt⟩

private lemma hkStartBit_le_B (hk : D.HalfKey) : D.hkStartBit hk ≤ B := by
  have h1 := D.hkStartBit_add_le hk
  have hact := hk.2.1; dsimp only [isActEdge] at hact
  have hsf : D.isFrozen (D.src hk.1.1) = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact; exact hact.1
  have hw_le : D.width hk.1.1 hk.1.2.1 ≤ D.outWidth (D.src hk.1.1) hk.1.2.1 :=
    Finset.single_le_sum (s := Finset.univ.filter (fun e => D.src e = D.src hk.1.1))
      (f := fun e => D.width e hk.1.2.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hload1 := D.hload_ge (D.src hk.1.1) hk.1.2.1 hsf
  have hload2 := D.hload_le (D.src hk.1.1) hk.1.2.1
  have hS := D.hS
  have hle_B : D.outWidth (D.src hk.1.1) hk.1.2.1 + D.inWidth (D.src hk.1.1) hk.1.2.1 ≤ B :=
    Nat.le_of_mul_le_mul_left (le_trans hload1 hload2) (by omega)
  omega

private lemma cellAtt_field_bounds (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (j : Fin (D.cellNumAtt G sub b v' x')) :
    D.cellAtt G sub b v' x' j 0 ≤ 1 ∧
    (D.cellAtt G sub b v' x' j 0 = 0 →
      D.cellAtt G sub b v' x' j 1 < D.cellNumIn sub b v' x' ∧
      D.cellAtt G sub b v' x' j 2 < E ∧ D.cellAtt G sub b v' x' j 3 ≤ 1) ∧
    (D.cellAtt G sub b v' x' j 0 = 1 →
      D.cellAtt G sub b v' x' j 1 < D.cellNumAux G sub b v' x') ∧
    D.cellAtt G sub b v' x' j 4 ≤ 5 * B ∧
    D.cellAtt G sub b v' x' j 5 ≤ 1 ∧
    (D.cellAtt G sub b v' x' j 5 = 0 →
      D.cellAtt G sub b v' x' j 6 < D.cellNumIntBundles G sub b v' x') ∧
    (D.cellAtt G sub b v' x' j 5 = 1 →
      D.cellAtt G sub b v' x' j 6 < D.numAtomOuter G sub b) := by
  rcases hze : D.cellAttEquiv G sub b v' x' j with ⟨⟨pe, isV⟩, hact, hdest⟩
  have hsp := D.cellAtt_eq_of_equiv G sub b v' x' j pe isV hact hdest hze
  rw [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2]
  have hleft :
      (D.cellAttLeft G sub b v' x' pe isV hdest).1 ≤ 1 ∧
      ((D.cellAttLeft G sub b v' x' pe isV hdest).1 = 0 →
        (D.cellAttLeft G sub b v' x' pe isV hdest).2.1 < D.cellNumIn sub b v' x' ∧
        (D.cellAttLeft G sub b v' x' pe isV hdest).2.2.1 < E ∧
        (D.cellAttLeft G sub b v' x' pe isV hdest).2.2.2.1 ≤ 1) ∧
      ((D.cellAttLeft G sub b v' x' pe isV hdest).1 = 1 →
        (D.cellAttLeft G sub b v' x' pe isV hdest).2.1 < D.cellNumAux G sub b v' x') ∧
      (D.cellAttLeft G sub b v' x' pe isV hdest).2.2.2.2 ≤ 5 * B := by
    rcases pe with tk | hk | ⟨t, s4⟩ | te <;> cases isV
    · exfalso
      have hd2 : D.frozenPos_out sub ⟨D.tethFrozen tk, D.tethFrozen_isFrozen tk⟩ = (v', x') := by
        dsimp only [postEnd, postU, postDest] at hdest
        rw [if_neg Bool.false_ne_true] at hdest; dsimp only at hdest
        rwa [dif_pos (D.tethFrozen_isFrozen tk)] at hdest
      have h1 := congrArg (fun p => D.isFrozen (originPos p.1)) hd2
      dsimp only [frozenPos_out] at h1
      rw [originPos_mkHostPos, D.tethFrozen_isFrozen tk, hact] at h1; exact Bool.noConfusion h1
    · refine ⟨by simp [cellAttLeft], fun _ => ⟨Fin.is_lt _, tk.1.1.2, by dsimp only [cellAttLeft]; split_ifs <;> omega⟩,
        fun h => by simp [cellAttLeft] at h, by simp [cellAttLeft]⟩
    · refine ⟨by simp [cellAttLeft], fun _ => ⟨Fin.is_lt _, hk.1.1.1.2, by dsimp only [cellAttLeft]; split_ifs <;> omega⟩,
        fun h => by simp [cellAttLeft] at h, by dsimp only [cellAttLeft]; have := D.hkStartBit_le_B hk.1; omega⟩
    · refine ⟨by simp [cellAttLeft], fun _ => ⟨Fin.is_lt _, hk.1.1.1.2, by dsimp only [cellAttLeft]; split_ifs <;> omega⟩,
        fun h => by simp [cellAttLeft] at h, by dsimp only [cellAttLeft]; have := D.hkStartBit_le_B hk.1; omega⟩
    · refine ⟨by simp [cellAttLeft], fun _ => ⟨Fin.is_lt _, (D.pairExtHK G sub t s4).1.1.1.2, by dsimp only [cellAttLeft]; split_ifs <;> omega⟩,
        fun h => by simp [cellAttLeft] at h, by dsimp only [cellAttLeft]; have := D.hkStartBit_le_B (D.pairExtHK G sub t s4).1; omega⟩
    · refine ⟨by simp [cellAttLeft], fun h => by simp [cellAttLeft] at h,
        fun _ => Fin.is_lt _, by simp [cellAttLeft]⟩
    · refine ⟨by simp [cellAttLeft], fun h => by simp [cellAttLeft] at h, fun _ => Fin.is_lt _, ?_⟩
      dsimp only [cellAttLeft]
      exact le_trans (le_trans (Nat.le_add_right _ _) (D.siteEdgeOff_add_le _ _ _)) (D.siteArity_le_five_B _ _)
    · refine ⟨by simp [cellAttLeft], fun h => by simp [cellAttLeft] at h, fun _ => Fin.is_lt _, ?_⟩
      dsimp only [cellAttLeft]
      exact le_trans (le_trans (Nat.le_add_right _ _) (D.siteEdgeOff_add_le _ _ _)) (D.siteArity_le_five_B _ _)
  refine ⟨hleft.1, hleft.2.1, hleft.2.2.1, hleft.2.2.2, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · intro h5
    have hne : ¬(D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) := by
      intro h; rw [decide_eq_true h, if_pos rfl] at h5; omega
    rw [dif_neg hne]; exact Fin.is_lt _
  · intro h5
    have hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe) := by
      intro h; have h' : ¬(D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)) := not_not.mpr h
      rw [decide_eq_false h', if_neg Bool.false_ne_true] at h5; omega
    rw [dif_pos hne]; exact Fin.is_lt _

private lemma wireOfPostEdge_att_match (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (pe : D.PostEdge G sub b) (isV : Bool)
    (hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false)
    (hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x'))
    (off : Fin (D.postW G sub b pe)) (baseBit bitVal : ℕ)
    (hbit : bitVal = baseBit + off.1)
    (j : Fin (D.cellNumAtt G sub b v' x'))
    (hj_eq : D.cellAttEquiv G sub b v' x' j = ⟨(pe, isV), hact, hdest⟩)
    (h4 : D.cellAtt G sub b v' x' j 4 = baseBit) :
    match D.wireOfPostEdge G sub b v' x' pe isV hdest off with
    | Sum.inl ⟨ib, off'⟩ =>
        D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1 ∧
        bitVal = D.cellAtt G sub b v' x' j 4 + off'.1
    | Sum.inr op =>
        ∃ (ao : Fin (D.numAtomOuter G sub b)) (off' : Fin (D.atomWidth G sub b ao)),
          D.cellAtt G sub b v' x' j 5 = 1 ∧ D.cellAtt G sub b v' x' j 6 = ao.1 ∧
          bitVal = D.cellAtt G sub b v' x' j 4 + off'.1 ∧
          match op with
          | Sum.inl ⟨e', _, bit'⟩ =>
              e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off'.1
          | Sum.inr ⟨e', _, bit'⟩ =>
              e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off'.1 := by
  have hsp := D.cellAtt_eq_of_equiv G sub b v' x' j pe isV hact hdest hj_eq
  dsimp only [wireOfPostEdge]
  by_cases hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)
  · rw [dif_pos hne]
    let ao : Fin (D.numAtomOuter G sub b) := (D.outerEquiv G sub b).symm ⟨pe, hne⟩
    have hw_eq : D.atomWidth G sub b ao = D.postW G sub b pe := by
      dsimp only [atomWidth, ao]; rw [Equiv.apply_symm_apply]
    have h5 : D.cellAtt G sub b v' x' j 5 = 1 := by rw [hsp.2.2.2.2.2.1, decide_eq_true hne, if_pos rfl]
    have h6 : D.cellAtt G sub b v' x' j 6 = ao.1 := by rw [hsp.2.2.2.2.2.2, dif_pos hne]
    by_cases his : isV = true
    · rw [dif_pos his]; exact ⟨ao, off.cast hw_eq.symm, h5, h6, h4.symm ▸ hbit, rfl, rfl⟩
    · rw [dif_neg his]; exact ⟨ao, off.cast hw_eq.symm, h5, h6, h4.symm ▸ hbit, rfl, rfl⟩
  · rw [dif_neg hne]
    have h5 : D.cellAtt G sub b v' x' j 5 = 0 := by rw [hsp.2.2.2.2.2.1, decide_eq_false hne, if_neg Bool.false_ne_true]
    exact ⟨h5, by rw [hsp.2.2.2.2.2.2, dif_neg hne], h4.symm ▸ hbit⟩

private lemma activePortPostEdge_att_left (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (q : Fin (D.cellNumIn sub b v' x')) (e : Fin E) (isDst : Bool)
    (he : if isDst then D.dst e = (D.cellInList sub b v' x' q).1 else D.src e = (D.cellInList sub b v' x' q).1)
    (bit : Fin (D.width e (if isDst then xorVec (D.cellInList sub b v' x' q).2 (D.shift e) else (D.cellInList sub b v' x' q).2))) :
    let vx := D.cellInList sub b v' x' q
    let res := D.activePortPostEdge G sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1 e isDst he bit
    have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
      rw [res.2.2.1]; dsimp only [postDest, vx, cellInList]
      rw [dif_neg (by rw [(D.cellInEquiv sub b v' x' q).2.1]; exact Bool.false_ne_true)]
      exact (D.cellInEquiv sub b v' x' q).2.2
    have hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false := by
      have h1 := D.cellOfIn_active sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1
      have h2 : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
      rwa [h2] at h1
    let j := (D.cellAttEquiv G sub b v' x').symm ⟨(res.1, res.2.1), hact, hdest⟩
    D.cellAtt G sub b v' x' j 0 = 0 ∧ D.cellAtt G sub b v' x' j 1 = q.1 ∧
    D.cellAtt G sub b v' x' j 2 = e.1 ∧ D.cellAtt G sub b v' x' j 3 = (if isDst then 1 else 0) ∧
    D.cellAtt G sub b v' x' j 4 ≤ bit.1 ∧
    bit.1 = D.cellAtt G sub b v' x' j 4 + res.2.2.2.1 := by
  intro vx res hdest hact j
  have hvx_act : D.isFrozen vx.1 = false := (D.cellInEquiv sub b v' x' q).2.1
  have hvx_cell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
  have hsp := D.cellAtt_eq_of_equiv G sub b v' x' j res.1 res.2.1 hact hdest (Equiv.apply_symm_apply _ _)
  rw [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1]
  have hq_symm : ∀ h1 h2, ((D.cellInEquiv sub b v' x').symm ⟨vx, h1, h2⟩).1 = q.1 := by
    intro h1 h2; congr 1; apply (D.cellInEquiv sub b v' x').injective; rw [Equiv.apply_symm_apply]; rfl
  have hres_eq : ∀ (r : Σ' (pe : D.PostEdge G sub b) (isV : Bool)
        (_ : D.postEnd G sub b pe isV = Sum.inl vx), Fin (D.postW G sub b pe))
      (hd : D.postDest G sub b (D.postEnd G sub b r.1 r.2.1) = (v', x'))
      (pe : D.PostEdge G sub b) (isV : Bool) (hpe : D.postEnd G sub b pe isV = Sum.inl vx)
      (off : Fin (D.postW G sub b pe)),
      r = ⟨pe, isV, hpe, off⟩ →
      ∀ (f : ℕ × ℕ × ℕ × ℕ × ℕ),
      (∀ hd', D.cellAttLeft G sub b v' x' pe isV hd' = f) →
      D.cellAttLeft G sub b v' x' r.1 r.2.1 hd = f ∧ r.2.2.2.1 = off.1 := by
    intro r hd pe isV hpe off hEq f hf
    subst hEq
    exact ⟨hf hd, rfl⟩
  by_cases ht : D.isTether e = true
  · let xE := if isDst then xorVec vx.2 (D.shift e) else vx.2
    have hw_pos : 0 < D.width e xE := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
    let tk : D.TethKey := ⟨(e, xE), ht, hw_pos⟩
    have hact_tk : D.tethActive tk = vx := by
      dsimp only [tethActive, tk, xE]
      cases isDst
      · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [he, hvx_act]; rfl
      · simp only [↓reduceIte] at he ⊢
        have hsf : D.isFrozen (D.src e) = true := by
          dsimp only [isTether] at ht; rw [he, hvx_act] at ht
          cases hs : D.isFrozen (D.src e) <;> simp [hs] at ht ⊢
        rw [hsf, if_pos rfl, he, xorVec_self_right]
    have hsf_eq : D.isFrozen (D.src e) = isDst := by
      cases isDst
      · simp only [Bool.false_eq_true, ↓reduceIte] at he; rw [he, hvx_act]
      · simp only [↓reduceIte] at he; dsimp only [isTether] at ht; rw [he, hvx_act] at ht
        cases hs : D.isFrozen (D.src e) <;> simp [hs] at ht ⊢
    have hreq : res = ⟨Sum.inl tk, true, by dsimp only [postEnd, postV]; rw [if_pos rfl, hact_tk], bit⟩ := by
      dsimp only [res, activePortPostEdge]; rw [dif_pos ht]
    have hpair := hres_eq res hdest _ _ _ _ hreq (0, q.1, e.1, if isDst then 1 else 0, 0) (fun hd' => by
      dsimp only [cellAttLeft]
      have hq1 : ((D.cellInEquiv sub b v' x').symm ⟨D.tethActive tk, D.tethActive_isActive tk, by rw [hact_tk]; exact hvx_cell⟩).1 = q.1 := by
        have hsub : (⟨D.tethActive tk, D.tethActive_isActive tk, by rw [hact_tk]; exact hvx_cell⟩ : D.CellInType sub b v' x') =
            ⟨vx, hvx_act, hvx_cell⟩ := Subtype.ext hact_tk
        rw [hsub]; exact hq_symm hvx_act hvx_cell
      rw [hq1, hsf_eq])
    rw [hpair.1, hpair.2]; exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, (zero_add _).symm⟩
  · have hact_e : D.isActEdge e = true := by
      have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
      cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
    let xE := if isDst then xorVec vx.2 (D.shift e) else vx.2
    let bz := b_gad * D.zUnit
    have hbz_pos : 0 < bz := D.bgad_zUnit_pos
    let kCnt := D.width e xE / u
    have hw_eq : D.width e xE = 2 * kCnt * bz := by
      have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact_e)
      have h2 := D.two_mul_bgad_zUnit
      calc D.width e xE = kCnt * u := h1.symm
        _ = kCnt * (2 * bz) := by rw [← h2]
        _ = 2 * kCnt * bz := by ring
    let qBit := bit.1 / bz; let rBit := bit.1 % bz
    have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
    have hr_lt : rBit < bz := Nat.mod_lt _ hbz_pos
    let side : Bool := decide (kCnt ≤ qBit)
    let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
    have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
    let hk : D.HalfKey := ⟨(e, xE, side, idx), hact_e, hidx_lt⟩
    let isV : Bool := xor isDst (xor (D.hkOwnerThick sub hk) side)
    have hside_eq : D.hkEndSide sub hk isV = isDst := by
      dsimp only [hkEndSide, isV, hk]
      generalize D.hkOwnerThick sub ⟨(e, xE, side, idx), hact_e, hidx_lt⟩ = th
      cases isDst <;> cases th <;> cases side <;> rfl
    have hend_eq : D.hkEnd sub hk isV = vx := by
      rw [D.hkEnd_spec, hside_eq]; dsimp only [hk, xE]
      cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
      · exact Prod.ext he rfl
      · rw [xorVec_self_right]; exact Prod.ext he rfl
    have hstart : D.hkStartBit hk = qBit * bz := by
      dsimp only [hkStartBit, hk, side, idx, kCnt, bz]
      by_cases hle : D.width e xE / u ≤ qBit
      · rw [decide_eq_true hle, if_pos rfl, if_pos hle]; congr 1; omega
      · rw [decide_eq_false hle, if_neg Bool.false_ne_true, if_neg hle]
    have hbit_eq : bit.1 = D.hkStartBit hk + rBit := by
      rw [hstart]; dsimp only [qBit, rBit]; rw [Nat.mul_comm, Nat.div_add_mod]
    by_cases hp : D.isPaired G sub hk
    · let t := hp.choose; have ht_eq := hp.choose_spec
      let s4 : Fin 4 := if hk = D.pairE₁ G sub t then if isV then 1 else 0 else if isV then 3 else 2
      have hp_eq : D.pairExtHK G sub t s4 = (hk, isV) := by
        dsimp only [s4]; by_cases h1 : hk = D.pairE₁ G sub t
        · rw [if_pos h1]; cases isV <;> dsimp only [pairExtHK] <;> exact Prod.ext h1.symm rfl
        · rw [if_neg h1]; have h2 := ht_eq.resolve_left h1
          cases isV <;> dsimp only [pairExtHK] <;> exact Prod.ext h2.symm rfl
      have hreq : res = ⟨Sum.inr (Sum.inr (Sum.inl (t, s4))), false,
          by dsimp only [postEnd, postU]; rw [if_neg Bool.false_ne_true, hp_eq, hend_eq], ⟨rBit, hr_lt⟩⟩ := by
        dsimp only [res, activePortPostEdge]; rw [dif_neg ht, dif_pos hp]
      have hend_p : D.hkEnd sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2 = vx := by
        rw [congrArg Prod.fst hp_eq, congrArg Prod.snd hp_eq]; exact hend_eq
      have hpair := hres_eq res hdest _ _ _ _ hreq (0, q.1, e.1, if isDst then 1 else 0, D.hkStartBit hk) (fun hd' => by
        dsimp only [cellAttLeft]
        have hq1 : ((D.cellInEquiv sub b v' x').symm
            ⟨D.hkEnd sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2,
              D.hkEnd_active sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2,
              by rw [hend_p]; exact hvx_cell⟩).1 = q.1 := by
          have hsub : (⟨D.hkEnd sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2,
              D.hkEnd_active sub (D.pairExtHK G sub t s4).1 (D.pairExtHK G sub t s4).2,
              by rw [hend_p]; exact hvx_cell⟩ :
              D.CellInType sub b v' x') = ⟨vx, hvx_act, hvx_cell⟩ := Subtype.ext hend_p
          rw [hsub]; exact hq_symm hvx_act hvx_cell
        rw [hq1, hp_eq, hside_eq])
      rw [hpair.1, hpair.2]
      exact ⟨rfl, rfl, rfl, rfl, by rw [hbit_eq]; exact Nat.le_add_right _ _, hbit_eq⟩
    · have hreq : res = ⟨Sum.inr (Sum.inl ⟨hk, hp⟩), isV,
          by dsimp only [postEnd, postU, postV]; cases his : isV <;>
              simp only [his, Bool.false_eq_true, ↓reduceIte, hkEnd] at hend_eq ⊢ <;>
              exact congrArg Sum.inl hend_eq, ⟨rBit, hr_lt⟩⟩ := by
        dsimp only [res, activePortPostEdge]; rw [dif_neg ht, dif_neg hp]
      have hpair := hres_eq res hdest _ _ _ _ hreq (0, q.1, e.1, if isDst then 1 else 0, D.hkStartBit hk) (fun hd' => by
        dsimp only [cellAttLeft]
        have hq1 : ((D.cellInEquiv sub b v' x').symm ⟨D.hkEnd sub hk isV, D.hkEnd_active sub hk isV, by rw [hend_eq]; exact hvx_cell⟩).1 = q.1 := by
          have hsub : (⟨D.hkEnd sub hk isV, D.hkEnd_active sub hk isV, by rw [hend_eq]; exact hvx_cell⟩ : D.CellInType sub b v' x') = ⟨vx, hvx_act, hvx_cell⟩ :=
            Subtype.ext hend_eq
          rw [hsub]; exact hq_symm hvx_act hvx_cell
        rw [hq1, hside_eq])
      rw [hpair.1, hpair.2]
      exact ⟨rfl, rfl, rfl, rfl, by rw [hbit_eq]; exact Nat.le_add_right _ _, hbit_eq⟩

private lemma inPortWireOut_att_exists (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (q : Fin (D.cellNumIn sub b v' x')) (e : Fin E)
    (he : D.src e = (D.cellInList sub b v' x' q).1)
    (bit : Fin (D.width e (D.cellInList sub b v' x' q).2)) :
    ∃ j : Fin (D.cellNumAtt G sub b v' x'),
      D.cellAtt G sub b v' x' j 0 = 0 ∧ D.cellAtt G sub b v' x' j 1 = q.1 ∧
      D.cellAtt G sub b v' x' j 2 = e.1 ∧ D.cellAtt G sub b v' x' j 3 = 0 ∧
      D.cellAtt G sub b v' x' j 4 ≤ bit.1 ∧
      match D.inPortWireOut G sub b v' x' q e he bit with
      | Sum.inl ⟨ib, off⟩ =>
          D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1 ∧
          bit.1 = D.cellAtt G sub b v' x' j 4 + off.1
      | Sum.inr op =>
          ∃ (ao : Fin (D.numAtomOuter G sub b)) (off : Fin (D.atomWidth G sub b ao)),
            D.cellAtt G sub b v' x' j 5 = 1 ∧ D.cellAtt G sub b v' x' j 6 = ao.1 ∧
            bit.1 = D.cellAtt G sub b v' x' j 4 + off.1 ∧
            match op with
            | Sum.inl ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1
            | Sum.inr ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1 := by
  have hl := D.activePortPostEdge_att_left G sub b v' x' q e false he bit
  let vx := D.cellInList sub b v' x' q
  let res := D.activePortPostEdge G sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1 e false he bit
  have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
    rw [res.2.2.1]; dsimp only [postDest, vx, cellInList]
    rw [dif_neg (by rw [(D.cellInEquiv sub b v' x' q).2.1]; exact Bool.false_ne_true)]
    exact (D.cellInEquiv sub b v' x' q).2.2
  have hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false := by
    have h1 := D.cellOfIn_active sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1
    have h2 : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
    rwa [h2] at h1
  let j := (D.cellAttEquiv G sub b v' x').symm ⟨(res.1, res.2.1), hact, hdest⟩
  refine ⟨j, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, ?_⟩
  exact D.wireOfPostEdge_att_match G sub b v' x' res.1 res.2.1 hact hdest res.2.2.2
    (D.cellAtt G sub b v' x' j 4) bit.1 hl.2.2.2.2.2 j (Equiv.apply_symm_apply _ _) rfl

private lemma inPortWireIn_att_exists (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (q : Fin (D.cellNumIn sub b v' x')) (e : Fin E)
    (he : D.dst e = (D.cellInList sub b v' x' q).1)
    (bit : Fin (D.width e (xorVec (D.cellInList sub b v' x' q).2 (D.shift e)))) :
    ∃ j : Fin (D.cellNumAtt G sub b v' x'),
      D.cellAtt G sub b v' x' j 0 = 0 ∧ D.cellAtt G sub b v' x' j 1 = q.1 ∧
      D.cellAtt G sub b v' x' j 2 = e.1 ∧ D.cellAtt G sub b v' x' j 3 = 1 ∧
      D.cellAtt G sub b v' x' j 4 ≤ bit.1 ∧
      match D.inPortWireIn G sub b v' x' q e he bit with
      | Sum.inl ⟨ib, off⟩ =>
          D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1 ∧
          bit.1 = D.cellAtt G sub b v' x' j 4 + off.1
      | Sum.inr op =>
          ∃ (ao : Fin (D.numAtomOuter G sub b)) (off : Fin (D.atomWidth G sub b ao)),
            D.cellAtt G sub b v' x' j 5 = 1 ∧ D.cellAtt G sub b v' x' j 6 = ao.1 ∧
            bit.1 = D.cellAtt G sub b v' x' j 4 + off.1 ∧
            match op with
            | Sum.inl ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1
            | Sum.inr ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1 := by
  have hl := D.activePortPostEdge_att_left G sub b v' x' q e true he bit
  let vx := D.cellInList sub b v' x' q
  let res := D.activePortPostEdge G sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1 e true he bit
  have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
    rw [res.2.2.1]; dsimp only [postDest, vx, cellInList]
    rw [dif_neg (by rw [(D.cellInEquiv sub b v' x' q).2.1]; exact Bool.false_ne_true)]
    exact (D.cellInEquiv sub b v' x' q).2.2
  have hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false := by
    have h1 := D.cellOfIn_active sub b vx.1 vx.2 (D.cellInEquiv sub b v' x' q).2.1
    have h2 : D.cellOfIn sub b vx.1 vx.2 = (v', x') := (D.cellInEquiv sub b v' x' q).2.2
    rwa [h2] at h1
  let j := (D.cellAttEquiv G sub b v' x').symm ⟨(res.1, res.2.1), hact, hdest⟩
  refine ⟨j, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, ?_⟩
  exact D.wireOfPostEdge_att_match G sub b v' x' res.1 res.2.1 hact hdest res.2.2.2
    (D.cellAtt G sub b v' x' j 4) bit.1 hl.2.2.2.2.2 j (Equiv.apply_symm_apply _ _) rfl

private lemma auxPortWire_att_exists (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (a : Fin (D.cellNumAux G sub b v' x'))
    (p : Fin (siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2)) :
    ∃ j : Fin (D.cellNumAtt G sub b v' x'),
      D.cellAtt G sub b v' x' j 0 = 1 ∧ D.cellAtt G sub b v' x' j 1 = a.1 ∧
      D.cellAtt G sub b v' x' j 4 ≤ p.1 ∧
      match D.auxPortWire G sub b v' x' a p with
      | Sum.inl ⟨ib, off⟩ =>
          D.cellAtt G sub b v' x' j 5 = 0 ∧ D.cellAtt G sub b v' x' j 6 = ib.1 ∧
          p.1 = D.cellAtt G sub b v' x' j 4 + off.1
      | Sum.inr op =>
          ∃ (ao : Fin (D.numAtomOuter G sub b)) (off : Fin (D.atomWidth G sub b ao)),
            D.cellAtt G sub b v' x' j 5 = 1 ∧ D.cellAtt G sub b v' x' j 6 = ao.1 ∧
            p.1 = D.cellAtt G sub b v' x' j 4 + off.1 ∧
            match op with
            | Sum.inl ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1
            | Sum.inr ⟨e', _, bit'⟩ =>
                e' = D.atomHostEdge G sub b ao ∧ bit'.1 = D.atomEdgeOff G sub b ao + off.1 := by
  set ts := (D.cellAuxEquiv G sub b v' x' a).1
  have hts : D.siteDest G sub b ts.1 ts.2 = (v', x') := (D.cellAuxEquiv G sub b v' x' a).2
  have hact : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false := by
    have h1 := D.siteDest_active G sub b ts.1 ts.2; rwa [hts] at h1
  have hspec := D.sitePortDecode_spec (D.branchEquiv sub b ts.1) ts.2 p
  dsimp only [auxPortWire]
  cases hdec : D.sitePortDecode (D.branchEquiv sub b ts.1) ts.2 p with
  | inl u =>
      rcases u with ⟨hs4, off⟩
      rw [hdec] at hspec
      let pe : D.PostEdge G sub b := Sum.inr (Sum.inr (Sum.inl (ts.1, ⟨ts.2.1, hs4⟩)))
      have hdest : D.postDest G sub b (D.postEnd G sub b pe true) = (v', x') := by
        dsimp only [postEnd, postV, postDest, pe]; simpa [Fin.eta] using hts
      let j := (D.cellAttEquiv G sub b v' x').symm ⟨(pe, true), hact, hdest⟩
      have hjj : D.cellAttEquiv G sub b v' x' j = ⟨(pe, true), hact, hdest⟩ := Equiv.apply_symm_apply _ _
      have hsp := D.cellAtt_eq_of_equiv G sub b v' x' j pe true hact hdest hjj
      have ha_eq : ((D.cellAuxEquiv G sub b v' x').symm ⟨(ts.1, ⟨ts.2.1, Nat.lt_trans hs4 (by decide)⟩), hdest⟩).1 = a.1 := by
        congr 1; apply (D.cellAuxEquiv G sub b v' x').injective; rw [Equiv.apply_symm_apply]
      have h0 : D.cellAtt G sub b v' x' j 0 = 1 := hsp.1
      have h1 : D.cellAtt G sub b v' x' j 1 = a.1 := hsp.2.1.trans ha_eq
      have h4 : D.cellAtt G sub b v' x' j 4 = 0 := hsp.2.2.2.2.1
      refine ⟨j, h0, h1, by rw [h4]; exact Nat.zero_le _, ?_⟩
      exact D.wireOfPostEdge_att_match G sub b v' x' pe true hact hdest off 0 p.1 (by omega) j hjj h4
  | inr u =>
      rcases u with ⟨e8, hinc, hpos, off⟩
      rw [hdec] at hspec
      let pe : D.PostEdge G sub b := Sum.inr (Sum.inr (Sum.inr ⟨(ts.1, e8), hpos⟩))
      let isV : Bool := decide ((E_perm e8).2 = ts.2)
      have hs_eq : (if isV then (E_perm e8).2 else (E_perm e8).1) = ts.2 := by
        dsimp only [isV]; by_cases h2 : (E_perm e8).2 = ts.2
        · simp [h2]
        · simp [h2, hinc.resolve_right h2]
      have hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x') := by
        dsimp only [postEnd, postU, postV, postDest, pe]
        by_cases his : isV = true
        · rw [if_pos his]; rw [if_pos his] at hs_eq; rw [hs_eq]; exact hts
        · rw [if_neg his]; rw [if_neg his] at hs_eq; rw [hs_eq]; exact hts
      let j := (D.cellAttEquiv G sub b v' x').symm ⟨(pe, isV), hact, hdest⟩
      have hjj : D.cellAttEquiv G sub b v' x' j = ⟨(pe, isV), hact, hdest⟩ := Equiv.apply_symm_apply _ _
      have hsp := D.cellAtt_eq_of_equiv G sub b v' x' j pe isV hact hdest hjj
      have ha_eq : ((D.cellAuxEquiv G sub b v' x').symm ⟨(ts.1, if isV then (E_perm e8).2 else (E_perm e8).1), by rw [hs_eq]; exact hts⟩).1 = a.1 := by
        congr 1; apply (D.cellAuxEquiv G sub b v' x').injective; rw [Equiv.apply_symm_apply]
        exact Subtype.ext (Prod.ext rfl hs_eq)
      have h0 : D.cellAtt G sub b v' x' j 0 = 1 := hsp.1
      have h1 : D.cellAtt G sub b v' x' j 1 = a.1 := hsp.2.1.trans ha_eq
      have h4 : D.cellAtt G sub b v' x' j 4 = D.siteEdgeOff (D.branchEquiv sub b ts.1) ts.2 e8 := by
        rw [hsp.2.2.2.2.1]; dsimp only [cellAttLeft, pe]; rw [hs_eq]
      refine ⟨j, h0, h1, by rw [h4]; omega, ?_⟩
      exact D.wireOfPostEdge_att_match G sub b v' x' pe isV hact hdest off
        (D.siteEdgeOff (D.branchEquiv sub b ts.1) ts.2 e8) p.1 hspec j hjj h4

private lemma card_halfKey_mul_bz_eq_X :
    Fintype.card D.HalfKey * (b_gad * D.zUnit) = D.X_in := by
  have hcard : Fintype.card D.HalfKey =
      ∑ e ∈ Finset.univ.filter (fun e => D.isActEdge e = true),
        ∑ x : Fin μ → Bool, 2 * (D.width e x / u) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => hk.1.1)
        (t := Finset.univ.filter (fun e => D.isActEdge e = true))
        (fun hk _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2.1⟩)]
    apply Finset.sum_congr rfl; intro e he
    have ha := (Finset.mem_filter.mp he).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => hk.1.2.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.card_eq_sum_ones]
    have hbij : (Finset.univ.filter (fun hk : D.HalfKey => hk.1.1 = e) |>.filter (fun hk => hk.1.2.1 = x)).card =
        ((Finset.univ : Finset Bool) ×ˢ Finset.range (D.width e x / u)).card := by
      refine Finset.card_bij (fun hk _ => (hk.1.2.2.1, hk.1.2.2.2)) ?_ ?_ ?_
      · intro hk hhk
        have h1 : hk.1.1 = e := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
        have h2 : hk.1.2.1 = x := (Finset.mem_filter.mp hhk).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by rw [← h1, ← h2]; exact hk.2.2)⟩
      · intro hk1 h1 hk2 h2 hEq
        have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have x1 := (Finset.mem_filter.mp h1).2
        have x2 := (Finset.mem_filter.mp h2).2
        exact Subtype.ext (Prod.ext (e1.trans e2.symm) (Prod.ext (x1.trans x2.symm) hEq))
      · intro p hp
        have hlt := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        refine ⟨⟨(e, x, p.1, p.2), ha, hlt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij]; simp
  rw [hcard, Finset.sum_mul]; dsimp only [X_in]
  apply Finset.sum_congr rfl; intro e he
  have ha := (Finset.mem_filter.mp he).2
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  calc 2 * (D.width e x / u) * (b_gad * D.zUnit)
      = (D.width e x / u) * (2 * (b_gad * D.zUnit)) := by ring
    _ = (D.width e x / u) * u := by rw [D.two_mul_bgad_zUnit]
    _ = D.width e x := Nat.div_mul_cancel (D.hact_dvd e x ha)

private lemma global_aux_arity_le (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    (∑ v' ∈ Finset.univ.filter (fun v' => D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false),
      ∑ x' : Fin (μ - ϱ) → Bool,
        ∑ a : Fin (D.cellNumAux G sub b v' x'),
          siteArityOf b_gad D.bundles D.zUnit
            (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2) ≤ 6 * D.X_in := by
  have hsum_eq : (∑ v' ∈ Finset.univ.filter (fun v' => D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false),
      ∑ x' : Fin (μ - ϱ) → Bool,
        ∑ a : Fin (D.cellNumAux G sub b v' x'),
          siteArityOf b_gad D.bundles D.zUnit
            (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2) =
      ∑ t : D.PairIdx sub, ∑ s : Fin 6, siteArityOf b_gad D.bundles D.zUnit (D.branchEquiv sub b t) s := by
    have h1 : ∀ v' x', (∑ a : Fin (D.cellNumAux G sub b v' x'),
        siteArityOf b_gad D.bundles D.zUnit (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2) =
        ∑ ts ∈ Finset.univ.filter (fun ts : D.PairIdx sub × Fin 6 => D.siteDest G sub b ts.1 ts.2 = (v', x')),
          siteArityOf b_gad D.bundles D.zUnit (D.branchEquiv sub b ts.1) ts.2 := by
      intro v' x'
      refine Finset.sum_bij (fun a _ => (D.cellAuxEquiv G sub b v' x' a).1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cellAuxEquiv G sub b v' x' a).2⟩)
        (fun a1 _ a2 _ h => (D.cellAuxEquiv G sub b v' x').injective (Subtype.ext h))
        (fun ts hts => ⟨(D.cellAuxEquiv G sub b v' x').symm ⟨ts, (Finset.mem_filter.mp hts).2⟩,
          Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩)
        (fun _ _ => rfl)
    simp_rw [h1]
    rw [← Finset.sum_product']
    simp only [Prod.mk.eta]
    rw [Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (D.PairIdx sub × Fin 6)))
      (t := Finset.univ.filter (fun v' => D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false) ×ˢ Finset.univ)
      (g := fun ts : D.PairIdx sub × Fin 6 => D.siteDest G sub b ts.1 ts.2)
      (fun ts _ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.siteDest_active G sub b ts.1 ts.2⟩, Finset.mem_univ _⟩)]
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  have hsite_sum : ∀ γ : Fin numGad, (∑ s : Fin 6, siteArityOf b_gad D.bundles D.zUnit γ s) ≤ 6 * u := by
    intro γ
    have hbun : (∑ e : Fin 8, D.bundles γ e) ≤ 4 * b_gad := by
      have hR := D.hbundles_sum γ; have hl := D.hlam_lt
      have hlt : ((∑ e : Fin 8, D.bundles γ e : ℕ) : ℝ) ≤ (4 * b_gad : ℕ) := by
        push_cast at hR ⊢; nlinarith
      exact Nat.cast_le.mp hlt
    have hexpand : (∑ s : Fin 6, siteArityOf b_gad D.bundles D.zUnit γ s) =
        4 * (b_gad * D.zUnit) + 2 * (∑ e : Fin 8, D.bundles γ e) * D.zUnit := by
      rw [Fin.sum_univ_six, Fin.sum_univ_eight]
      dsimp only [siteArityOf, E_perm]; simp; ring
    have hu2 : 6 * (2 * (b_gad * D.zUnit)) = 6 * u := congrArg (6 * ·) D.two_mul_bgad_zUnit
    have h2 : 2 * (∑ e : Fin 8, D.bundles γ e) * D.zUnit ≤ 2 * (4 * b_gad) * D.zUnit :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hbun)
    rw [hexpand, ← hu2]; linarith
  have hpairs_le : D.numPairs sub * u ≤ D.X_in := by
    have hcard : 2 * D.numPairs sub ≤ Fintype.card D.HalfKey := by
      rw [← D.card_pairIdx sub, ← Fintype.card_bool, ← Fintype.card_prod]
      refine Fintype.card_le_of_injective
        (fun p : Bool × D.PairIdx sub => if p.1 then D.pairE₂ sub p.2 else D.pairE₁ G sub p.2) ?_
      rintro ⟨b1, t1⟩ ⟨b2, t2⟩ h
      cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact Prod.ext rfl (D.pairE₁_inj G sub h)
      · exact False.elim (D.pairE_disj G sub t1 t2 h)
      · exact False.elim (D.pairE_disj G sub t2 t1 h.symm)
      · exact Prod.ext rfl (D.pairE₂_inj sub h)
    have hu2 : u = 2 * (b_gad * D.zUnit) := D.two_mul_bgad_zUnit.symm
    calc D.numPairs sub * u
        = D.numPairs sub * (2 * (b_gad * D.zUnit)) := congrArg (D.numPairs sub * ·) hu2
      _ = (2 * D.numPairs sub) * (b_gad * D.zUnit) := by ring
      _ ≤ Fintype.card D.HalfKey * (b_gad * D.zUnit) := Nat.mul_le_mul_right _ hcard
      _ = D.X_in := D.card_halfKey_mul_bz_eq_X
  calc (∑ t : D.PairIdx sub, ∑ s : Fin 6, siteArityOf b_gad D.bundles D.zUnit (D.branchEquiv sub b t) s)
      ≤ ∑ _t : D.PairIdx sub, (6 * u) := Finset.sum_le_sum fun t _ => hsite_sum _
    _ = D.numPairs sub * (6 * u) := by rw [Finset.sum_const, Finset.card_univ, D.card_pairIdx sub]; simp
    _ = 6 * (D.numPairs sub * u) := by ring
    _ ≤ 6 * D.X_in := Nat.mul_le_mul_left 6 hpairs_le

private lemma X_out_le_hk_add_gad (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    let S_hkOut := Finset.univ.filter (fun hk : D.HalfKey =>
      ¬D.isPaired G sub hk ∧
      D.cellOfIn sub b (D.hkUEnd sub hk).1 (D.hkUEnd sub hk).2 ≠
        D.cellOfIn sub b (D.hkVEnd sub hk).1 (D.hkVEnd sub hk).2)
    let S_gadOut := Finset.univ.filter (fun te : D.PairIdx sub × Fin 8 =>
      0 < D.bundles (D.branchEquiv sub b te.1) te.2 ∧
      D.siteDest G sub b te.1 (E_perm te.2).1 ≠ D.siteDest G sub b te.1 (E_perm te.2).2)
    D.X_out G sub b ≤
      S_hkOut.card * (b_gad * D.zUnit) +
      ∑ te ∈ S_gadOut, D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit := by
  intro S_hkOut S_gadOut
  let isNT (pe : D.PostEdge G sub b) : Bool := match pe with | Sum.inl _ => false | _ => true
  let isHKPe (pe : D.PostEdge G sub b) : Bool := match pe with | Sum.inr (Sum.inl _) => true | _ => false
  set S_nt := Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) => isNT (D.outerEquiv G sub b a).1 = true)
  have hXout_eq : D.X_out G sub b = ∑ a ∈ S_nt, D.atomWidth G sub b a := by
    dsimp only [X_out, width_out]
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := S_nt)
      (t := Finset.univ.filter (fun e' =>
          (!D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.src_out sub.1 e')) &&
           !D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.dst_out sub.1 e'))) = true) ×ˢ Finset.univ)
      (g := fun a => (D.atomHostEdge G sub b a, (D.atomSrc G sub b a).2))]
    · refine Finset.sum_congr rfl ?_; rintro ⟨e', x'⟩ hex
      have he_act := (Finset.mem_filter.mp (Finset.mem_product.mp hex).1).2
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [S_nt, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha1, ha2⟩
        refine ⟨?_, Prod.ext ha1 ha2⟩
        dsimp only [isNT]
        cases hpe : (D.outerEquiv G sub b a).1 with
        | inl tk =>
            exfalso
            have hsrc_f : D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.atomSrc G sub b a).1) = true := by
              dsimp only [atomSrc]; rw [hpe]; dsimp only [postU, postDest]
              rw [dif_pos (D.tethFrozen_isFrozen tk)]; dsimp only [frozenPos_out]
              rw [originPos_mkHostPos]; exact D.tethFrozen_isFrozen tk
            have hsp := (D.atomHostEdge_spec G sub b a).1
            rw [ha1] at hsp; dsimp only at he_act; rw [← hsp, hsrc_f] at he_act
            exact Bool.noConfusion he_act
        | inr _ => rfl
      · rintro ⟨_, hpair⟩; exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · intro a ha
      have hnt : ∀ tk, (D.outerEquiv G sub b a).1 ≠ Sum.inl tk := by
        intro tk h; have hm := (Finset.mem_filter.mp ha).2; dsimp only [isNT] at hm; rw [h] at hm; exact Bool.noConfusion hm
      have hnf := D.atom_not_frozen_of_nonTeth G sub b a
      have hsrc_act : D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.atomSrc G sub b a).1) = false := by
        cases hs : D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.atomSrc G sub b a).1)
        · rfl
        · rcases hnf.2 hs with ⟨tk, htk⟩; exact absurd htk (hnt tk)
      have hsp := D.atomHostEdge_spec G sub b a
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      dsimp only; rw [← hsp.1, ← hsp.2.1, hsrc_act, hnf.1]; rfl
  rw [hXout_eq, ← Finset.sum_filter_add_sum_filter_not S_nt (fun a => isHKPe (D.outerEquiv G sub b a).1 = true)]
  apply add_le_add
  · -- Unpaired HalfKeys
    set S1 := S_nt.filter (fun a => isHKPe (D.outerEquiv G sub b a).1 = true)
    have h1 : (∑ a ∈ S1, D.atomWidth G sub b a) = S1.card * (b_gad * D.zUnit) := by
      calc (∑ a ∈ S1, D.atomWidth G sub b a)
          = ∑ _a ∈ S1, (b_gad * D.zUnit) := by
            apply Finset.sum_congr rfl; intro a ha
            have hhk := (Finset.mem_filter.mp ha).2; dsimp only [isHKPe] at hhk
            dsimp only [atomWidth]; cases hpe : (D.outerEquiv G sub b a).1 with
            | inl _ => rw [hpe] at hhk; exact Bool.noConfusion hhk
            | inr r => cases r with | inl _ => rfl | inr _ => rw [hpe] at hhk; exact Bool.noConfusion hhk
        _ = S1.card * (b_gad * D.zUnit) := by simp
    rw [h1]; apply Nat.mul_le_mul_right
    let mapHK : (pe : D.PostEdge G sub b) → (isHKPe pe = true) → D.HalfKey
      | Sum.inr (Sum.inl hk), _ => hk.1
      | Sum.inl _, hm => False.elim (Bool.noConfusion hm)
      | Sum.inr (Sum.inr _), hm => False.elim (Bool.noConfusion hm)
    have hmapHK_eq : ∀ (pe : D.PostEdge G sub b) (hm : isHKPe pe = true) (hk : { hk // ¬D.isPaired G sub hk }),
        pe = Sum.inr (Sum.inl hk) → mapHK pe hm = hk.1 := by rintro _ _ hk rfl; rfl
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun a : { a // a ∈ S1 } => mapHK (D.outerEquiv G sub b a.1).1 (Finset.mem_filter.mp a.2).2)
      ?_ ?_
    · intro a _
      rcases a with ⟨a, ha⟩; dsimp only
      have hm : isHKPe (D.outerEquiv G sub b a).1 = true := (Finset.mem_filter.mp ha).2
      have hpe_ex : ∃ (pe : D.PostEdge G sub b) (hne : _), D.outerEquiv G sub b a = ⟨pe, hne⟩ := ⟨_, _, rfl⟩
      rcases hpe_ex with ⟨pe, hne, hpe⟩
      have hpe1 : (D.outerEquiv G sub b a).1 = pe := congrArg Subtype.val hpe
      rw [hpe1] at hm
      rcases pe with _ | hk | _ | _
      · exact False.elim (Bool.noConfusion hm)
      · rw [hmapHK_eq _ _ hk hpe1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2, ?_⟩
        dsimp only [postU, postV, postDest] at hne
        change (if hf : D.isFrozen (D.hkEnd sub hk.1 false).1 = true then _ else D.cellOfIn sub b (D.hkEnd sub hk.1 false).1 (D.hkEnd sub hk.1 false).2) ≠
          (if hf : D.isFrozen (D.hkEnd sub hk.1 true).1 = true then _ else D.cellOfIn sub b (D.hkEnd sub hk.1 true).1 (D.hkEnd sub hk.1 true).2) at hne
        rw [dif_neg (by rw [D.hkEnd_active sub hk.1 false]; exact Bool.false_ne_true),
            dif_neg (by rw [D.hkEnd_active sub hk.1 true]; exact Bool.false_ne_true)] at hne
        exact hne
      · exact False.elim (Bool.noConfusion hm)
      · exact False.elim (Bool.noConfusion hm)
    · intro a1 _ a2 _ hEq
      rcases a1 with ⟨a1, ha1⟩; rcases a2 with ⟨a2, ha2⟩; dsimp only at hEq
      have hm1 : isHKPe (D.outerEquiv G sub b a1).1 = true := (Finset.mem_filter.mp ha1).2
      have hm2 : isHKPe (D.outerEquiv G sub b a2).1 = true := (Finset.mem_filter.mp ha2).2
      have hpe1_ex : ∃ pe1, (D.outerEquiv G sub b a1).1 = pe1 := ⟨_, rfl⟩
      have hpe2_ex : ∃ pe2, (D.outerEquiv G sub b a2).1 = pe2 := ⟨_, rfl⟩
      rcases hpe1_ex with ⟨pe1, hpe1⟩; rcases hpe2_ex with ⟨pe2, hpe2⟩
      rw [hpe1] at hm1; rw [hpe2] at hm2
      rcases pe1 with _ | hk1 | _ | _
      · exact False.elim (Bool.noConfusion hm1)
      · rcases pe2 with _ | hk2 | _ | _
        · exact False.elim (Bool.noConfusion hm2)
        · rw [hmapHK_eq _ _ hk1 hpe1, hmapHK_eq _ _ hk2 hpe2] at hEq
          have hsub : hk1 = hk2 := Subtype.ext hEq
          exact Subtype.ext ((D.outerEquiv G sub b).injective (Subtype.ext (hpe1.trans (by rw [hsub, ← hpe2]))))
        · exact False.elim (Bool.noConfusion hm2)
        · exact False.elim (Bool.noConfusion hm2)
      · exact False.elim (Bool.noConfusion hm1)
      · exact False.elim (Bool.noConfusion hm1)
  · -- Gadget edges (`Sum.inr (Sum.inr (Sum.inl _))` is impossible by `postDest_pairExt_eq`)
    set S2 := S_nt.filter (fun a => ¬isHKPe (D.outerEquiv G sub b a).1 = true)
    let mapGad : (oe : D.OuterWire G sub b) → (isNT oe.1 = true) → (isHKPe oe.1 ≠ true) → D.PairIdx sub × Fin 8
      | ⟨Sum.inr (Sum.inr (Sum.inr te)), _⟩, _, _ => te.1
      | ⟨Sum.inl _, _⟩, hnt, _ => False.elim (Bool.noConfusion hnt)
      | ⟨Sum.inr (Sum.inl _), _⟩, _, hnh => False.elim (hnh rfl)
      | ⟨Sum.inr (Sum.inr (Sum.inl ts)), hne⟩, _, _ => False.elim (hne (D.postDest_pairExt_eq G sub b ts.1 ts.2))
    have hmapGad_eq : ∀ (oe : D.OuterWire G sub b) h1 h2 te,
        oe.1 = Sum.inr (Sum.inr (Sum.inr te)) → mapGad oe h1 h2 = te.1 := by rintro ⟨_, _⟩ _ _ te rfl; rfl
    rw [← Finset.sum_attach S2]
    refine finset_sum_le_of_injOn S2.attach S_gadOut (fun a => D.atomWidth G sub b a.1)
      (fun te => D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit)
      (fun a => mapGad (D.outerEquiv G sub b a.1)
        (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
        (Finset.mem_filter.mp a.2).2)
      ?_ ?_ ?_
    · intro a _
      rcases a with ⟨a, ha⟩; dsimp only
      have hnt : isNT (D.outerEquiv G sub b a).1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hnh : isHKPe (D.outerEquiv G sub b a).1 ≠ true := (Finset.mem_filter.mp ha).2
      have hoe_ex : ∃ (pe : D.PostEdge G sub b) (hne : _), D.outerEquiv G sub b a = ⟨pe, hne⟩ := ⟨_, _, rfl⟩
      rcases hoe_ex with ⟨pe, hne, hoe⟩
      have hpe1 : (D.outerEquiv G sub b a).1 = pe := congrArg Subtype.val hoe
      rw [hpe1] at hnt hnh
      rcases pe with _ | _ | ts | te
      · exact False.elim (Bool.noConfusion hnt)
      · exact False.elim (hnh rfl)
      · exact False.elim (hne (D.postDest_pairExt_eq G sub b ts.1 ts.2))
      · rw [hmapGad_eq _ _ _ te hpe1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, te.2, hne⟩
    · intro a1 _ a2 _ hEq
      rcases a1 with ⟨a1, ha1⟩; rcases a2 with ⟨a2, ha2⟩; dsimp only at hEq
      have hnt1 : isNT (D.outerEquiv G sub b a1).1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
      have hnh1 : isHKPe (D.outerEquiv G sub b a1).1 ≠ true := (Finset.mem_filter.mp ha1).2
      have hnt2 : isNT (D.outerEquiv G sub b a2).1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
      have hnh2 : isHKPe (D.outerEquiv G sub b a2).1 ≠ true := (Finset.mem_filter.mp ha2).2
      have hoe1_ex : ∃ (pe1 : D.PostEdge G sub b) (hne1 : _), D.outerEquiv G sub b a1 = ⟨pe1, hne1⟩ := ⟨_, _, rfl⟩
      have hoe2_ex : ∃ (pe2 : D.PostEdge G sub b) (hne2 : _), D.outerEquiv G sub b a2 = ⟨pe2, hne2⟩ := ⟨_, _, rfl⟩
      rcases hoe1_ex with ⟨pe1, hne1, hoe1⟩; rcases hoe2_ex with ⟨pe2, hne2, hoe2⟩
      have hpe1 : (D.outerEquiv G sub b a1).1 = pe1 := congrArg Subtype.val hoe1
      have hpe2 : (D.outerEquiv G sub b a2).1 = pe2 := congrArg Subtype.val hoe2
      rw [hpe1] at hnt1 hnh1; rw [hpe2] at hnt2 hnh2
      rcases pe1 with _ | _ | ts1 | te1
      · exact False.elim (Bool.noConfusion hnt1)
      · exact False.elim (hnh1 rfl)
      · exact False.elim (hne1 (D.postDest_pairExt_eq G sub b ts1.1 ts1.2))
      · rcases pe2 with _ | _ | ts2 | te2
        · exact False.elim (Bool.noConfusion hnt2)
        · exact False.elim (hnh2 rfl)
        · exact False.elim (hne2 (D.postDest_pairExt_eq G sub b ts2.1 ts2.2))
        · rw [hmapGad_eq _ _ _ te1 hpe1, hmapGad_eq _ _ _ te2 hpe2] at hEq
          have hte : te1 = te2 := Subtype.ext hEq
          exact Subtype.ext ((D.outerEquiv G sub b).injective (Subtype.ext (hpe1.trans (by rw [hte, ← hpe2]))))
    · intro a _
      rcases a with ⟨a, ha⟩; dsimp only [atomWidth]
      have hnt : isNT (D.outerEquiv G sub b a).1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hnh : isHKPe (D.outerEquiv G sub b a).1 ≠ true := (Finset.mem_filter.mp ha).2
      have hoe_ex : ∃ (pe : D.PostEdge G sub b) (hne : _), D.outerEquiv G sub b a = ⟨pe, hne⟩ := ⟨_, _, rfl⟩
      rcases hoe_ex with ⟨pe, hne, hoe⟩
      have hpe1 : (D.outerEquiv G sub b a).1 = pe := congrArg Subtype.val hoe
      rw [hpe1] at hnt hnh
      rcases pe with _ | _ | ts | te
      · exact False.elim (Bool.noConfusion hnt)
      · exact False.elim (hnh rfl)
      · exact False.elim (hne (D.postDest_pairExt_eq G sub b ts.1 ts.2))
      · rw [hmapGad_eq _ _ _ te hpe1, hpe1]; exact le_refl _

private lemma hkOut_add_ttInt_add_pairs_le_X (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    let S_hkOut := Finset.univ.filter (fun hk : D.HalfKey =>
      ¬D.isPaired G sub hk ∧
      D.cellOfIn sub b (D.hkUEnd sub hk).1 (D.hkUEnd sub hk).2 ≠
        D.cellOfIn sub b (D.hkVEnd sub hk).1 (D.hkVEnd sub hk).2)
    S_hkOut.card * (b_gad * D.zUnit) + D.ttIntHalf sub + D.numPairs sub * u ≤ D.X_in := by
  intro S_hkOut
  let S_paired := Finset.univ.filter (fun hk : D.HalfKey => D.isPaired G sub hk)
  let S_ttInt := Finset.univ.filter (fun hk : D.HalfKey =>
    D.src hk.1.1 = D.dst hk.1.1 ∧ (D.shiftHi hk.1.1).1 = 0 ∧
    bitParity ϱ (bitsToNat sub.2.1 &&& (D.shiftLo hk.1.1).1) = false ∧
    affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf hk.1.2.1).1 = true ∧
    D.colSlotOf sub.1 (D.src hk.1.1) (D.gOf hk.1.2.1) (D.iOf hk.1.2.1) =
      D.colSlotOf sub.1 (D.src hk.1.1) (D.gOf hk.1.2.1)
        ⟨(D.iOf hk.1.2.1).1 ^^^ (D.shiftLo hk.1.1).1, Nat.xor_lt_two_pow (D.iOf hk.1.2.1).2 (D.shiftLo hk.1.1).2⟩)
  have hdisj_op : Disjoint S_hkOut S_paired := by
    rw [Finset.disjoint_left]; intro hk h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  have hdisj_tp : Disjoint S_ttInt S_paired := by
    rw [Finset.disjoint_left]; intro hk h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hsd, hhi, hpar, hcol_i, hslot⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨t, he1 | he2⟩
    · have hm := D.pairE₁_mem G sub t; rw [← he1] at hm
      rcases hm.2.2.2.2.2.2 with ⟨j', p', _, hne_self, hcol_o, _⟩
      apply hne_self
      have hown_v : (D.hkOwner hk).1 = D.src hk.1.1 := by
        dsimp only [hkOwner]; cases hk.1.2.2.1 <;> simp [hsd]
      have hoth_v : (D.hkOther hk).1 = D.src hk.1.1 := by
        dsimp only [hkOther]; cases hk.1.2.2.1 <;> simp [hsd]
      have hown_g : D.gOf (D.hkOwner hk).2 = D.gOf hk.1.2.1 := by
        dsimp only [hkOwner]; cases hk.1.2.2.1
        · simp
        · simp only [↓reduceIte, D.gOf_xor_shift, hhi, Nat.xor_zero]
      have hoth_g : D.gOf (D.hkOther hk).2 = D.gOf hk.1.2.1 := by
        dsimp only [hkOther]; cases hk.1.2.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte, D.gOf_xor_shift, hhi, Nat.xor_zero]
        · simp
      have hcol_eq : D.colSlotOf sub.1 (D.hkOther hk).1 (D.gOf (D.hkOther hk).2) (D.iOf (D.hkOther hk).2) =
          D.colSlotOf sub.1 (D.hkOwner hk).1 (D.gOf (D.hkOwner hk).2) (D.iOf (D.hkOwner hk).2) := by
        rw [hown_v, hoth_v, hown_g, hoth_g]
        cases hs : hk.1.2.2.1
        · dsimp only [hkOther, hkOwner]; rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte, D.iOf_xor_shift]
          exact hslot.symm
        · dsimp only [hkOther, hkOwner]; rw [hs]; simp only [↓reduceIte, D.iOf_xor_shift]
          exact hslot
      refine ⟨by rw [hoth_v, ← hown_v, hm.1], by rw [hoth_g, ← hown_g, hm.2.1], ?_⟩
      rw [← hcol_o, hcol_eq, hm.1, hm.2.1, hm.2.2.2.1]
    · have hm := D.pairE₂_mem sub t; rw [← he2] at hm
      have hthin : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOwner hk).2).1 = false := hm.2.2.1
      have hown_thick : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkOwner hk).2).1 = true := by
        dsimp only [hkOwner]; cases hk.1.2.2.1
        · rw [if_neg Bool.false_ne_true]; exact hcol_i
        · rw [if_pos rfl, D.iOf_xor_shift]; dsimp only
          rw [affineColor_xor, hcol_i, hpar]; rfl
      rw [hown_thick] at hthin; exact Bool.noConfusion hthin
  have hdisj_ot : Disjoint S_hkOut S_ttInt := by
    rw [Finset.disjoint_left]; intro hk h1 h2
    rcases (Finset.mem_filter.mp h2).2 with ⟨hsd, hhi, hpar, hcol_i, hslot⟩
    have hne := (Finset.mem_filter.mp h1).2.2
    apply hne
    have hnz_u := D.hkEnd_not_zeroAct sub hk false
    have hnz_v := D.hkEnd_not_zeroAct sub hk true
    have hsrc_th : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf hk.1.2.1).1 = true := hcol_i
    have hdst_th : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (xorVec hk.1.2.1 (D.shift hk.1.1))).1 = true := by
      rw [D.iOf_xor_shift]; dsimp only; rw [affineColor_xor, hcol_i, hpar]; rfl
    have hth_end : ∀ isV, affineColor ϱ (bitsToNat sub.2.1) sub.2.2 (D.iOf (D.hkEnd sub hk isV).2).1 = true := by
      intro isV; rw [D.hkEnd_spec]; cases D.hkEndSide sub hk isV <;> simp [hsrc_th, hdst_th]
    have hcu := D.cellOfIn_thick sub b (D.hkUEnd sub hk).1 (D.hkUEnd sub hk).2 hnz_u (hth_end false)
    have hcv := D.cellOfIn_thick sub b (D.hkVEnd sub hk).1 (D.hkVEnd sub hk).2 hnz_v (hth_end true)
    rw [hcu, hcv]
    have hhi_zero : D.highBits (D.shift hk.1.1) = fun _ => false := by
      have h1 : bitsToNat (D.highBits (D.shift hk.1.1)) = 0 := hhi
      rw [← natToBits_bitsToNat (D.highBits (D.shift hk.1.1)), h1]; ext j; simp [natToBits]
    have hhb_eq : D.highBits (xorVec hk.1.2.1 (D.shift hk.1.1)) = D.highBits hk.1.2.1 := by
      ext j; dsimp only [highBits, xorVec]
      have := congrFun hhi_zero j; dsimp only [highBits] at this; rw [this, Bool.xor_false]
    have hcell_eq : ∀ isV : Bool,
        (mkHostPos (H := H) (ϱ := ϱ) (D.hkEnd sub hk isV).1
          (D.colSlotOf sub.1 (D.hkEnd sub hk isV).1 (D.gOf (D.hkEnd sub hk isV).2) (D.iOf (D.hkEnd sub hk isV).2)),
         D.highBits (D.hkEnd sub hk isV).2) =
        (mkHostPos (H := H) (ϱ := ϱ) (D.src hk.1.1)
          (D.colSlotOf sub.1 (D.src hk.1.1) (D.gOf hk.1.2.1) (D.iOf hk.1.2.1)),
         D.highBits hk.1.2.1) := by
      intro isV; rw [D.hkEnd_spec]
      cases D.hkEndSide sub hk isV
      · simp
      · simp only [↓reduceIte, ← hsd, hhb_eq]
        have hg_eq : D.gOf (xorVec hk.1.2.1 (D.shift hk.1.1)) = D.gOf hk.1.2.1 := by
          apply Fin.ext; dsimp only [gOf]; rw [hhb_eq]
        rw [hg_eq, D.iOf_xor_shift, ← hslot]
    exact (hcell_eq false).trans (hcell_eq true).symm
  have hcard_sum : S_hkOut.card + S_ttInt.card + S_paired.card ≤ Fintype.card D.HalfKey := by
    have h1 : (S_hkOut ∪ S_ttInt ∪ S_paired).card ≤ (Finset.univ : Finset D.HalfKey).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_op, hdisj_tp⟩),
        Finset.card_union_of_disjoint hdisj_ot] at h1
    simpa using h1
  have hpaired_card : S_paired.card = 2 * D.numPairs sub := by
    rw [← D.card_pairIdx sub, ← Fintype.card_bool, ← Fintype.card_prod, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (p : Bool × D.PairIdx sub) _ => if p.1 then D.pairE₂ sub p.2 else D.pairE₁ G sub p.2)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, by cases p.1 <;> simp⟩⟩)
      (fun p1 _ p2 _ h => by
        rcases p1 with ⟨b1, t1⟩; rcases p2 with ⟨b2, t2⟩
        cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact Prod.ext rfl (D.pairE₁_inj G sub h)
        · exact False.elim (D.pairE_disj G sub t1 t2 h)
        · exact False.elim (D.pairE_disj G sub t2 t1 h.symm)
        · exact Prod.ext rfl (D.pairE₂_inj sub h))
      (fun hk hhk => by
        rcases (Finset.mem_filter.mp hhk).2 with ⟨t, rfl | rfl⟩
        · exact ⟨(false, t), Finset.mem_univ _, rfl⟩
        · exact ⟨(true, t), Finset.mem_univ _, rfl⟩)
  have htt_eq : S_ttInt.card * (b_gad * D.zUnit) = D.ttIntHalf sub := by
    have hcard_tt : S_ttInt.card =
        ∑ e ∈ Finset.univ.filter (fun e => D.isActEdge e = true ∧ D.src e = D.dst e ∧
            (D.shiftHi e).1 = 0 ∧ bitParity ϱ (bitsToNat sub.2.1 &&& (D.shiftLo e).1) = false),
          ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ),
            let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
            if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧
               D.colSlotOf sub.1 (D.src e) g i = D.colSlotOf sub.1 (D.src e) g i' then
              2 * (D.width e (D.xOf g i) / u)
            else 0 := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => hk.1.1)
          (t := Finset.univ.filter (fun e => D.isActEdge e = true ∧ D.src e = D.dst e ∧
            (D.shiftHi e).1 = 0 ∧ bitParity ϱ (bitsToNat sub.2.1 &&& (D.shiftLo e).1) = false))
          (fun hk hhk => by
            have h := (Finset.mem_filter.mp hhk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2.1, h.1, h.2.1, h.2.2.1⟩)]
      apply Finset.sum_congr rfl; intro e he
      have ha := (Finset.mem_filter.mp he).2
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => D.gOf hk.1.2.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun hk : D.HalfKey => D.iOf hk.1.2.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.card_eq_sum_ones]
      by_cases hc : affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = true ∧
          D.colSlotOf sub.1 (D.src e) g i =
            D.colSlotOf sub.1 (D.src e) g ⟨i.1 ^^^ (D.shiftLo e).1, Nat.xor_lt_two_pow i.2 (D.shiftLo e).2⟩
      · rw [if_pos hc]
        have hbij : ((S_ttInt.filter (fun hk => hk.1.1 = e)).filter (fun hk => D.gOf hk.1.2.1 = g)
            |>.filter (fun hk => D.iOf hk.1.2.1 = i)).card =
            ((Finset.univ : Finset Bool) ×ˢ Finset.range (D.width e (D.xOf g i) / u)).card := by
          refine Finset.card_bij (fun hk _ => (hk.1.2.2.1, hk.1.2.2.2)) ?_ ?_ ?_
          · intro hk hhk
            have hi := (Finset.mem_filter.mp hhk).2
            have hg := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
            have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).1).2
            have hx : hk.1.2.1 = D.xOf g i := by rw [← D.xOf_gOf_iOf hk.1.2.1, hg, hi]
            refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by rw [← heq, ← hx]; exact hk.2.2)⟩
          · intro hk1 h1 hk2 h2 hEq
            have hi1 := (Finset.mem_filter.mp h1).2; have hi2 := (Finset.mem_filter.mp h2).2
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have hg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
            have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
            have hx : hk1.1.2.1 = hk2.1.2.1 := by
              rw [← D.xOf_gOf_iOf hk1.1.2.1, ← D.xOf_gOf_iOf hk2.1.2.1, hg1, hg2, hi1, hi2]
            exact Subtype.ext (Prod.ext (he1.trans he2.symm) (Prod.ext hx hEq))
          · intro p hp
            have hlt := Finset.mem_range.mp (Finset.mem_product.mp hp).2
            refine ⟨⟨(e, D.xOf g i, p.1, p.2), ha.1, hlt⟩, ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl⟩,
              D.gOf_xOf g i⟩, D.iOf_xOf g i⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.1, ha.2.2.1, ha.2.2.2, ?_, ?_⟩
            · rw [D.iOf_xOf]; exact hc.1
            · rw [D.gOf_xOf, D.iOf_xOf]; exact hc.2
        rw [hbij]; simp
      · rw [if_neg hc]; apply Finset.card_eq_zero.mpr; rw [Finset.eq_empty_iff_forall_notMem]
        intro hk hhk
        have hi := (Finset.mem_filter.mp hhk).2
        have hg := (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).2
        have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).1).2
        have htt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hhk).1).1).1).2
        rw [heq, hg, hi] at htt
        exact hc ⟨htt.2.2.2.1, htt.2.2.2.2⟩
    rw [hcard_tt, Finset.sum_mul]; dsimp only [ttIntHalf]
    apply Finset.sum_congr rfl; intro e he
    have ha := (Finset.mem_filter.mp he).2.1
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    split_ifs
    · calc 2 * (D.width e (D.xOf g i) / u) * (b_gad * D.zUnit)
          = (D.width e (D.xOf g i) / u) * (2 * (b_gad * D.zUnit)) := by ring
        _ = (D.width e (D.xOf g i) / u) * u := by rw [D.two_mul_bgad_zUnit]
        _ = D.width e (D.xOf g i) := Nat.div_mul_cancel (D.hact_dvd e _ ha)
    · simp
  have hu2 : u = 2 * (b_gad * D.zUnit) := D.two_mul_bgad_zUnit.symm
  calc S_hkOut.card * (b_gad * D.zUnit) + D.ttIntHalf sub + D.numPairs sub * u
      = S_hkOut.card * (b_gad * D.zUnit) + S_ttInt.card * (b_gad * D.zUnit) + D.numPairs sub * (2 * (b_gad * D.zUnit)) := by
        rw [← htt_eq]; congr 1; exact congrArg (D.numPairs sub * ·) hu2
    _ = (S_hkOut.card + S_ttInt.card + S_paired.card) * (b_gad * D.zUnit) := by
        rw [hpaired_card]; ring
    _ ≤ Fintype.card D.HalfKey * (b_gad * D.zUnit) := Nat.mul_le_mul_right _ hcard_sum
    _ = D.X_in := D.card_halfKey_mul_bz_eq_X

private lemma gadOut_sum_le_lam (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    let S_gadOut := Finset.univ.filter (fun te : D.PairIdx sub × Fin 8 =>
      0 < D.bundles (D.branchEquiv sub b te.1) te.2 ∧
      D.siteDest G sub b te.1 (E_perm te.2).1 ≠ D.siteDest G sub b te.1 (E_perm te.2).2)
    ((∑ te ∈ S_gadOut, D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit : ℕ) : ℝ) ≤
      (lam / 2) * ((D.numPairs sub * u : ℕ) : ℝ) := by
  intro S_gadOut
  have hle_per_pair : (∑ te ∈ S_gadOut, D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit) ≤
      ∑ t : D.PairIdx sub,
        (if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i) * D.zUnit
        else
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i) * D.zUnit) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun te : D.PairIdx sub × Fin 8 => te.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_le_sum; intro t _
    by_cases htc : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = true
    · rw [if_pos htc]
      refine finset_sum_le_of_injOn _ Finset.univ _ _
        (fun te => if h4 : te.2.1 < 4 then (⟨te.2.1, h4⟩ : Fin 4) else ⟨0, by decide⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro te1 h1 te2 h2 hEq
        have ht1 := (Finset.mem_filter.mp h1).2; have ht2 := (Finset.mem_filter.mp h2).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
        have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
        have hlt1 : te1.2.1 < 4 := by
          by_contra hc; have hge : 4 ≤ te1.2.1 := by omega
          have h8 := te1.2.2
          have he8 : te1.2 = Fin.natAdd 4 (⟨te1.2.1 - 4, by omega⟩ : Fin 4) := Fin.ext (by dsimp only [Fin.natAdd]; omega)
          rw [ht1, he8] at hne1; exact hne1 (D.siteDest_col_internal G sub b t htc _)
        have hlt2 : te2.2.1 < 4 := by
          by_contra hc; have hge : 4 ≤ te2.2.1 := by omega
          have h8 := te2.2.2
          have he8 : te2.2 = Fin.natAdd 4 (⟨te2.2.1 - 4, by omega⟩ : Fin 4) := Fin.ext (by dsimp only [Fin.natAdd]; omega)
          rw [ht2, he8] at hne2; exact hne2 (D.siteDest_col_internal G sub b t htc _)
        dsimp only at hEq; rw [dif_pos hlt1, dif_pos hlt2] at hEq
        exact Prod.ext (ht1.trans ht2.symm) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hEq))
      · intro te hte
        have ht := (Finset.mem_filter.mp hte).2
        have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hte).1).2.2
        have hlt : te.2.1 < 4 := by
          by_contra hc; have hge : 4 ≤ te.2.1 := by omega
          have h8 := te.2.2
          have he8 : te.2 = Fin.natAdd 4 (⟨te.2.1 - 4, by omega⟩ : Fin 4) := Fin.ext (by dsimp only [Fin.natAdd]; omega)
          rw [ht, he8] at hne; exact hne (D.siteDest_col_internal G sub b t htc _)
        rw [dif_pos hlt, ht]; apply le_of_eq; congr 2
    · have htc_f : D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 = false := Bool.eq_false_iff.mpr htc
      rw [if_neg htc]
      refine finset_sum_le_of_injOn _ Finset.univ _ _
        (fun te => if h4 : 4 ≤ te.2.1 then (⟨te.2.1 - 4, by have := te.2.2; omega⟩ : Fin 4) else ⟨0, by decide⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro te1 h1 te2 h2 hEq
        have ht1 := (Finset.mem_filter.mp h1).2; have ht2 := (Finset.mem_filter.mp h2).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
        have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
        have hge1 : 4 ≤ te1.2.1 := by
          by_contra hc; have hlt : te1.2.1 < 4 := by omega
          have he8 : te1.2 = Fin.castAdd 4 ⟨te1.2.1, hlt⟩ := Fin.ext rfl
          rw [ht1, he8] at hne1; exact hne1 (D.siteDest_row_internal G sub b t htc_f _)
        have hge2 : 4 ≤ te2.2.1 := by
          by_contra hc; have hlt : te2.2.1 < 4 := by omega
          have he8 : te2.2 = Fin.castAdd 4 ⟨te2.2.1, hlt⟩ := Fin.ext rfl
          rw [ht2, he8] at hne2; exact hne2 (D.siteDest_row_internal G sub b t htc_f _)
        dsimp only at hEq; rw [dif_pos hge1, dif_pos hge2] at hEq
        have hv := congrArg Fin.val hEq; dsimp only at hv
        exact Prod.ext (ht1.trans ht2.symm) (Fin.ext (by omega))
      · intro te hte
        have ht := (Finset.mem_filter.mp hte).2
        have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hte).1).2.2
        have hge : 4 ≤ te.2.1 := by
          by_contra hc; have hlt : te.2.1 < 4 := by omega
          have he8 : te.2 = Fin.castAdd 4 ⟨te.2.1, hlt⟩ := Fin.ext rfl
          rw [ht, he8] at hne; exact hne (D.siteDest_row_internal G sub b t htc_f _)
        rw [dif_pos hge, ht]; apply le_of_eq; congr 2; exact Fin.ext (by dsimp only [Fin.natAdd]; omega)
  have hpack_sum : ((∑ t : D.PairIdx sub,
      (if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
        ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i)
      else
        ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i)) : ℕ) : ℝ) ≤
      lam * (b_gad : ℝ) * (D.numPairs sub : ℝ) := by
    have hfib : (∑ t : D.PairIdx sub,
        (if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i)
        else
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i))) =
        ∑ p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param,
          ∑ t ∈ Finset.univ.filter (fun t : D.PairIdx sub =>
              (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p),
            (if D.takeCol sub b p.1 p.2.1 p.2.2.1 p.2.2.2 then
              ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i)
            else
              ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : D.PairIdx sub => (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro t ht
      have heq := (Finset.mem_filter.mp ht).2
      have hv : t.1.1 = p.1 := congrArg Prod.fst heq
      have hg : t.1.2.1 = p.2.1 := congrArg (fun z => z.2.1) heq
      have hsl : t.1.2.2.1 = p.2.2.1 := congrArg (fun z => z.2.2.1) heq
      have hm : t.1.2.2.2.1 = p.2.2.2 := congrArg (fun z => z.2.2.2) heq
      rw [hv, hg, hsl, hm]
    rw [hfib, Nat.cast_sum]
    calc (∑ p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param,
          ((∑ t ∈ Finset.univ.filter (fun t : D.PairIdx sub =>
              (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p),
            if D.takeCol sub b p.1 p.2.1 p.2.2.1 p.2.2.2 then
              ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i)
            else
              ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i) : ℕ) : ℝ))
        ≤ ∑ p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param,
            lam * (b_gad : ℝ) *
            ((Finset.univ.filter (fun t : D.PairIdx sub =>
              (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p)).card : ℝ) := by
          apply Finset.sum_le_sum; intro p _
          have hS_eq : Finset.univ.filter (fun t : D.PairIdx sub => (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p) =
              Finset.univ.filter (fun t : D.PairIdx sub =>
                t.1.1 = p.1 ∧ t.1.2.1 = p.2.1 ∧ t.1.2.2.1 = p.2.2.1 ∧ t.1.2.2.2.1 = p.2.2.2) := by
            ext t; simp [Prod.ext_iff]
          rw [hS_eq]
          have htc_le := D.takeCol_pack_outer_le sub b p.1 p.2.1 p.2.2.1 p.2.2.2
          dsimp only at htc_le
          by_cases htc : D.takeCol sub b p.1 p.2.1 p.2.2.1 p.2.2.2 = true
          · rw [if_pos htc] at htc_le; simp_rw [if_pos htc]; exact htc_le
          · rw [if_neg htc] at htc_le; simp_rw [if_neg htc]; exact htc_le
      _ = lam * (b_gad : ℝ) *
          ((∑ p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param,
            (Finset.univ.filter (fun t : D.PairIdx sub =>
              (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p)).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; push_cast; rfl
      _ = lam * (b_gad : ℝ) * (D.numPairs sub : ℝ) := by
          congr 2
          have htot : (∑ p : Fin H × Fin (2 ^ (μ - ϱ)) × Fin (2 * 2 ^ ϱ) × Fin A_param,
              (Finset.univ.filter (fun t : D.PairIdx sub =>
                (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1) = p)).card) = Fintype.card (D.PairIdx sub) := by
            symm
            rw [← Finset.card_univ, Finset.card_eq_sum_ones,
              ← Finset.sum_fiberwise_of_maps_to (g := fun t : D.PairIdx sub => (t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1))
                (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.sum_congr rfl; intro p _; rw [← Finset.card_eq_sum_ones]
          rw [htot, D.card_pairIdx sub]
  have hfactor : (∑ t : D.PairIdx sub,
      (if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
        ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i) * D.zUnit
      else
        ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i) * D.zUnit)) =
      (∑ t : D.PairIdx sub,
        if D.takeCol sub b t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 then
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.castAdd 4 i)
        else
          ∑ i : Fin 4, D.bundles (D.branchEquiv sub b t) (Fin.natAdd 4 i)) * D.zUnit := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
    split_ifs <;> rw [Finset.sum_mul]
  have huR : (u : ℝ) = 2 * (b_gad : ℝ) * (D.zUnit : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) D.two_mul_bgad_zUnit
    push_cast at this; linarith
  calc ((∑ te ∈ S_gadOut, D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit : ℕ) : ℝ)
      ≤ (((∑ t : D.PairIdx sub, _) * D.zUnit : ℕ) : ℝ) := by
        rw [← hfactor]; exact Nat.cast_le.mpr hle_per_pair
    _ = ((∑ t : D.PairIdx sub, _ : ℕ) : ℝ) * (D.zUnit : ℝ) := by push_cast; rfl
    _ ≤ (lam * (b_gad : ℝ) * (D.numPairs sub : ℝ)) * (D.zUnit : ℝ) :=
        mul_le_mul_of_nonneg_right hpack_sum (Nat.cast_nonneg _)
    _ = (lam / 2) * ((D.numPairs sub : ℝ) * (2 * (b_gad : ℝ) * (D.zUnit : ℝ))) := by ring
    _ = (lam / 2) * ((D.numPairs sub * u : ℕ) : ℝ) := by rw [← huR]; push_cast; rfl

private lemma X_out_le_savedHalf (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    (D.X_out G sub b : ℝ) ≤ (D.X_in : ℝ) - ((2 - lam) / 2) * ((D.ttIntHalf sub + D.numPairs sub * u : ℕ) : ℝ) := by
  set S_hkOut := Finset.univ.filter (fun hk : D.HalfKey =>
    ¬D.isPaired G sub hk ∧
    D.cellOfIn sub b (D.hkUEnd sub hk).1 (D.hkUEnd sub hk).2 ≠
      D.cellOfIn sub b (D.hkVEnd sub hk).1 (D.hkVEnd sub hk).2)
  set S_gadOut := Finset.univ.filter (fun te : D.PairIdx sub × Fin 8 =>
    0 < D.bundles (D.branchEquiv sub b te.1) te.2 ∧
    D.siteDest G sub b te.1 (E_perm te.2).1 ≠ D.siteDest G sub b te.1 (E_perm te.2).2)
  have hXout_split := D.X_out_le_hk_add_gad G sub b
  have hhk_bound := D.hkOut_add_ttInt_add_pairs_le_X G sub b
  have hgad_bound := D.gadOut_sum_le_lam G sub b
  dsimp only at hXout_split hhk_bound hgad_bound
  have h1 : (D.X_out G sub b : ℝ) ≤
      ((S_hkOut.card * (b_gad * D.zUnit) : ℕ) : ℝ) + (lam / 2) * ((D.numPairs sub * u : ℕ) : ℝ) := by
    have hsplitR : (D.X_out G sub b : ℝ) ≤
        ((S_hkOut.card * (b_gad * D.zUnit) : ℕ) : ℝ) +
        ((∑ te ∈ S_gadOut, D.bundles (D.branchEquiv sub b te.1) te.2 * D.zUnit : ℕ) : ℝ) := by
      exact_mod_cast hXout_split
    linarith
  have h2 : ((S_hkOut.card * (b_gad * D.zUnit) : ℕ) : ℝ) + (D.ttIntHalf sub : ℝ) + ((D.numPairs sub * u : ℕ) : ℝ) ≤ (D.X_in : ℝ) := by
    have hR : ((S_hkOut.card * (b_gad * D.zUnit) + D.ttIntHalf sub + D.numPairs sub * u : ℕ) : ℝ) ≤ (D.X_in : ℝ) :=
      Nat.cast_le.mpr hhk_bound
    push_cast at hR ⊢; linarith
  have hlam_pos := D.hlam_pos
  have htt_nn : (0 : ℝ) ≤ (D.ttIntHalf sub : ℝ) := Nat.cast_nonneg _
  push_cast at h1 h2 ⊢
  nlinarith

private lemma active_partition_spec (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v₀ : Fin H) (x₀ : Fin μ → Bool) (hv₀ : D.isFrozen v₀ = false) :
    D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.cellOfIn sub b v₀ x₀).1) = false ∧
    ∃! q : Fin (D.cellNumIn sub b (D.cellOfIn sub b v₀ x₀).1 (D.cellOfIn sub b v₀ x₀).2),
      D.cellInList sub b (D.cellOfIn sub b v₀ x₀).1 (D.cellOfIn sub b v₀ x₀).2 q = (v₀, x₀) := by
  refine ⟨D.cellOfIn_active sub b v₀ x₀ hv₀, ?_⟩
  let q₀ := (D.cellInEquiv sub b (D.cellOfIn sub b v₀ x₀).1 (D.cellOfIn sub b v₀ x₀).2).symm
    ⟨(v₀, x₀), hv₀, rfl⟩
  refine ⟨q₀, ?_, ?_⟩
  · dsimp only [cellInList, q₀]; rw [Equiv.apply_symm_apply]
  · intro q hq
    apply (D.cellInEquiv sub b _ _).injective
    dsimp only [q₀]; rw [Equiv.apply_symm_apply]
    exact Subtype.ext hq

private lemma cellInList_props (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool) (q : Fin (D.cellNumIn sub b v' x')) :
    let vx := D.cellInList sub b v' x' q
    D.isFrozen vx.1 = false ∧
    D.cellOfIn sub b vx.1 vx.2 = (v', x') ∧
    (originPos (H := H) (ϱ := ϱ) v' = vx.1 ∨
      ∃ e : Fin E, (D.src e = originPos (H := H) (ϱ := ϱ) v' ∧ D.dst e = vx.1) ∨
        (D.dst e = originPos (H := H) (ϱ := ϱ) v' ∧ D.src e = vx.1)) := by
  intro vx
  have h1 := (D.cellInEquiv sub b v' x' q).2
  have hcell : D.cellOfIn sub b vx.1 vx.2 = (v', x') := h1.2
  refine ⟨h1.1, hcell, ?_⟩
  by_cases hz : D.isZeroAct vx.1 (D.gOf vx.2) (D.iOf vx.2) = true
  · left
    have hc := hcell; dsimp only [cellOfIn] at hc; rw [hz, if_pos rfl] at hc
    have hv := congrArg (fun p : Fin (3 * 2 ^ ϱ * H) × _ => originPos (H := H) (ϱ := ϱ) p.1) hc
    rw [originPos_mkHostPos] at hv; exact hv.symm
  · have hboth := D.cellOfIn_stepAct1_both G sub b vx.1 vx.2 h1.1 (Bool.eq_false_iff.mpr hz)
    rcases hboth with ⟨v_c, g_c, sl_c, _, _, hcell_eq, _, _, hdist⟩
    rw [hcell] at hcell_eq
    have hv : originPos (H := H) (ϱ := ϱ) v' = v_c := by
      have := congrArg (fun p : Fin (3 * 2 ^ ϱ * H) × _ => originPos (H := H) (ϱ := ϱ) p.1) hcell_eq
      rwa [originPos_mkHostPos] at this
    rw [hv]; exact hdist

private lemma tetherOut_slice_spec (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (hvx : D.frozenPos_out sub vx = (v', x'))
    (e : Fin E) (he : D.src e = vx.1.1) (bit : Fin (D.width e vx.1.2)) :
    let sl := D.tetherOutSlice G sub b vx e he
    match D.tetherOut G sub b v' x' vx hvx e he bit with
    | Sum.inl ⟨e', _, bit'⟩ => e' = sl.1 ∧ bit'.1 = sl.2 + bit.1
    | Sum.inr ⟨e', _, bit'⟩ => e' = sl.1 ∧ bit'.1 = sl.2 + bit.1 := by
  have hw : 0 < D.width e vx.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  dsimp only [tetherOut, tetherOutSlice]; rw [dif_pos hw]; exact ⟨rfl, rfl⟩

private lemma tetherIn_slice_spec (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true })
    (hvx : D.frozenPos_out sub vx = (v', x'))
    (e : Fin E) (he : D.dst e = vx.1.1) (bit : Fin (D.width e (xorVec vx.1.2 (D.shift e)))) :
    let sl := D.tetherInSlice G sub b vx e he
    match D.tetherIn G sub b v' x' vx hvx e he bit with
    | Sum.inl ⟨e', _, bit'⟩ => e' = sl.1 ∧ bit'.1 = sl.2 + bit.1
    | Sum.inr ⟨e', _, bit'⟩ => e' = sl.1 ∧ bit'.1 = sl.2 + bit.1 := by
  have hw : 0 < D.width e (xorVec vx.1.2 (D.shift e)) := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  dsimp only [tetherIn, tetherInSlice]; rw [dif_pos hw]; exact ⟨rfl, rfl⟩

/-! ### Section 5: Clause (3) Exact Value Preservation -/

private def finIntervalOff {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℕ) (a : Fin N) : ℕ :=
  ∑ a' ∈ S.filter (fun a' => a'.1 < a.1), w a'

private lemma finIntervalOff_add_lt {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℕ)
    {a : Fin N} (ha : a ∈ S) {k : ℕ} (hk : k < w a) :
    finIntervalOff S w a + k < ∑ a' ∈ S, w a' := by
  have hsub : insert a (S.filter (fun a' => a'.1 < a.1)) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact (Finset.mem_filter.mp hx').1
  have hnotmem : a ∉ S.filter (fun a' => a'.1 < a.1) := by simp
  have hle : finIntervalOff S w a + w a ≤ ∑ a' ∈ S, w a' := by
    calc finIntervalOff S w a + w a
        = ∑ a' ∈ insert a (S.filter (fun a' => a'.1 < a.1)), w a' := by
          rw [Finset.sum_insert hnotmem, Nat.add_comm]; rfl
      _ ≤ ∑ a' ∈ S, w a' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  omega

private noncomputable def finIntervalIdxEquiv {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℕ) :
    (Σ a : { a : Fin N // a ∈ S }, Fin (w a.1)) ≃ Fin (∑ a ∈ S, w a) :=
  Equiv.ofBijective
    (fun p => ⟨finIntervalOff S w p.1.1 + p.2.1, finIntervalOff_add_lt S w p.1.2 p.2.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨⟨a1, ha1⟩, k1⟩ ⟨⟨a2, ha2⟩, k2⟩ hEq
      have hval : finIntervalOff S w a1 + k1.1 = finIntervalOff S w a2 + k2.1 := congrArg Fin.val hEq
      have hlt_contra : ∀ {x y : Fin N}, x ∈ S → x.1 < y.1 → finIntervalOff S w x + w x ≤ finIntervalOff S w y := by
        intro x y hx hxy
        have hsub : insert x (S.filter (fun a' => a'.1 < x.1)) ⊆ S.filter (fun a' => a'.1 < y.1) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hx, hxy⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hxy⟩
        have hnm : x ∉ S.filter (fun a' => a'.1 < x.1) := by simp
        calc finIntervalOff S w x + w x
            = ∑ a' ∈ insert x (S.filter (fun a' => a'.1 < x.1)), w a' := by
              rw [Finset.sum_insert hnm, Nat.add_comm]; rfl
          _ ≤ finIntervalOff S w y := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have ha_eq : a1 = a2 := by
        rcases lt_trichotomy a1.1 a2.1 with hlt | heq | hgt
        · have := hlt_contra ha1 hlt; have hk1 : k1.1 < w a1 := k1.2; omega
        · exact Fin.ext heq
        · have := hlt_contra ha2 hgt; have hk2 : k2.1 < w a2 := k2.2; omega
      subst ha_eq
      have hk_eq : k1 = k2 := Fin.ext (by omega)
      subst hk_eq; rfl, by
      rw [Fintype.card_sigma, Fintype.card_fin]
      simp_rw [Fintype.card_fin]
      exact Finset.sum_attach S w⟩)

private noncomputable def finIntervalFunEquiv {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℕ)
    {M : ℕ} (hM : ∑ a ∈ S, w a = M) :
    ((a : { a : Fin N // a ∈ S }) → Fin (w a.1) → Bool) ≃ (Fin M → Bool) :=
  let eCur : ((a : { a : Fin N // a ∈ S }) → Fin (w a.1) → Bool) ≃
      ((Σ a : { a : Fin N // a ∈ S }, Fin (w a.1)) → Bool) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g a k => g ⟨a, k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  eCur.trans (Equiv.arrowCongr ((finIntervalIdxEquiv S w).trans (finCongr hM)) (Equiv.refl Bool))

private lemma finIntervalFunEquiv_symm_apply {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℕ)
    {M : ℕ} (hM : ∑ a ∈ S, w a = M)
    (f : Fin M → Bool) (a : { a : Fin N // a ∈ S }) (k : Fin (w a.1)) :
    (finIntervalFunEquiv S w hM).symm f a k =
    f ⟨finIntervalOff S w a.1 + k.1, hM ▸ finIntervalOff_add_lt S w a.2 k.2⟩ := rfl

private lemma piCongrRight_symm_apply {α : Type*} {β γ : α → Type*}
    (e : ∀ a, β a ≃ γ a) (f : ∀ a, γ a) (a : α) :
    (Equiv.piCongrRight e).symm f a = (e a).symm (f a) := rfl

private noncomputable def genericOuterAssignEquiv {Outer X : Type*} {N E : ℕ}
    (eqv : Fin N ≃ Outer) (wO : Outer → ℕ) (wA : Fin N → ℕ)
    (hwA : ∀ a, wA a = wO (eqv a))
    (he : Fin N → Fin E) (hx : Fin N → X)
    (S : Fin E → X → Finset (Fin N))
    (hS : ∀ a e' x', a ∈ S e' x' ↔ he a = e' ∧ hx a = x')
    (W : Fin E → X → ℕ)
    (hW : ∀ e' x', (∑ a ∈ S e' x', wA a) = W e' x') :
    ((oe : Outer) → Fin (wO oe) → Bool) ≃ ((e' : Fin E) → (x' : X) → Fin (W e' x') → Bool) :=
  let e1 : ((oe : Outer) → Fin (wO oe) → Bool) ≃ ((a : Fin N) → Fin (wA a) → Bool) :=
    { toFun := fun f a k => f (eqv a) (k.cast (hwA a))
      invFun := fun g oe k =>
        let ao := eqv.symm oe
        have hw : wA ao = wO oe := (hwA ao).trans (congrArg wO (eqv.apply_symm_apply oe))
        g ao (k.cast hw.symm)
      left_inv := fun f => by
        funext oe k; dsimp only
        have hcast : ∀ (x y : Outer) (h : x = y) (hw : wO x = wO y) (k : Fin (wO y)),
            f x (k.cast hw.symm) = f y k := by rintro _ _ rfl _ _; rfl
        exact hcast _ _ (eqv.apply_symm_apply oe) (congrArg wO (eqv.apply_symm_apply oe)) k
      right_inv := fun g => by
        funext a k; dsimp only
        have hcast : ∀ (x y : Fin N) (h : x = y) (hw : wA x = wA y) (k : Fin (wA y)),
            g x (k.cast hw.symm) = g y k := by rintro _ _ rfl _ _; rfl
        exact hcast _ _ (eqv.symm_apply_apply a) (congrArg wA (eqv.symm_apply_apply a)) k }
  let e2 : ((a : Fin N) → Fin (wA a) → Bool) ≃
      ((e' : Fin E) → (x' : X) → (a : { a : Fin N // a ∈ S e' x' }) → Fin (wA a.1) → Bool) :=
    { toFun := fun g _ _ a k => g a.1 k
      invFun := fun h a k => h (he a) (hx a) ⟨a, (hS a (he a) (hx a)).mpr ⟨rfl, rfl⟩⟩ k
      left_inv := fun _ => rfl
      right_inv := fun h => by
        funext e' x' ⟨a, ha⟩ k
        rcases (hS a e' x').mp ha with ⟨h1, h2⟩
        subst h1; subst h2; rfl }
  let e3 : ((e' : Fin E) → (x' : X) → (a : { a : Fin N // a ∈ S e' x' }) → Fin (wA a.1) → Bool) ≃
      ((e' : Fin E) → (x' : X) → Fin (W e' x') → Bool) :=
    Equiv.piCongrRight fun e' => Equiv.piCongrRight fun x' =>
      finIntervalFunEquiv (S e' x') wA (hW e' x')
  (e1.trans e2).trans e3

private lemma genericOuterAssignEquiv_symm_apply {Outer X : Type*} {N E : ℕ}
    (eqv : Fin N ≃ Outer) (wO : Outer → ℕ) (wA : Fin N → ℕ)
    (hwA : ∀ a, wA a = wO (eqv a))
    (he : Fin N → Fin E) (hx : Fin N → X)
    (S : Fin E → X → Finset (Fin N))
    (hS : ∀ a e' x', a ∈ S e' x' ↔ he a = e' ∧ hx a = x')
    (W : Fin E → X → ℕ)
    (hW : ∀ e' x', (∑ a ∈ S e' x', wA a) = W e' x')
    (assign' : (e' : Fin E) → (x' : X) → Fin (W e' x') → Bool)
    (oe : Outer) (off : Fin (wO oe)) :
    let ao := eqv.symm oe
    have hlt : finIntervalOff (S (he ao) (hx ao)) wA ao + off.1 < W (he ao) (hx ao) := by
      have hw : wA ao = wO oe := (hwA ao).trans (congrArg wO (eqv.apply_symm_apply oe))
      rw [← hW (he ao) (hx ao)]
      exact finIntervalOff_add_lt (S (he ao) (hx ao)) wA ((hS ao _ _).mpr ⟨rfl, rfl⟩)
        (Nat.lt_of_lt_of_eq off.2 hw.symm)
    (genericOuterAssignEquiv eqv wO wA hwA he hx S hS W hW).symm assign' oe off =
      assign' (he ao) (hx ao) ⟨finIntervalOff (S (he ao) (hx ao)) wA ao + off.1, hlt⟩ := by
  intro ao hlt
  unfold genericOuterAssignEquiv
  dsimp only
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  dsimp only [Equiv.coe_fn_symm_mk]
  rw [piCongrRight_symm_apply, piCongrRight_symm_apply, finIntervalFunEquiv_symm_apply]
  rfl

private noncomputable def atomSet (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool) : Finset (Fin (D.numAtomOuter G sub b)) :=
  Finset.univ.filter (fun a : Fin (D.numAtomOuter G sub b) =>
    D.atomHostEdge G sub b a = e' ∧ (D.atomSrc G sub b a).2 = x')

private lemma mem_atomSet (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (a : Fin (D.numAtomOuter G sub b))
    (e' : Fin (D.E_out sub.1)) (x' : Fin (μ - ϱ) → Bool) :
    a ∈ D.atomSet G sub b e' x' ↔ D.atomHostEdge G sub b a = e' ∧ (D.atomSrc G sub b a).2 = x' := by
  simp only [atomSet, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma atomWidth_eq_postW (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (a : Fin (D.numAtomOuter G sub b)) :
    D.atomWidth G sub b a = D.postW G sub b (D.outerEquiv G sub b a).1 := rfl

private noncomputable def outerAssignEquiv (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    ((oe : D.OuterWire G sub b) → Fin (D.postW G sub b oe.1) → Bool) ≃
    ((e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) → Fin (D.width_out G sub b e' x') → Bool) :=
  genericOuterAssignEquiv (D.outerEquiv G sub b) (fun oe => D.postW G sub b oe.1)
    (D.atomWidth G sub b) (D.atomWidth_eq_postW G sub b)
    (D.atomHostEdge G sub b) (fun a => (D.atomSrc G sub b a).2)
    (D.atomSet G sub b) (D.mem_atomSet G sub b)
    (D.width_out G sub b) (D.width_out_eq_sum G sub b)

private lemma outerAssignEquiv_symm_apply (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    (assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) → Fin (D.width_out G sub b e' x') → Bool)
    (oe : D.OuterWire G sub b) (off : Fin (D.postW G sub b oe.1)) :
    let ao := (D.outerEquiv G sub b).symm oe
    let e' := D.atomHostEdge G sub b ao
    let x' := (D.atomSrc G sub b ao).2
    have hw : D.atomWidth G sub b ao = D.postW G sub b oe.1 := by
      dsimp only [atomWidth, ao]; rw [Equiv.apply_symm_apply]
    have hlt : D.atomEdgeOff G sub b ao + off.1 < D.width_out G sub b e' x' :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq off.2 hw.symm) _) (D.atomEdgeOff_add_le G sub b ao)
    (D.outerAssignEquiv G sub b).symm assign' oe off = assign' e' x' ⟨D.atomEdgeOff G sub b ao + off.1, hlt⟩ := by
  intro ao e' x' hw hlt
  have h1 := genericOuterAssignEquiv_symm_apply (D.outerEquiv G sub b) (fun oe => D.postW G sub b oe.1)
    (D.atomWidth G sub b) (D.atomWidth_eq_postW G sub b)
    (D.atomHostEdge G sub b) (fun a => (D.atomSrc G sub b a).2)
    (D.atomSet G sub b) (D.mem_atomSet G sub b)
    (D.width_out G sub b) (D.width_out_eq_sum G sub b)
    assign' oe off
  refine h1.trans (congrArg (assign' e' x') (Fin.ext ?_))
  dsimp only [finIntervalOff, atomEdgeOff, atomSet]
  refine congrArg (· + off.1) (Finset.sum_congr ?_ fun _ _ => rfl)
  ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]; rfl

private abbrev PreEdge := D.TethKey ⊕ D.HalfKey

private noncomputable instance : Fintype D.PreEdge := by dsimp only [PreEdge]; infer_instance

private def preU (sub : SubParam ϱ) (pe : D.PreEdge) : Fin H × (Fin μ → Bool) :=
  match pe with
  | Sum.inl tk => D.tethFrozen tk
  | Sum.inr hk => D.hkUEnd sub hk

private def preV (sub : SubParam ϱ) (pe : D.PreEdge) : Fin H × (Fin μ → Bool) :=
  match pe with
  | Sum.inl tk => D.tethActive tk
  | Sum.inr hk => D.hkVEnd sub hk

private def preW (pe : D.PreEdge) : ℕ :=
  match pe with
  | Sum.inl tk => D.width tk.1.1 tk.1.2
  | Sum.inr _ => b_gad * D.zUnit

private noncomputable def preIdxEquiv :
    (Σ (e : Fin E) (x : Fin μ → Bool), Fin (D.width e x)) ≃ (Σ pe : D.PreEdge, Fin (D.preW pe)) where
  toFun := fun ⟨e, x, bit⟩ =>
    if ht : D.isTether e = true then
      ⟨Sum.inl ⟨(e, x), ht, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩, bit⟩
    else
      have hact : D.isActEdge e = true := by
        have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
        cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
      let bz := b_gad * D.zUnit
      let kCnt := D.width e x / u
      have hw_eq : D.width e x = 2 * kCnt * bz := by
        have h1 := Nat.div_mul_cancel (D.hact_dvd e x hact)
        have h2 := D.two_mul_bgad_zUnit
        calc D.width e x = kCnt * u := h1.symm
          _ = kCnt * (2 * bz) := by rw [← h2]
          _ = 2 * kCnt * bz := by ring
      let qBit := bit.1 / bz; let rBit := bit.1 % bz
      have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
      have hr_lt : rBit < bz := Nat.mod_lt _ D.bgad_zUnit_pos
      let side : Bool := decide (kCnt ≤ qBit)
      let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
      have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
      ⟨Sum.inr ⟨(e, x, side, idx), hact, hidx_lt⟩, ⟨rBit, hr_lt⟩⟩
  invFun := fun p =>
    match p with
    | ⟨Sum.inl tk, bit⟩ => ⟨tk.1.1, tk.1.2, bit⟩
    | ⟨Sum.inr hk, off⟩ =>
        ⟨hk.1.1, hk.1.2.1, ⟨D.hkStartBit hk + off.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left off.2 _) (D.hkStartBit_add_le hk)⟩⟩
  left_inv := fun ⟨e, x, bit⟩ => by
    dsimp only
    by_cases ht : D.isTether e = true
    · rw [dif_pos ht]
    · rw [dif_neg ht]; dsimp only
      refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
      dsimp only [hkStartBit]
      by_cases hle : D.width e x / u ≤ bit.1 / (b_gad * D.zUnit)
      · rw [decide_eq_true hle, if_pos rfl, if_pos hle]
        have hsub : D.width e x / u + (bit.1 / (b_gad * D.zUnit) - D.width e x / u) = bit.1 / (b_gad * D.zUnit) := by omega
        rw [hsub, Nat.mul_comm, Nat.div_add_mod]
      · rw [decide_eq_false hle, if_neg Bool.false_ne_true, if_neg hle, Nat.mul_comm, Nat.div_add_mod]
  right_inv := fun p => by
    rcases p with ⟨tk | hk, off⟩
    · dsimp only; rw [dif_pos tk.2.1]
    · have hnt : D.isTether hk.1.1 ≠ true := by
        have ha := hk.2.1; dsimp only [isActEdge] at ha; dsimp only [isTether]
        cases hs : D.isFrozen (D.src hk.1.1) <;> cases hd : D.isFrozen (D.dst hk.1.1) <;> simp [hs, hd] at ha ⊢
      dsimp only; rw [dif_neg hnt]
      have hbz_pos := D.bgad_zUnit_pos
      have hoff : off.1 < b_gad * D.zUnit := off.2
      have hq : (D.hkStartBit hk + off.1) / (b_gad * D.zUnit) =
          if hk.1.2.2.1 then D.width hk.1.1 hk.1.2.1 / u + hk.1.2.2.2 else hk.1.2.2.2 := by
        dsimp only [hkStartBit]
        rw [Nat.mul_comm _ (b_gad * D.zUnit), Nat.mul_add_div hbz_pos, Nat.div_eq_of_lt hoff, add_zero]
      have hr : (D.hkStartBit hk + off.1) % (b_gad * D.zUnit) = off.1 := by
        dsimp only [hkStartBit]
        rw [Nat.mul_comm _ (b_gad * D.zUnit), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
      have hidx_ok : (if D.width hk.1.1 hk.1.2.1 / u ≤ (D.hkStartBit hk + off.1) / (b_gad * D.zUnit) then
            (D.hkStartBit hk + off.1) / (b_gad * D.zUnit) - D.width hk.1.1 hk.1.2.1 / u
          else (D.hkStartBit hk + off.1) / (b_gad * D.zUnit)) < D.width hk.1.1 hk.1.2.1 / u := by
        rw [hq]; cases hk.1.2.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt := hk.2.2; rw [if_neg (by omega)]; exact hlt
        · simp only [↓reduceIte]
          rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hk.2.2
      have hhk : (⟨(hk.1.1, hk.1.2.1,
          decide (D.width hk.1.1 hk.1.2.1 / u ≤ (D.hkStartBit hk + off.1) / (b_gad * D.zUnit)),
          if D.width hk.1.1 hk.1.2.1 / u ≤ (D.hkStartBit hk + off.1) / (b_gad * D.zUnit) then
            (D.hkStartBit hk + off.1) / (b_gad * D.zUnit) - D.width hk.1.1 hk.1.2.1 / u
          else (D.hkStartBit hk + off.1) / (b_gad * D.zUnit)), hk.2.1, hidx_ok⟩ : D.HalfKey) = hk := by
        apply Subtype.ext; dsimp only; refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [hq]; cases hs : hk.1.2.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt := hk.2.2
          rw [decide_eq_false (by omega), if_neg (by omega)]; exact Prod.ext hs.symm rfl
        · simp only [↓reduceIte]
          rw [decide_eq_true (Nat.le_add_right _ _), if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact Prod.ext hs.symm rfl
      exact Sigma.ext (congrArg Sum.inr hhk) (heq_of_eq (Fin.ext hr))

private noncomputable def preAssignEquiv :
    ((e : Fin E) → (x : Fin μ → Bool) → Fin (D.width e x) → Bool) ≃
    ((pe : D.PreEdge) → Fin (D.preW pe) → Bool) :=
  let eCur : ((e : Fin E) → (x : Fin μ → Bool) → Fin (D.width e x) → Bool) ≃
      ((Σ (e : Fin E) (x : Fin μ → Bool), Fin (D.width e x)) → Bool) :=
    { toFun := fun f p => f p.1 p.2.1 p.2.2
      invFun := fun g e x b => g ⟨e, x, b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eUncur : ((Σ pe : D.PreEdge, Fin (D.preW pe)) → Bool) ≃
      ((pe : D.PreEdge) → Fin (D.preW pe) → Bool) :=
    { toFun := fun g pe off => g ⟨pe, off⟩
      invFun := fun f p => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (eCur.trans (Equiv.arrowCongr D.preIdxEquiv (Equiv.refl Bool))).trans eUncur

private noncomputable def postAssignEquiv (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) :
    (((e : { pe : D.PreEdge // ¬(∃ t : D.PairIdx sub, pe = Sum.inr (D.pairE₁ G sub t) ∨ pe = Sum.inr (D.pairE₂ sub t)) }) →
        Fin (D.preW e.1) → Bool) ×
     (D.PairIdx sub → Fin 4 → Fin (b_gad * D.zUnit) → Bool) ×
     ((t : D.PairIdx sub) → (e8 : Fin 8) → Fin (D.bundles (D.branchEquiv sub b t) e8 * D.zUnit) → Bool)) ≃
    ((pe : D.PostEdge G sub b) → Fin (D.postW G sub b pe) → Bool) where
  toFun := fun ⟨restA, extA, intA⟩ pe =>
    match pe with
    | Sum.inl tk => restA ⟨Sum.inl tk, fun ⟨_, h⟩ => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)⟩
    | Sum.inr (Sum.inl hk) =>
        restA ⟨Sum.inr hk.1, fun ⟨t, h⟩ => hk.2 ⟨t, h.elim (fun h1 => Or.inl (Sum.inr.inj h1)) (fun h2 => Or.inr (Sum.inr.inj h2))⟩⟩
    | Sum.inr (Sum.inr (Sum.inl (t, s4))) => extA t s4
    | Sum.inr (Sum.inr (Sum.inr te)) => intA te.1.1 te.1.2
  invFun := fun postA =>
    (fun ⟨pe, hnp⟩ =>
      match pe, hnp with
      | Sum.inl tk, _ => postA (Sum.inl tk)
      | Sum.inr hk, hnp =>
          postA (Sum.inr (Sum.inl ⟨hk, fun ⟨t, h⟩ => hnp ⟨t, h.elim (fun h1 => Or.inl (congrArg Sum.inr h1)) (fun h2 => Or.inr (congrArg Sum.inr h2))⟩⟩)),
     fun t s4 => postA (Sum.inr (Sum.inr (Sum.inl (t, s4)))),
     fun t e8 off =>
       if hpos : 0 < D.bundles (D.branchEquiv sub b t) e8 then
         postA (Sum.inr (Sum.inr (Sum.inr ⟨(t, e8), hpos⟩))) off
       else
         False.elim (by
           have h0 : D.bundles (D.branchEquiv sub b t) e8 = 0 := by omega
           have hzero : D.bundles (D.branchEquiv sub b t) e8 * D.zUnit = 0 := by rw [h0, zero_mul]
           exact Nat.not_lt_zero off.1 (hzero ▸ off.2)))
  left_inv := fun ⟨restA, extA, intA⟩ => by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext ⟨pe, hnp⟩ off; rcases pe with tk | hk <;> rfl
    · funext t e8 off
      have hpos : 0 < D.bundles (D.branchEquiv sub b t) e8 := by
        by_contra hc; have h0 : D.bundles (D.branchEquiv sub b t) e8 = 0 := by omega
        have hzero : D.bundles (D.branchEquiv sub b t) e8 * D.zUnit = 0 := by rw [h0, zero_mul]
        exact Nat.not_lt_zero off.1 (hzero ▸ off.2)
      dsimp only; rw [dif_pos hpos]
  right_inv := fun postA => by
    funext pe off
    rcases pe with tk | hk | ⟨t, s4⟩ | ⟨⟨t, e8⟩, hpos⟩
    · rfl
    · rfl
    · rfl
    · dsimp only; rw [dif_pos hpos]

private lemma cellInt_empty_of_frozen (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub)) (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hf : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = true) :
    IsEmpty (D.CellIntType G sub b v' x') := by
  refine ⟨fun ⟨pe, hu, hv⟩ => ?_⟩
  rcases pe with tk | hk | ⟨t, s4⟩ | te
  · exact D.postDest_teth_ne G sub b tk (hu.trans hv.symm)
  · have h1 := D.cellOfIn_active sub b (D.hkUEnd sub hk.1).1 (D.hkUEnd sub hk.1).2 (D.hkEnd_active sub hk.1 false)
    dsimp only [postU, postDest] at hu
    change (if hf' : D.isFrozen (D.hkEnd sub hk.1 false).1 = true then _ else D.cellOfIn sub b _ _) = (v', x') at hu
    rw [dif_neg (by rw [D.hkEnd_active sub hk.1 false]; exact Bool.false_ne_true)] at hu
    rw [hu, hf] at h1; exact Bool.noConfusion h1
  · have h1 := D.siteDest_active G sub b t ⟨s4.1, Nat.lt_trans s4.2 (by decide)⟩
    dsimp only [postV, postDest] at hv
    rw [hv, hf] at h1; exact Bool.noConfusion h1
  · have h1 := D.siteDest_active G sub b te.1.1 (E_perm te.1.2).1
    dsimp only [postU, postDest] at hu
    rw [hu, hf] at h1; exact Bool.noConfusion h1

private def readOutPort (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) → Fin (D.width_out G sub b e' x') → Bool) :
    D.OutPort G sub b v' x' → Bool
  | Sum.inl ⟨e', _, bit'⟩ => assign' e' x' bit'
  | Sum.inr ⟨e', _, bit'⟩ => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit'

private def readWire (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (intA' : (ib : Fin (D.cellNumIntBundles G sub b v' x')) → Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool)
    (assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) → Fin (D.width_out G sub b e' x') → Bool) :
    ((Σ ib : Fin (D.cellNumIntBundles G sub b v' x'), Fin (D.cellIntBundleWidth G sub b v' x' ib)) ⊕
     D.OutPort G sub b v' x') → Bool
  | Sum.inl ⟨ib, off⟩ => intA' ib off
  | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
  | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit'

private lemma readWire_wireOfPostEdge (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (intA' : (ib : Fin (D.cellNumIntBundles G sub b v' x')) → Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool)
    (assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) → Fin (D.width_out G sub b e' x') → Bool)
    (pe : D.PostEdge G sub b) (isV : Bool)
    (hdest : D.postDest G sub b (D.postEnd G sub b pe isV) = (v', x'))
    (off : Fin (D.postW G sub b pe)) :
    D.readWire G sub b v' x' intA' assign' (D.wireOfPostEdge G sub b v' x' pe isV hdest off) =
      if h : D.postDest G sub b (D.postU G sub b pe) = D.postDest G sub b (D.postV G sub b pe) then
        have hu : D.postDest G sub b (D.postU G sub b pe) = (v', x') := by
          dsimp only [postEnd] at hdest; cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdest
          · exact hdest
          · exact h.trans hdest
        let ib := (D.cellIntEquiv G sub b v' x').symm ⟨pe, hu, h.symm.trans hu⟩
        have hib : D.cellIntBundleWidth G sub b v' x' ib = D.postW G sub b pe := by
          dsimp only [cellIntBundleWidth, ib]; rw [Equiv.apply_symm_apply]
        intA' ib (off.cast hib.symm)
      else
        (D.outerAssignEquiv G sub b).symm assign' ⟨pe, h⟩ off := by
  dsimp only [wireOfPostEdge]
  by_cases hne : D.postDest G sub b (D.postU G sub b pe) ≠ D.postDest G sub b (D.postV G sub b pe)
  · rw [dif_pos hne, dif_neg hne]
    rw [D.outerAssignEquiv_symm_apply G sub b assign' ⟨pe, hne⟩ off]
    set ao := (D.outerEquiv G sub b).symm ⟨pe, hne⟩
    have hao_eq : (D.outerEquiv G sub b ao).1 = pe := by simp [ao]
    set e' := D.atomHostEdge G sub b ao
    have hsp := D.atomHostEdge_spec G sub b ao
    by_cases his : isV = true
    · rw [dif_pos his]; dsimp only [readWire]
      have hdst_eq : D.atomDst G sub b ao = (v', x') := by
        dsimp only [atomDst]; rw [hao_eq]; simpa [postEnd, his] using hdest
      have hx_eq : xorVec x' (D.shift_out sub.1 e') = (D.atomSrc G sub b ao).2 := by
        have hx' : x' = (D.atomDst G sub b ao).2 := (congrArg Prod.snd hdst_eq).symm
        rw [hx', hsp.2.2, xorVec_self_right]
      generalize_proofs pf1 pf2
      revert pf1; rw [hx_eq]; intro pf1; rfl
    · rw [dif_neg his]; dsimp only [readWire]
      have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
        dsimp only [atomSrc]; rw [hao_eq]; simpa [postEnd, his] using hdest
      have hx_eq : x' = (D.atomSrc G sub b ao).2 := (congrArg Prod.snd hsrc_eq).symm
      generalize_proofs pf1 pf2
      revert pf1; rw [hx_eq]; intro pf1; rfl
  · have heq : D.postDest G sub b (D.postU G sub b pe) = D.postDest G sub b (D.postV G sub b pe) :=
      Classical.not_not.mp hne
    rw [dif_neg hne, dif_pos heq]; rfl

private noncomputable def postTab (G : SRGreedy D) (sub : SubParam ϱ) (b : Fin (numGad ^ D.numPairs sub))
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (pv : D.PostVert sub)
    (rSrc : (pe : D.PostEdge G sub b) → D.postU G sub b pe = pv → Fin (D.postW G sub b pe) → Bool)
    (rDst : (pe : D.PostEdge G sub b) → D.postV G sub b pe = pv → Fin (D.postW G sub b pe) → Bool) : K :=
  match pv, rSrc, rDst with
  | Sum.inl (v, x), rSrc, rDst =>
      if hf : D.isFrozen v = true then
        let readOut (e : Fin E) (he : D.src e = v) (bit : Fin (D.width e x)) : Bool :=
          have hteth : D.isTether e = true := by
            have hno := D.hnoFF e; rw [← he] at hf; dsimp only [isTether]
            cases hd : D.isFrozen (D.dst e)
            · rw [hf]; rfl
            · exact absurd ⟨hf, hd⟩ hno
          let tk : D.TethKey := ⟨(e, x), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
          rSrc (Sum.inl tk) (by dsimp only [postU, tethFrozen, tk]; rw [he, hf, if_pos rfl]) bit
        let readIn (e : Fin E) (he : D.dst e = v) (bit : Fin (D.width e (xorVec x (D.shift e)))) : Bool :=
          have hsf : D.isFrozen (D.src e) = false := by
            have hno := D.hnoFF e; rw [← he] at hf
            cases hs : D.isFrozen (D.src e)
            · rfl
            · exact absurd ⟨hs, hf⟩ hno
          have hteth : D.isTether e = true := by dsimp only [isTether]; rw [hsf, he, hf]; rfl
          let tk : D.TethKey := ⟨(e, xorVec x (D.shift e)), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
          rSrc (Sum.inl tk) (by dsimp only [postU, tethFrozen, tk]; rw [hsf, if_neg Bool.false_ne_true, he, xorVec_self_right]) bit
        table v x (ext v x) readOut readIn
      else
        have ha : D.isFrozen v = false := Bool.eq_false_iff.mpr hf
        let readOut (e : Fin E) (he : D.src e = v) (bit : Fin (D.width e x)) : Bool :=
          let res := D.activePortPostEdge G sub b v x ha e false he bit
          if his : res.2.1 = true then
            rDst res.1 (by have h := res.2.2.1; dsimp only [postEnd] at h; rwa [if_pos his] at h) res.2.2.2
          else
            rSrc res.1 (by have h := res.2.2.1; dsimp only [postEnd] at h; rwa [if_neg his] at h) res.2.2.2
        let readIn (e : Fin E) (he : D.dst e = v) (bit : Fin (D.width e (xorVec x (D.shift e)))) : Bool :=
          let res := D.activePortPostEdge G sub b v x ha e true he bit
          if his : res.2.1 = true then
            rDst res.1 (by have h := res.2.2.1; dsimp only [postEnd] at h; rwa [if_pos his] at h) res.2.2.2
          else
            rSrc res.1 (by have h := res.2.2.1; dsimp only [postEnd] at h; rwa [if_neg his] at h) res.2.2.2
        table v x (fun _ => false) readOut readIn
  | Sum.inr (t, s), rSrc, rDst =>
      ι (gadTab (D.branchEquiv sub b t) s fun p =>
        match D.sitePortDecode (D.branchEquiv sub b t) s p with
        | Sum.inl ⟨hs4, off⟩ =>
            rDst (Sum.inr (Sum.inr (Sum.inl (t, ⟨s.1, hs4⟩)))) rfl off
        | Sum.inr ⟨e8, hinc, hpos, off⟩ =>
            if h2 : (E_perm e8).2 = s then
              rDst (Sum.inr (Sum.inr (Sum.inr ⟨(t, e8), hpos⟩))) (by dsimp only [postV]; rw [h2]) off
            else
              rSrc (Sum.inr (Sum.inr (Sum.inr ⟨(t, e8), hpos⟩))) (by dsimp only [postU]; rw [hinc.resolve_right h2]) off)

private def preTab (sub : SubParam ϱ)
    {K : Type} [Field K]
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (vx : Fin H × (Fin μ → Bool))
    (rSrc : (pe : D.PreEdge) → D.preU sub pe = vx → Fin (D.preW pe) → Bool)
    (rDst : (pe : D.PreEdge) → D.preV sub pe = vx → Fin (D.preW pe) → Bool) : K :=
  let readPort (e : Fin E) (isDst : Bool)
      (he : if isDst then D.dst e = vx.1 else D.src e = vx.1)
      (bit : Fin (D.width e (if isDst then xorVec vx.2 (D.shift e) else vx.2))) : Bool :=
    let xE := if isDst then xorVec vx.2 (D.shift e) else vx.2
    if ht : D.isTether e = true then
      let tk : D.TethKey := ⟨(e, xE), ht, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
      if hf : D.isFrozen vx.1 = true then
        rSrc (Sum.inl tk) (by
          dsimp only [preU, tethFrozen, tk, xE]
          cases isDst
          · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [he, hf, if_pos rfl]
          · simp only [↓reduceIte] at he ⊢
            have hsf : D.isFrozen (D.src e) = false := by
              have hno := D.hnoFF e; rw [← he] at hf
              cases hs : D.isFrozen (D.src e) <;> [rfl; exact absurd ⟨hs, hf⟩ hno]
            rw [hsf, if_neg Bool.false_ne_true, he, xorVec_self_right]) bit
      else
        have ha : D.isFrozen vx.1 = false := Bool.eq_false_iff.mpr hf
        rDst (Sum.inl tk) (by
          dsimp only [preV, tethActive, tk, xE]
          cases isDst
          · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [he, ha, if_neg Bool.false_ne_true]
          · simp only [↓reduceIte] at he ⊢
            have hsf : D.isFrozen (D.src e) = true := by
              dsimp only [isTether] at ht; rw [he, ha] at ht
              cases hs : D.isFrozen (D.src e) <;> simp [hs] at ht ⊢
            rw [hsf, if_pos rfl, he, xorVec_self_right]) bit
    else
      have hact : D.isActEdge e = true := by
        have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
        cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
      let bz := b_gad * D.zUnit; let kCnt := D.width e xE / u
      have hw_eq : D.width e xE = 2 * kCnt * bz := by
        have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact)
        have h2 := D.two_mul_bgad_zUnit
        calc D.width e xE = kCnt * u := h1.symm
          _ = kCnt * (2 * bz) := by rw [← h2]
          _ = 2 * kCnt * bz := by ring
      let qBit := bit.1 / bz; let rBit := bit.1 % bz
      have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
      have hr_lt : rBit < bz := Nat.mod_lt _ D.bgad_zUnit_pos
      let side : Bool := decide (kCnt ≤ qBit)
      let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
      have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
      let hk : D.HalfKey := ⟨(e, xE, side, idx), hact, hidx_lt⟩
      let isV : Bool := xor isDst (xor (D.hkOwnerThick sub hk) side)
      have hside_eq : D.hkEndSide sub hk isV = isDst := by
        dsimp only [hkEndSide, isV, hk]
        generalize D.hkOwnerThick sub ⟨(e, xE, side, idx), hact, hidx_lt⟩ = th
        cases isDst <;> cases th <;> cases side <;> rfl
      have hend_eq : D.hkEnd sub hk isV = vx := by
        rw [D.hkEnd_spec, hside_eq]; dsimp only [hk, xE]
        cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
        · exact Prod.ext he rfl
        · rw [xorVec_self_right]; exact Prod.ext he rfl
      if hisV : isV = true then
        rDst (Sum.inr hk) (by dsimp only [preV]; dsimp only [hkEnd] at hend_eq; rwa [if_pos hisV] at hend_eq) ⟨rBit, hr_lt⟩
      else
        rSrc (Sum.inr hk) (by dsimp only [preU]; dsimp only [hkEnd] at hend_eq; rwa [if_neg hisV] at hend_eq) ⟨rBit, hr_lt⟩
  table vx.1 vx.2 (ext vx.1 vx.2) (fun e he bit => readPort e false he bit) (fun e he bit => readPort e true he bit)

private lemma step_orig_to_pre (sub : SubParam ϱ)
    {K : Type} [Field K]
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool) :
    (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (D.width e x) → Bool,
      ∏ v : Fin H, ∏ x : Fin μ → Bool,
        table v x (ext v x) (fun e _ bit => assign e x bit) (fun e _ bit => assign e (xorVec x (D.shift e)) bit)) =
    ∑ preA : (pe : D.PreEdge) → Fin (D.preW pe) → Bool,
      ∏ vx : Fin H × (Fin μ → Bool),
        D.preTab sub extDeg table ext vx (fun pe _ off => preA pe off) (fun pe _ off => preA pe off) := by
  refine Fintype.sum_equiv D.preAssignEquiv _ _ fun assign => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun x _ => ?_
  have hbit : ∀ (e : Fin E) (xE : Fin μ → Bool) (bit : Fin (D.width e xE)),
      (if ht : D.isTether e = true then
        D.preAssignEquiv assign (Sum.inl ⟨(e, xE), ht, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩) bit
      else
        have hact : D.isActEdge e = true := by
          have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
          cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
        let bz := b_gad * D.zUnit; let kCnt := D.width e xE / u
        have hw_eq : D.width e xE = 2 * kCnt * bz := by
          have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact); have h2 := D.two_mul_bgad_zUnit
          calc D.width e xE = kCnt * u := h1.symm
            _ = kCnt * (2 * bz) := by rw [← h2]
            _ = 2 * kCnt * bz := by ring
        let qBit := bit.1 / bz; let rBit := bit.1 % bz
        have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
        have hr_lt : rBit < bz := Nat.mod_lt _ D.bgad_zUnit_pos
        let side : Bool := decide (kCnt ≤ qBit)
        let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
        have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
        D.preAssignEquiv assign (Sum.inr ⟨(e, xE, side, idx), hact, hidx_lt⟩) ⟨rBit, hr_lt⟩) =
      assign e xE bit := by
    intro e xE bit
    by_cases ht : D.isTether e = true
    · rw [dif_pos ht]; rfl
    · rw [dif_neg ht]
      change assign e xE ⟨D.hkStartBit _ + bit.1 % (b_gad * D.zUnit), _⟩ = assign e xE bit
      congr 1; apply Fin.ext; dsimp only [hkStartBit]
      by_cases hle : D.width e xE / u ≤ bit.1 / (b_gad * D.zUnit)
      · rw [decide_eq_true hle, if_pos rfl, if_pos hle]
        have hsub : D.width e xE / u + (bit.1 / (b_gad * D.zUnit) - D.width e xE / u) = bit.1 / (b_gad * D.zUnit) := by omega
        rw [hsub, Nat.mul_comm, Nat.div_add_mod]
      · rw [decide_eq_false hle, if_neg Bool.false_ne_true, if_neg hle, Nat.mul_comm, Nat.div_add_mod]
  have hdite_same : ∀ (p : Prop) (d : Decidable p) (y : Bool),
      @dite Bool p d (fun _ => y) (fun _ => y) = y := fun _ d _ => by cases d <;> rfl
  congr 1
  · funext e he bit; dsimp only [preTab]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ht : D.isTether e = true
    · rw [dif_pos ht]; by_cases hf : D.isFrozen v = true
      · rw [dif_pos hf]; have h := hbit e x bit; rw [dif_pos ht] at h; exact h.symm
      · rw [dif_neg hf]; have h := hbit e x bit; rw [dif_pos ht] at h; exact h.symm
    · rw [dif_neg ht, hdite_same]; have h := hbit e x bit; rw [dif_neg ht] at h; exact h.symm
  · funext e he bit; dsimp only [preTab]
    simp only [↓reduceIte]
    by_cases ht : D.isTether e = true
    · rw [dif_pos ht]; by_cases hf : D.isFrozen v = true
      · rw [dif_pos hf]; have h := hbit e (xorVec x (D.shift e)) bit; rw [dif_pos ht] at h; exact h.symm
      · rw [dif_neg hf]; have h := hbit e (xorVec x (D.shift e)) bit; rw [dif_pos ht] at h; exact h.symm
    · rw [dif_neg ht, hdite_same]; have h := hbit e (xorVec x (D.shift e)) bit; rw [dif_neg ht] at h; exact h.symm

private lemma step_pre_to_post_port (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    (restA : (e : { pe : D.PreEdge // ¬∃ t : D.PairIdx sub, pe = Sum.inr (D.pairE₁ G sub t) ∨ pe = Sum.inr (D.pairE₂ sub t) }) → Fin (D.preW e.1) → Bool)
    (extA : D.PairIdx sub → Fin 4 → Fin (b_gad * D.zUnit) → Bool)
    (intA : (t : D.PairIdx sub) → (e8 : Fin 8) → Fin (D.bundles (D.branchEquiv sub b t) e8 * D.zUnit) → Bool)
    (v : Fin H) (x : Fin μ → Bool) (ha : D.isFrozen v = false)
    (e : Fin E) (isDst : Bool) (he : if isDst then D.dst e = v else D.src e = v)
    (bit : Fin (D.width e (if isDst then xorVec x (D.shift e) else x))) :
    let readSrc (pe : D.PreEdge) (off : Fin (D.preW pe)) : Bool :=
      if h1 : ∃ t, pe = Sum.inr (D.pairE₁ G sub t) then
        extA h1.choose 0 (off.cast (by rw [h1.choose_spec]; rfl))
      else if h2 : ∃ t, pe = Sum.inr (D.pairE₂ sub t) then
        extA h2.choose 2 (off.cast (by rw [h2.choose_spec]; rfl))
      else restA ⟨pe, fun ⟨t, h⟩ => h.elim (fun he' => h1 ⟨t, he'⟩) (fun he' => h2 ⟨t, he'⟩)⟩ off
    let readDst (pe : D.PreEdge) (off : Fin (D.preW pe)) : Bool :=
      if h1 : ∃ t, pe = Sum.inr (D.pairE₁ G sub t) then
        extA h1.choose 1 (off.cast (by rw [h1.choose_spec]; rfl))
      else if h2 : ∃ t, pe = Sum.inr (D.pairE₂ sub t) then
        extA h2.choose 3 (off.cast (by rw [h2.choose_spec]; rfl))
      else restA ⟨pe, fun ⟨t, h⟩ => h.elim (fun he' => h1 ⟨t, he'⟩) (fun he' => h2 ⟨t, he'⟩)⟩ off
    let xE := if isDst then xorVec x (D.shift e) else x
    let res := D.activePortPostEdge G sub b v x ha e isDst he bit
    (if ht : D.isTether e = true then
      readDst (Sum.inl ⟨(e, xE), ht, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩) bit
    else
      have hact : D.isActEdge e = true := by
        have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
        cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
      let bz := b_gad * D.zUnit; let kCnt := D.width e xE / u
      have hw_eq : D.width e xE = 2 * kCnt * bz := by
        have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact); have h2 := D.two_mul_bgad_zUnit
        calc D.width e xE = kCnt * u := h1.symm
          _ = kCnt * (2 * bz) := by rw [← h2]
          _ = 2 * kCnt * bz := by ring
      let qBit := bit.1 / bz; let rBit := bit.1 % bz
      have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
      have hr_lt : rBit < bz := Nat.mod_lt _ D.bgad_zUnit_pos
      let side : Bool := decide (kCnt ≤ qBit)
      let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
      have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
      let hk : D.HalfKey := ⟨(e, xE, side, idx), hact, hidx_lt⟩
      let isV : Bool := xor isDst (xor (D.hkOwnerThick sub hk) side)
      if isV = true then readDst (Sum.inr hk) ⟨rBit, hr_lt⟩ else readSrc (Sum.inr hk) ⟨rBit, hr_lt⟩) =
    (D.postAssignEquiv G sub b (restA, extA, intA)) res.1 res.2.2.2 := by
  intro readSrc readDst xE res
  have happly : ∀ (p q : (pe : D.PostEdge G sub b) ×' (isV : Bool) ×'
      (_ : D.postEnd G sub b pe isV = Sum.inl (v, x)) ×' Fin (D.postW G sub b pe)),
      p = q →
      (D.postAssignEquiv G sub b (restA, extA, intA)) p.1 p.2.2.2 =
      (D.postAssignEquiv G sub b (restA, extA, intA)) q.1 q.2.2.2 := by
    rintro _ _ rfl; rfl
  by_cases ht : D.isTether e = true
  · rw [dif_pos ht]
    have hres : res = ⟨Sum.inl ⟨(e, xE), ht, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩, true,
        (by
          dsimp only [postEnd, postV, tethActive, xE]
          cases isDst
          · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [he, ha, if_neg Bool.false_ne_true]
          · simp only [↓reduceIte] at he ⊢
            have hsf : D.isFrozen (D.src e) = true := by
              dsimp only [isTether] at ht; rw [he, ha] at ht
              cases hs : D.isFrozen (D.src e) <;> simp [hs] at ht ⊢
            rw [hsf, if_pos rfl, he, xorVec_self_right]), bit⟩ := by
      dsimp only [res, activePortPostEdge]; rw [dif_pos ht]
    rw [happly _ _ hres]
    dsimp only [readDst, postAssignEquiv]
    rw [dif_neg (by rintro ⟨_, h⟩; cases h), dif_neg (by rintro ⟨_, h⟩; cases h)]; rfl
  · rw [dif_neg ht]
    have hact : D.isActEdge e = true := by
      have hno := D.hnoFF e; dsimp only [isTether] at ht; dsimp only [isActEdge]
      cases hs : D.isFrozen (D.src e) <;> cases hd : D.isFrozen (D.dst e) <;> simp [hs, hd] at ht hno ⊢
    let bz := b_gad * D.zUnit
    let kCnt := D.width e xE / u
    have hw_eq : D.width e xE = 2 * kCnt * bz := by
      have h1 := Nat.div_mul_cancel (D.hact_dvd e xE hact)
      have h2 := D.two_mul_bgad_zUnit
      calc D.width e xE = kCnt * u := h1.symm
        _ = kCnt * (2 * bz) := by rw [← h2]
        _ = 2 * kCnt * bz := by ring
    let qBit := bit.1 / bz; let rBit := bit.1 % bz
    have hq_lt : qBit < 2 * kCnt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw_eq]; exact bit.2)
    have hr_lt : rBit < bz := Nat.mod_lt _ D.bgad_zUnit_pos
    let side : Bool := decide (kCnt ≤ qBit)
    let idx : ℕ := if kCnt ≤ qBit then qBit - kCnt else qBit
    have hidx_lt : idx < kCnt := by dsimp only [idx]; split_ifs <;> omega
    let hk : D.HalfKey := ⟨(e, xE, side, idx), hact, hidx_lt⟩
    let isV : Bool := xor isDst (xor (D.hkOwnerThick sub hk) side)
    have hside_eq : D.hkEndSide sub hk isV = isDst := by
      dsimp only [hkEndSide, isV, hk]
      generalize D.hkOwnerThick sub ⟨(e, xE, side, idx), hact, hidx_lt⟩ = th
      cases isDst <;> cases th <;> cases side <;> rfl
    have hend_eq : D.hkEnd sub hk isV = (v, x) := by
      rw [D.hkEnd_spec, hside_eq]; dsimp only [hk, xE]
      cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
      · exact Prod.ext he rfl
      · rw [xorVec_self_right]; exact Prod.ext he rfl
    by_cases hp : D.isPaired G sub hk
    · let t := hp.choose; have ht_eq := hp.choose_spec
      let s4 : Fin 4 := if hk = D.pairE₁ G sub t then if isV then 1 else 0 else if isV then 3 else 2
      have hres : res = ⟨Sum.inr (Sum.inr (Sum.inl (t, s4))), false,
          (by
            dsimp only [postEnd, postU, s4]; rw [← hend_eq]
            by_cases h1 : hk = D.pairE₁ G sub t
            · rw [if_pos h1]; cases his : isV <;> simp [pairExtHK, h1]
            · have h2 : hk = D.pairE₂ sub t := ht_eq.resolve_left h1
              rw [if_neg h1]; cases his : isV <;> simp [pairExtHK, h2]), ⟨rBit, hr_lt⟩⟩ := by
        dsimp only [res, activePortPostEdge]; rw [dif_neg ht, dif_pos hp]
      rw [happly _ _ hres]
      dsimp only [readSrc, readDst, postAssignEquiv]
      have hcast_ext : ∀ (t1 t2 : D.PairIdx sub) (_ : t1 = t2) (s4' : Fin 4)
          (hc : b_gad * D.zUnit = b_gad * D.zUnit) (off : Fin (b_gad * D.zUnit)),
          extA t1 s4' (off.cast hc) = extA t2 s4' off := by
        rintro _ _ rfl _ _ _; rfl
      by_cases h1 : hk = D.pairE₁ G sub t
      · have hex1 : ∃ t', (Sum.inr hk : D.PreEdge) = Sum.inr (D.pairE₁ G sub t') := ⟨t, congrArg Sum.inr h1⟩
        have hch' : hex1.choose = t := D.pairE₁_inj G sub ((Sum.inr.inj hex1.choose_spec).symm.trans h1)
        by_cases his : isV = true
        · rw [if_pos his, dif_pos hex1]; dsimp only [s4]; rw [if_pos h1, if_pos his]; exact hcast_ext _ _ hch' _ _ _
        · rw [if_neg his, dif_pos hex1]; dsimp only [s4]; rw [if_pos h1, if_neg his]; exact hcast_ext _ _ hch' _ _ _
      · have h2 : hk = D.pairE₂ sub t := ht_eq.resolve_left h1
        have hnex1 : ¬∃ t', (Sum.inr hk : D.PreEdge) = Sum.inr (D.pairE₁ G sub t') := by
          rintro ⟨t', he'⟩; exact D.pairE_disj G sub t' t ((Sum.inr.inj he').symm.trans h2)
        have hex2 : ∃ t', (Sum.inr hk : D.PreEdge) = Sum.inr (D.pairE₂ sub t') := ⟨t, congrArg Sum.inr h2⟩
        have hch' : hex2.choose = t := D.pairE₂_inj sub ((Sum.inr.inj hex2.choose_spec).symm.trans h2)
        by_cases his : isV = true
        · rw [if_pos his, dif_neg hnex1, dif_pos hex2]; dsimp only [s4]; rw [if_neg h1, if_pos his]; exact hcast_ext _ _ hch' _ _ _
        · rw [if_neg his, dif_neg hnex1, dif_pos hex2]; dsimp only [s4]; rw [if_neg h1, if_neg his]; exact hcast_ext _ _ hch' _ _ _
    · have hres : res = ⟨Sum.inr (Sum.inl ⟨hk, hp⟩), isV,
          (by
            dsimp only [postEnd, postU, postV, hkEnd] at hend_eq ⊢
            by_cases his : isV = true
            · rw [if_pos his] at hend_eq ⊢; exact congrArg Sum.inl hend_eq
            · rw [if_neg his] at hend_eq ⊢; exact congrArg Sum.inl hend_eq),
          ⟨rBit, hr_lt⟩⟩ := by
        dsimp only [res, activePortPostEdge]; rw [dif_neg ht, dif_neg hp]
      rw [happly _ _ hres]
      dsimp only [readSrc, readDst, postAssignEquiv]
      have hnex1 : ¬∃ t', (Sum.inr hk : D.PreEdge) = Sum.inr (D.pairE₁ G sub t') := by
        rintro ⟨t', he'⟩; exact hp ⟨t', Or.inl (Sum.inr.inj he')⟩
      have hnex2 : ¬∃ t', (Sum.inr hk : D.PreEdge) = Sum.inr (D.pairE₂ sub t') := by
        rintro ⟨t', he'⟩; exact hp ⟨t', Or.inr (Sum.inr.inj he')⟩
      by_cases his : isV = true
      · rw [if_pos his, dif_neg hnex1, dif_neg hnex2]; rfl
      · rw [if_neg his, dif_neg hnex1, dif_neg hnex2]; rfl

private lemma fintype_sum_equiv_any {α β M : Type*} [AddCommMonoid M]
    (iα : Fintype α) (iβ : Fintype β) (e : α ≃ β) (f : α → M) (g : β → M)
    (h : ∀ x, f x = g (e x)) :
    @Finset.sum α M _ iα.elems f = @Finset.sum β M _ iβ.elems g :=
  @Fintype.sum_equiv α β M iα iβ _ e f g h

private lemma fintype_sum_prod_congr_any {α β M : Type*} [CommSemiring M]
    (iα1 iα2 : Fintype α) (iβ1 iβ2 : Fintype β) (f g : α → β → M)
    (hfg : ∀ a b, f a b = g a b) :
    @Finset.sum α M _ iα1.elems (fun a => @Finset.prod β M _ iβ1.elems (f a)) =
    @Finset.sum α M _ iα2.elems (fun a => @Finset.prod β M _ iβ2.elems (g a)) := by
  cases Subsingleton.elim iα1 iα2; cases Subsingleton.elim iβ1 iβ2
  exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => hfg a b

private lemma fintype_sum_eq_any {α M : Type*} [AddCommMonoid M]
    (i1 i2 : Fintype α) (f : α → M) :
    @Finset.sum α M _ i1.elems f = @Finset.sum α M _ i2.elems f := by
  cases Subsingleton.elim i1 i2; rfl

private lemma fintype_prod_eq_any {α M : Type*} [CommMonoid M]
    (i1 i2 : Fintype α) (f : α → M) :
    @Finset.prod α M _ i1.elems f = @Finset.prod α M _ i2.elems f := by
  cases Subsingleton.elim i1 i2; rfl

private lemma fintype_sum3_eq_prod {A B C M : Type*} [AddCommMonoid M]
    (iA : Fintype A) (iB : Fintype B) (iC : Fintype C) (f : A → B → C → M) :
    @Finset.sum A M _ iA.elems (fun a =>
      @Finset.sum B M _ iB.elems (fun b =>
        @Finset.sum C M _ iC.elems (fun c => f a b c))) =
    @Finset.sum (A × B × C) M _ (@instFintypeProd A (B × C) iA (@instFintypeProd B C iB iC)).elems
      (fun p => f p.1 p.2.1 p.2.2) := by
  show ∑ a ∈ iA.elems, ∑ b ∈ iB.elems, ∑ c ∈ iC.elems, f a b c =
    ∑ p ∈ iA.elems ×ˢ (iB.elems ×ˢ iC.elems), f p.1 p.2.1 p.2.2
  simp only [Finset.sum_product]

private lemma step_pre_to_post_prod (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (hext : ∀ v x, D.isFrozen v = false → extDeg v x = 0)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (restA : (e : { pe : D.PreEdge // ¬∃ t : D.PairIdx sub, pe = Sum.inr (D.pairE₁ G sub t) ∨ pe = Sum.inr (D.pairE₂ sub t) }) → Fin (D.preW e.1) → Bool)
    (extA : D.PairIdx sub → Fin 4 → Fin (b_gad * D.zUnit) → Bool)
    (intA : (t : D.PairIdx sub) → (e8 : Fin 8) → Fin (D.bundles (D.branchEquiv sub b t) e8 * D.zUnit) → Bool) :
    (∏ vx : Fin H × (Fin μ → Bool),
      D.preTab sub extDeg table ext vx
        (fun e _ off =>
          if h1 : ∃ t, e = Sum.inr (D.pairE₁ G sub t) then
            extA h1.choose 0 (off.cast ((congrArg D.preW h1.choose_spec).trans (show D.preW (Sum.inr _) = b_gad * D.zUnit from rfl)))
          else if h2 : ∃ t, e = Sum.inr (D.pairE₂ sub t) then
            extA h2.choose 2 (off.cast ((congrArg D.preW h2.choose_spec).trans (show D.preW (Sum.inr _) = b_gad * D.zUnit from rfl)))
          else restA ⟨e, fun ⟨t, h⟩ => h.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ off)
        (fun e _ off =>
          if h1 : ∃ t, e = Sum.inr (D.pairE₁ G sub t) then
            extA h1.choose 1 (off.cast ((congrArg D.preW h1.choose_spec).trans (show D.preW (Sum.inr _) = b_gad * D.zUnit from rfl)))
          else if h2 : ∃ t, e = Sum.inr (D.pairE₂ sub t) then
            extA h2.choose 3 (off.cast ((congrArg D.preW h2.choose_spec).trans (show D.preW (Sum.inr _) = b_gad * D.zUnit from rfl)))
          else restA ⟨e, fun ⟨t, h⟩ => h.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ off)) *
    (∏ t : D.PairIdx sub, ∏ s : Fin 6,
      let extVec : Fin (if s.1 < 4 then b_gad * D.zUnit else 0) → Bool := fun j =>
        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
      let slice (e8 : Fin 8) : Fin (if (E_perm e8).1 = s ∨ (E_perm e8).2 = s then D.bundles (D.branchEquiv sub b t) e8 * D.zUnit else 0) → Bool :=
        if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
          fun j => intA t e8 (j.cast (if_pos h))
        else fun _ => false
      ι (gadTab (D.branchEquiv sub b t) s
        (Fin.append extVec
          (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
            (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
              (Fin.append (slice 6) (slice 7))))))))))) =
    ∏ pv : D.PostVert sub,
      D.postTab G sub b ι extDeg table ext gadTab pv
        (fun pe _ off => D.postAssignEquiv G sub b (restA, extA, intA) pe off)
        (fun pe _ off => D.postAssignEquiv G sub b (restA, extA, intA) pe off) := by
  refine Eq.trans ?_ (fintype_prod_eq_any (@instFintypeSum _ _ _ (@instFintypeProd _ _ _ _)) _ _)
  change _ = ∏ pv : (Fin H × (Fin μ → Bool)) ⊕ (D.PairIdx sub × Fin 6), _
  rw [Fintype.prod_sum_type]
  have hdite_same : ∀ (p : Prop) (d : Decidable p) (y : Bool),
      @dite Bool p d (fun _ => y) (fun _ => y) = y := fun _ d _ => by cases d <;> rfl
  refine congr_arg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun ⟨v, x⟩ _ => ?_
    dsimp only [postTab, preTab]
    by_cases hf : D.isFrozen v = true
    · rw [dif_pos hf]
      congr 1
      · funext e he bit
        have ht : D.isTether e = true := by
          have hno := D.hnoFF e; rw [← he] at hf; dsimp only [isTether]
          cases hd : D.isFrozen (D.dst e)
          · rw [hf]; rfl
          · exact absurd ⟨hf, hd⟩ hno
        rw [dif_pos ht, dif_pos hf]
        rw [dif_neg (by rintro ⟨_, h⟩; cases h), dif_neg (by rintro ⟨_, h⟩; cases h)]; rfl
      · funext e he bit
        have hsf : D.isFrozen (D.src e) = false := by
          have hno := D.hnoFF e; rw [← he] at hf
          cases hs : D.isFrozen (D.src e) <;> [rfl; exact absurd ⟨hs, hf⟩ hno]
        have ht : D.isTether e = true := by dsimp only [isTether]; rw [hsf, he, hf]; rfl
        rw [dif_pos ht, dif_pos hf]
        rw [dif_neg (by rintro ⟨_, h⟩; cases h), dif_neg (by rintro ⟨_, h⟩; cases h)]; rfl
    · rw [dif_neg hf]
      have ha : D.isFrozen v = false := Bool.eq_false_iff.mpr hf
      have hext0 : ext v x = fun _ => false := funext fun j => Fin.elim0 (j.cast (hext v x ha))
      rw [hext0]
      congr 1
      · funext e he bit
        have h := D.step_pre_to_post_port G sub b restA extA intA v x ha e false he bit
        dsimp only at h ⊢
        rw [hdite_same]
        by_cases ht : D.isTether e = true
        · rw [dif_pos ht, dif_neg hf]; rw [dif_pos ht] at h; exact h
        · rw [dif_neg ht]; rw [dif_neg ht] at h; exact h
      · funext e he bit
        have h := D.step_pre_to_post_port G sub b restA extA intA v x ha e true he bit
        dsimp only at h ⊢
        rw [hdite_same]
        by_cases ht : D.isTether e = true
        · rw [dif_pos ht, dif_neg hf]; rw [dif_pos ht] at h; exact h
        · rw [dif_neg ht]; rw [dif_neg ht] at h; exact h
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun s _ => ?_
    dsimp only [postTab]; congr 2; funext p
    rw [D.sitePortDecode_append (D.branchEquiv sub b t) s (extA t) (intA t) p]
    cases D.sitePortDecode (D.branchEquiv sub b t) s p with
    | inl u => rfl
    | inr u => rcases u with ⟨e8, hinc, hpos, off⟩; dsimp only; rw [hdite_same]; rfl

private lemma step_pre_to_post (G : SRGreedy D) (sub : SubParam ϱ)
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (hext : ∀ v x, D.isFrozen v = false → extDeg v x = 0)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (hgad_id : ∀ (K' : Type) [Field K'] (ι' : k →+* K') (xA xB xC xD : Fin (b_gad * D.zUnit) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (D.bundles γ e * D.zUnit) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (if v.1 < 4 then b_gad * D.zUnit else 0) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (if (E_perm e).1 = v ∨ (E_perm e).2 = v then D.bundles γ e * D.zUnit else 0) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι' (gadTab γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K') else 0) :
    (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (D.width e x) → Bool,
      ∏ v : Fin H, ∏ x : Fin μ → Bool,
        table v x (ext v x) (fun e _ bit => assign e x bit) (fun e _ bit => assign e (xorVec x (D.shift e)) bit)) =
    ∑ b : Fin (numGad ^ D.numPairs sub),
      ∑ postA : (pe : D.PostEdge G sub b) → Fin (D.postW G sub b pe) → Bool,
        ∏ pv : D.PostVert sub,
          D.postTab G sub b ι extDeg table ext gadTab pv
            (fun pe _ off => postA pe off) (fun pe _ off => postA pe off) := by
  rw [D.step_orig_to_pre sub extDeg table ext]
  have hpss := parallel_six_sites_subst D.zUnit_pos gadTab hgad_id K ι (D.preU sub) (D.preV sub) D.preW
    (D.preTab sub extDeg table ext)
    (fun t => Sum.inr (D.pairE₁ G sub t)) (fun t => Sum.inr (D.pairE₂ sub t))
    (fun _ => ⟨rfl, rfl⟩)
    (fun t1 t2 h => D.pairE_disj G sub t1 t2 (Sum.inr.inj h))
    (fun t1 t2 h => D.pairE₁_inj G sub (Sum.inr.inj h))
    (fun t1 t2 h => D.pairE₂_inj sub (Sum.inr.inj h))
  refine (fintype_sum_eq_any _ _ _).trans (hpss.trans ?_)
  symm
  refine fintype_sum_equiv_any _ _ (D.branchEquiv sub) _ _ fun b => ?_
  symm
  refine (fintype_sum3_eq_prod _ _ _ _).trans ?_
  refine fintype_sum_equiv_any _ _ (D.postAssignEquiv G sub b) _ _ fun ⟨restA, extA, intA⟩ => ?_
  exact D.step_pre_to_post_prod G sub b ι extDeg hext table ext gadTab restA extA intA

private lemma step_post_to_cells_frozen (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (outerA : (oe : D.OuterWire G sub b) → Fin (D.postW G sub b oe.1) → Bool)
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hf : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = true) :
    let assign' := D.outerAssignEquiv G sub b outerA
    (∑ intA : (e : D.CellIntType G sub b v' x') → Fin (D.postW G sub b e.1) → Bool,
      ∏ pv : { pv : D.PostVert sub // D.postDest G sub b pv = (v', x') },
        D.postTab G sub b ι extDeg table ext gadTab pv.1
          (fun e he off =>
            if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
              intA ⟨e, ⟨(congrArg (D.postDest G sub b) he).trans pv.2, h.symm.trans ((congrArg (D.postDest G sub b) he).trans pv.2)⟩⟩ off
            else outerA ⟨e, h⟩ off)
          (fun e he off =>
            if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
              intA ⟨e, ⟨h.trans ((congrArg (D.postDest G sub b) he).trans pv.2), (congrArg (D.postDest G sub b) he).trans pv.2⟩⟩ off
            else outerA ⟨e, h⟩ off)) =
    ∏ vx ∈ (Finset.univ.filter (fun vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } =>
        D.frozenPos_out sub vx = (v', x'))).attach,
      table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
        (fun e he bit => D.readOutPort G sub b v' x' assign' (D.tetherOut G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit))
        (fun e he bit => D.readOutPort G sub b v' x' assign' (D.tetherIn G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)) := by
  intro assign'
  have houter : (D.outerAssignEquiv G sub b).symm assign' = outerA := Equiv.symm_apply_apply _ _
  have : IsEmpty (D.CellIntType G sub b v' x') := D.cellInt_empty_of_frozen G sub b v' x' hf
  rw [Fintype.sum_unique]
  let eFib : { pv : D.PostVert sub // D.postDest G sub b pv = (v', x') } ≃
      { vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } //
        vx ∈ Finset.univ.filter (fun vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } =>
          D.frozenPos_out sub vx = (v', x')) } :=
    { toFun := fun ⟨pv, hpv⟩ =>
        match pv, hpv with
        | Sum.inl (v, x), hpv =>
            have hfv : D.isFrozen v = true := by
              by_contra hnf
              have ha : D.isFrozen v = false := Bool.eq_false_iff.mpr hnf
              dsimp only [postDest] at hpv; rw [dif_neg hnf] at hpv
              have hact := D.cellOfIn_active sub b v x ha
              rw [hpv, hf] at hact; exact Bool.noConfusion hact
            ⟨⟨(v, x), hfv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [postDest] at hpv; rwa [dif_pos hfv] at hpv⟩⟩
        | Sum.inr (t, s), hpv =>
            False.elim (by
              have hact := D.siteDest_active G sub b t s
              dsimp only [postDest] at hpv; rw [hpv, hf] at hact; exact Bool.noConfusion hact)
      invFun := fun ⟨vx, hvx⟩ => ⟨Sum.inl vx.1, by dsimp only [postDest]; rw [dif_pos vx.2]; exact (Finset.mem_filter.mp hvx).2⟩
      left_inv := fun ⟨pv, hpv⟩ => by
        rcases pv with ⟨v, x⟩ | ⟨t, s⟩
        · rfl
        · exact False.elim (by
            have hact := D.siteDest_active G sub b t s
            dsimp only [postDest] at hpv; rw [hpv, hf] at hact; exact Bool.noConfusion hact)
      right_inv := fun ⟨vx, _⟩ => rfl }
  refine Fintype.prod_equiv eFib _ _ fun ⟨pv, hpv⟩ => ?_
  have hcast_a : ∀ (x1 x2 : Fin (μ - ϱ) → Bool) (_ : x1 = x2) (e' : Fin (D.E_out sub.1))
      (m : ℕ) (h1 : m < D.width_out G sub b e' x1) (h2 : m < D.width_out G sub b e' x2),
      assign' e' x1 ⟨m, h1⟩ = assign' e' x2 ⟨m, h2⟩ := by
    rintro _ _ rfl _ _ _ _; rfl
  rcases pv with ⟨v, x⟩ | ⟨t, s⟩
  · have hfv : D.isFrozen v = true := by
      by_contra hnf; have ha : D.isFrozen v = false := Bool.eq_false_iff.mpr hnf
      dsimp only [postDest] at hpv; rw [dif_neg hnf] at hpv
      have hact := D.cellOfIn_active sub b v x ha; rw [hpv, hf] at hact; exact Bool.noConfusion hact
    dsimp only [postTab, eFib]; rw [dif_pos hfv]
    congr 1
    · funext e he bit
      have hteth : D.isTether e = true := by
        have hno := D.hnoFF e; rw [← he] at hfv; dsimp only [isTether]
        cases hd : D.isFrozen (D.dst e)
        · rw [hfv]; rfl
        · exact absurd ⟨hfv, hd⟩ hno
      let tk : D.TethKey := ⟨(e, x), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
      rw [dif_neg (D.postDest_teth_ne G sub b tk)]
      rw [← houter, D.outerAssignEquiv_symm_apply G sub b assign' ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩ bit]
      dsimp only [readOutPort, tetherOut]
      let ao := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
      have hao_eq : (D.outerEquiv G sub b ao).1 = Sum.inl tk := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
        dsimp only [atomSrc]; rw [hao_eq]; dsimp only [postU, postDest]
        rw [dif_pos (D.tethFrozen_isFrozen tk)]
        have htf : D.tethFrozen tk = (v, x) := by dsimp only [tethFrozen, tk]; rw [he, hfv, if_pos rfl]
        have hfp : D.frozenPos_out sub ⟨(v, x), hfv⟩ = (v', x') := by dsimp only [postDest] at hpv; rwa [dif_pos hfv] at hpv
        exact (congrArg (D.frozenPos_out sub) (Subtype.ext htf)).trans hfp
      exact hcast_a _ _ (congrArg Prod.snd hsrc_eq) _ _ _ _
    · funext e he bit
      have hsf : D.isFrozen (D.src e) = false := by
        have hno := D.hnoFF e; rw [← he] at hfv
        cases hs : D.isFrozen (D.src e) <;> [rfl; exact absurd ⟨hs, hfv⟩ hno]
      have hteth : D.isTether e = true := by dsimp only [isTether]; rw [hsf, he, hfv]; rfl
      let tk : D.TethKey := ⟨(e, xorVec x (D.shift e)), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
      rw [dif_neg (D.postDest_teth_ne G sub b tk)]
      rw [← houter, D.outerAssignEquiv_symm_apply G sub b assign' ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩ bit]
      dsimp only [readOutPort, tetherIn]
      let ao := (D.outerEquiv G sub b).symm ⟨Sum.inl tk, D.postDest_teth_ne G sub b tk⟩
      have hao_eq : (D.outerEquiv G sub b ao).1 = Sum.inl tk := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hsrc_eq : D.atomSrc G sub b ao = (v', x') := by
        dsimp only [atomSrc]; rw [hao_eq]; dsimp only [postU, postDest]
        rw [dif_pos (D.tethFrozen_isFrozen tk)]
        have htf : D.tethFrozen tk = (v, x) := by
          dsimp only [tethFrozen, tk]; rw [hsf, if_neg Bool.false_ne_true, he, xorVec_self_right]
        have hfp : D.frozenPos_out sub ⟨(v, x), hfv⟩ = (v', x') := by dsimp only [postDest] at hpv; rwa [dif_pos hfv] at hpv
        exact (congrArg (D.frozenPos_out sub) (Subtype.ext htf)).trans hfp
      exact hcast_a _ _ (congrArg Prod.snd hsrc_eq) _ _ _ _
  · exact False.elim (by
      have hact := D.siteDest_active G sub b t s
      dsimp only [postDest] at hpv; rw [hpv, hf] at hact; exact Bool.noConfusion hact)

private lemma step_post_to_cells_active (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (outerA : (oe : D.OuterWire G sub b) → Fin (D.postW G sub b oe.1) → Bool)
    (v' : Fin (3 * 2 ^ ϱ * H)) (x' : Fin (μ - ϱ) → Bool)
    (hf : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') ≠ true) :
    let assign' := D.outerAssignEquiv G sub b outerA
    (∑ intA : (e : D.CellIntType G sub b v' x') → Fin (D.postW G sub b e.1) → Bool,
      ∏ pv : { pv : D.PostVert sub // D.postDest G sub b pv = (v', x') },
        D.postTab G sub b ι extDeg table ext gadTab pv.1
          (fun e he off =>
            if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
              intA ⟨e, ⟨(congrArg (D.postDest G sub b) he).trans pv.2, h.symm.trans ((congrArg (D.postDest G sub b) he).trans pv.2)⟩⟩ off
            else outerA ⟨e, h⟩ off)
          (fun e he off =>
            if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
              intA ⟨e, ⟨h.trans ((congrArg (D.postDest G sub b) he).trans pv.2), (congrArg (D.postDest G sub b) he).trans pv.2⟩⟩ off
            else outerA ⟨e, h⟩ off)) =
    ∑ intA : (ib : Fin (D.cellNumIntBundles G sub b v' x')) →
        Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool,
      (∏ q : Fin (D.cellNumIn sub b v' x'),
        let vx := D.cellInList sub b v' x' q
        table vx.1 vx.2 (fun _ => false)
          (fun e he bit => D.readWire G sub b v' x' intA assign' (D.inPortWireOut G sub b v' x' q e he bit))
          (fun e he bit => D.readWire G sub b v' x' intA assign' (D.inPortWireIn G sub b v' x' q e he bit))) *
      (∏ a : Fin (D.cellNumAux G sub b v' x'),
        ι (gadTab (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2 fun p =>
          D.readWire G sub b v' x' intA assign' (D.auxPortWire G sub b v' x' a p))) := by
  intro assign'
  have houter : (D.outerAssignEquiv G sub b).symm assign' = outerA := Equiv.symm_apply_apply _ _
  have hact_cell : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false := Bool.eq_false_iff.mpr hf
  let eInt : ((e : D.CellIntType G sub b v' x') → Fin (D.postW G sub b e.1) → Bool) ≃
      ((ib : Fin (D.cellNumIntBundles G sub b v' x')) → Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool) :=
    { toFun := fun iA ib off => iA (D.cellIntEquiv G sub b v' x' ib) off
      invFun := fun iA' e off =>
        let ib := (D.cellIntEquiv G sub b v' x').symm e
        have hw : D.cellIntBundleWidth G sub b v' x' ib = D.postW G sub b e.1 := by
          dsimp only [cellIntBundleWidth, ib]; rw [Equiv.apply_symm_apply]
        iA' ib (off.cast hw.symm)
      left_inv := fun iA => by
        funext e off; dsimp only
        have hcast : ∀ (x y : D.CellIntType G sub b v' x') (h : x = y)
            (hw : D.postW G sub b x.1 = D.postW G sub b y.1)
            (k : Fin (D.postW G sub b y.1)), iA x (k.cast hw.symm) = iA y k := by
          rintro _ _ rfl _ _; rfl
        exact hcast _ _ (Equiv.apply_symm_apply (D.cellIntEquiv G sub b v' x') e)
          (by rw [Equiv.apply_symm_apply]) off
      right_inv := fun iA' => by
        funext ib off; dsimp only
        have hcast : ∀ (x y : Fin (D.cellNumIntBundles G sub b v' x')) (h : x = y)
            (hw : D.cellIntBundleWidth G sub b v' x' x = D.cellIntBundleWidth G sub b v' x' y)
            (k : Fin (D.cellIntBundleWidth G sub b v' x' y)), iA' x (k.cast hw.symm) = iA' y k := by
          rintro _ _ rfl _ _; rfl
        exact hcast _ _ (Equiv.symm_apply_apply (D.cellIntEquiv G sub b v' x') ib)
          (by rw [Equiv.symm_apply_apply]) off }
  refine fintype_sum_equiv_any _ _ eInt _ _ fun intA => ?_
  set intA' := eInt intA
  have hintA_eq : ∀ (e : D.CellIntType G sub b v' x') (off : Fin (D.postW G sub b e.1)),
      let ib := (D.cellIntEquiv G sub b v' x').symm e
      have hw : D.cellIntBundleWidth G sub b v' x' ib = D.postW G sub b e.1 := by
        dsimp only [cellIntBundleWidth, ib]; rw [Equiv.apply_symm_apply]
      intA' ib (off.cast hw.symm) = intA e off := fun e off =>
    congrFun (congrFun (eInt.left_inv intA) e) off
  let eVert : { pv : D.PostVert sub // D.postDest G sub b pv = (v', x') } ≃
      Fin (D.cellNumIn sub b v' x') ⊕ Fin (D.cellNumAux G sub b v' x') :=
    { toFun := fun ⟨pv, hpv⟩ =>
        match pv, hpv with
        | Sum.inl (v, x), hpv =>
            have ha : D.isFrozen v = false := by
              by_contra hnf
              have hfv : D.isFrozen v = true := Bool.eq_true_of_not_eq_false hnf
              dsimp only [postDest] at hpv; rw [dif_pos hfv] at hpv
              have h1 := congrArg (fun p => D.isFrozen (originPos (H := H) (ϱ := ϱ) p.1)) hpv
              dsimp only [frozenPos_out] at h1; rw [originPos_mkHostPos, hfv, hact_cell] at h1
              exact Bool.noConfusion h1
            Sum.inl ((D.cellInEquiv sub b v' x').symm ⟨(v, x), ha, by
              dsimp only [postDest] at hpv; rwa [dif_neg (by rw [ha]; exact Bool.false_ne_true)] at hpv⟩)
        | Sum.inr (t, s), hpv => Sum.inr ((D.cellAuxEquiv G sub b v' x').symm ⟨(t, s), hpv⟩)
      invFun := fun s =>
        match s with
        | Sum.inl q =>
            ⟨Sum.inl (D.cellInList sub b v' x' q), by
              dsimp only [postDest, cellInList]
              rw [dif_neg (by rw [(D.cellInEquiv sub b v' x' q).2.1]; exact Bool.false_ne_true)]
              exact (D.cellInEquiv sub b v' x' q).2.2⟩
        | Sum.inr a => ⟨Sum.inr (D.cellAuxEquiv G sub b v' x' a).1, (D.cellAuxEquiv G sub b v' x' a).2⟩
      left_inv := fun ⟨pv, hpv⟩ => by
        rcases pv with ⟨v, x⟩ | ⟨t, s⟩
        · apply Subtype.ext; dsimp only [cellInList]; rw [Equiv.apply_symm_apply]
        · apply Subtype.ext; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun s => by
        rcases s with q | a
        · dsimp only [cellInList]; congr 1; exact (D.cellInEquiv sub b v' x').symm_apply_apply q
        · dsimp only; congr 1; exact (D.cellAuxEquiv G sub b v' x').symm_apply_apply a }
  rw [Fintype.prod_equiv eVert _ (fun s => match s with
    | Sum.inl q =>
        let vx := D.cellInList sub b v' x' q
        table vx.1 vx.2 (fun _ => false)
          (fun e he bit => D.readWire G sub b v' x' intA' assign' (D.inPortWireOut G sub b v' x' q e he bit))
          (fun e he bit => D.readWire G sub b v' x' intA' assign' (D.inPortWireIn G sub b v' x' q e he bit))
    | Sum.inr a =>
        ι (gadTab (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2 fun p =>
          D.readWire G sub b v' x' intA' assign' (D.auxPortWire G sub b v' x' a p))) ?_]
  · rw [Fintype.prod_sum_type]
  · intro ⟨pv, hpv⟩
    rcases pv with ⟨v, x⟩ | ⟨t, s⟩
    · have ha : D.isFrozen v = false := by
        by_contra hnf; have hfv : D.isFrozen v = true := Bool.eq_true_of_not_eq_false hnf
        dsimp only [postDest] at hpv; rw [dif_pos hfv] at hpv
        have h1 := congrArg (fun p => D.isFrozen (originPos (H := H) (ϱ := ϱ) p.1)) hpv
        dsimp only [frozenPos_out] at h1; rw [originPos_mkHostPos, hfv, hact_cell] at h1; exact Bool.noConfusion h1
      have hc : D.cellOfIn sub b v x = (v', x') := by
        dsimp only [postDest] at hpv; rwa [dif_neg (by rw [ha]; exact Bool.false_ne_true)] at hpv
      set q := (D.cellInEquiv sub b v' x').symm ⟨(v, x), ha, hc⟩
      have hq_val : D.cellInList sub b v' x' q = (v, x) := by dsimp only [cellInList, q]; rw [Equiv.apply_symm_apply]
      dsimp only [eVert, postTab]; rw [dif_neg (by rw [ha]; exact Bool.false_ne_true)]
      have hmatch_port : ∀ (isDst : Bool) (e : Fin E)
          (he : if isDst then D.dst e = v else D.src e = v)
          (bit : Fin (D.width e (if isDst then xorVec x (D.shift e) else x))),
          let res := D.activePortPostEdge G sub b v x ha e isDst he bit
          have hdest : D.postDest G sub b (D.postEnd G sub b res.1 res.2.1) = (v', x') := by
            rw [res.2.2.1]; dsimp only [postDest]; rw [dif_neg (by rw [ha]; exact Bool.false_ne_true)]; exact hc
          (if his : res.2.1 = true then
            if h : D.postDest G sub b (D.postU G sub b res.1) = D.postDest G sub b (D.postV G sub b res.1) then
              intA ⟨res.1, h.trans ((congrArg (D.postDest G sub b) (by have h' := res.2.2.1; dsimp only [postEnd] at h'; rwa [if_pos his] at h')).trans hpv),
                (congrArg (D.postDest G sub b) (by have h' := res.2.2.1; dsimp only [postEnd] at h'; rwa [if_pos his] at h')).trans hpv⟩ res.2.2.2
            else outerA ⟨res.1, h⟩ res.2.2.2
          else
            if h : D.postDest G sub b (D.postU G sub b res.1) = D.postDest G sub b (D.postV G sub b res.1) then
              intA ⟨res.1, (congrArg (D.postDest G sub b) (by have h' := res.2.2.1; dsimp only [postEnd] at h'; rwa [if_neg his] at h')).trans hpv,
                h.symm.trans ((congrArg (D.postDest G sub b) (by have h' := res.2.2.1; dsimp only [postEnd] at h'; rwa [if_neg his] at h')).trans hpv)⟩ res.2.2.2
            else outerA ⟨res.1, h⟩ res.2.2.2) =
          D.readWire G sub b v' x' intA' assign' (D.wireOfPostEdge G sub b v' x' res.1 res.2.1 hdest res.2.2.2) := by
        intro isDst e he bit; dsimp only
        rw [D.readWire_wireOfPostEdge G sub b v' x' intA' assign', houter]
        by_cases h : D.postDest G sub b (D.postU G sub b (D.activePortPostEdge G sub b v x ha e isDst he bit).1) =
            D.postDest G sub b (D.postV G sub b (D.activePortPostEdge G sub b v x ha e isDst he bit).1)
        · rw [dif_pos h]
          by_cases his : (D.activePortPostEdge G sub b v x ha e isDst he bit).2.1 = true
          · rw [dif_pos his, dif_pos h]; exact (hintA_eq _ _).symm
          · rw [dif_neg his, dif_pos h]; exact (hintA_eq _ _).symm
        · rw [dif_neg h]
          by_cases his : (D.activePortPostEdge G sub b v x ha e isDst he bit).2.1 = true
          · rw [dif_pos his, dif_neg h]
          · rw [dif_neg his, dif_neg h]
      have htab_eq : ∀ (vx1 vx2 : Fin H × (Fin μ → Bool)) (_ : vx1 = vx2)
          (fO1 : (e : Fin E) → D.src e = vx1.1 → Fin (D.width e vx1.2) → Bool)
          (fI1 : (e : Fin E) → D.dst e = vx1.1 → Fin (D.width e (xorVec vx1.2 (D.shift e))) → Bool)
          (fO2 : (e : Fin E) → D.src e = vx2.1 → Fin (D.width e vx2.2) → Bool)
          (fI2 : (e : Fin E) → D.dst e = vx2.1 → Fin (D.width e (xorVec vx2.2 (D.shift e))) → Bool),
          (∀ e he1 he2 bit1 bit2, bit1.1 = bit2.1 → fO1 e he1 bit1 = fO2 e he2 bit2) →
          (∀ e he1 he2 bit1 bit2, bit1.1 = bit2.1 → fI1 e he1 bit1 = fI2 e he2 bit2) →
          table vx1.1 vx1.2 (fun _ => false) fO1 fI1 = table vx2.1 vx2.2 (fun _ => false) fO2 fI2 := by
        rintro ⟨v1, x1⟩ _ rfl fO1 fI1 fO2 fI2 hO hI
        congr 1
        · funext e he bit; exact hO e he he bit bit rfl
        · funext e he bit; exact hI e he he bit bit rfl
      have hwire_eq : ∀ (isDst : Bool) (vx1 vx2 : Fin H × (Fin μ → Bool)) (_ : vx1 = vx2)
          (ha1 : D.isFrozen vx1.1 = false) (ha2 : D.isFrozen vx2.1 = false)
          (hc1 : D.cellOfIn sub b vx1.1 vx1.2 = (v', x')) (hc2 : D.cellOfIn sub b vx2.1 vx2.2 = (v', x'))
          (e : Fin E)
          (he1 : if isDst then D.dst e = vx1.1 else D.src e = vx1.1)
          (he2 : if isDst then D.dst e = vx2.1 else D.src e = vx2.1)
          (bit1 : Fin (D.width e (if isDst then xorVec vx1.2 (D.shift e) else vx1.2)))
          (bit2 : Fin (D.width e (if isDst then xorVec vx2.2 (D.shift e) else vx2.2))),
          bit1.1 = bit2.1 →
          let r1 := D.activePortPostEdge G sub b vx1.1 vx1.2 ha1 e isDst he1 bit1
          let r2 := D.activePortPostEdge G sub b vx2.1 vx2.2 ha2 e isDst he2 bit2
          D.wireOfPostEdge G sub b v' x' r1.1 r1.2.1
            (by rw [r1.2.2.1]; dsimp only [postDest]; rw [dif_neg (by rw [ha1]; exact Bool.false_ne_true)]; exact hc1) r1.2.2.2 =
          D.wireOfPostEdge G sub b v' x' r2.1 r2.2.1
            (by rw [r2.2.2.1]; dsimp only [postDest]; rw [dif_neg (by rw [ha2]; exact Bool.false_ne_true)]; exact hc2) r2.2.2.2 := by
        rintro isDst ⟨v1, x1⟩ _ rfl ha1 ha2 hc1 hc2 e he1 he2 bit1 bit2 hb
        have hbeq : bit1 = bit2 := Fin.ext hb; subst hbeq; rfl
      refine htab_eq (v, x) (D.cellInList sub b v' x' q) hq_val.symm _ _ _ _ ?_ ?_
      · intro e he1 he2 bit1 bit2 hb
        rw [hmatch_port false e he1 bit1]
        exact congrArg (D.readWire G sub b v' x' intA' assign')
          (hwire_eq false (v, x) (D.cellInList sub b v' x' q) hq_val.symm ha
            (D.cellInEquiv sub b v' x' q).2.1 hc (D.cellInEquiv sub b v' x' q).2.2 e he1 he2 bit1 bit2 hb)
      · intro e he1 he2 bit1 bit2 hb
        rw [hmatch_port true e he1 bit1]
        exact congrArg (D.readWire G sub b v' x' intA' assign')
          (hwire_eq true (v, x) (D.cellInList sub b v' x' q) hq_val.symm ha
            (D.cellInEquiv sub b v' x' q).2.1 hc (D.cellInEquiv sub b v' x' q).2.2 e he1 he2 bit1 bit2 hb)
    · dsimp only [eVert, Equiv.coe_fn_mk]
      let a := (D.cellAuxEquiv G sub b v' x').symm ⟨(t, s), hpv⟩
      have haux_fn : ∀ (z : D.CellAuxType G sub b v' x')
          (a' : Fin (D.cellNumAux G sub b v' x')),
          D.cellAuxEquiv G sub b v' x' a' = z →
          D.postTab G sub b ι extDeg table ext gadTab (Sum.inr z.1)
            (fun e he off =>
              if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
                intA ⟨e, ⟨(congrArg (D.postDest G sub b) he).trans z.2, h.symm.trans ((congrArg (D.postDest G sub b) he).trans z.2)⟩⟩ off
              else outerA ⟨e, h⟩ off)
            (fun e he off =>
              if h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e) then
                intA ⟨e, ⟨h.trans ((congrArg (D.postDest G sub b) he).trans z.2), (congrArg (D.postDest G sub b) he).trans z.2⟩⟩ off
              else outerA ⟨e, h⟩ off) =
          ι (gadTab (D.cellAuxType G sub b v' x' a').1 (D.cellAuxType G sub b v' x' a').2 fun p =>
            D.readWire G sub b v' x' intA' assign' (D.auxPortWire G sub b v' x' a' p)) := by
        intro z a' ha'; subst ha'
        dsimp only [postTab, cellAuxType, auxPortWire]
        congr 2; funext p
        rcases hdec : D.sitePortDecode (D.branchEquiv sub b (D.cellAuxEquiv G sub b v' x' a').1.1)
            (D.cellAuxEquiv G sub b v' x' a').1.2 p with ⟨hs4, off⟩ | ⟨e8, hinc, hpos, off⟩
        · dsimp only
          erw [D.readWire_wireOfPostEdge G sub b v' x' intA' assign']; rw [houter]
          by_cases h : D.postDest G sub b (D.postU G sub b (Sum.inr (Sum.inr (Sum.inl ((D.cellAuxEquiv G sub b v' x' a').1.1, ⟨(D.cellAuxEquiv G sub b v' x' a').1.2.1, hs4⟩))))) =
              D.postDest G sub b (D.postV G sub b (Sum.inr (Sum.inr (Sum.inl ((D.cellAuxEquiv G sub b v' x' a').1.1, ⟨(D.cellAuxEquiv G sub b v' x' a').1.2.1, hs4⟩)))))
          · rw [dif_pos h, dif_pos h]; exact (hintA_eq _ _).symm
          · rw [dif_neg h, dif_neg h]
        · dsimp only
          erw [D.readWire_wireOfPostEdge G sub b v' x' intA' assign']; rw [houter]
          by_cases h2 : (E_perm e8).2 = (D.cellAuxEquiv G sub b v' x' a').1.2
          · rw [dif_pos h2]
            by_cases h : D.postDest G sub b (D.postU G sub b (Sum.inr (Sum.inr (Sum.inr ⟨((D.cellAuxEquiv G sub b v' x' a').1.1, e8), hpos⟩)))) =
                D.postDest G sub b (D.postV G sub b (Sum.inr (Sum.inr (Sum.inr ⟨((D.cellAuxEquiv G sub b v' x' a').1.1, e8), hpos⟩))))
            · rw [dif_pos h, dif_pos h]; exact (hintA_eq _ _).symm
            · rw [dif_neg h, dif_neg h]
          · rw [dif_neg h2]
            by_cases h : D.postDest G sub b (D.postU G sub b (Sum.inr (Sum.inr (Sum.inr ⟨((D.cellAuxEquiv G sub b v' x' a').1.1, e8), hpos⟩)))) =
                D.postDest G sub b (D.postV G sub b (Sum.inr (Sum.inr (Sum.inr ⟨((D.cellAuxEquiv G sub b v' x' a').1.1, e8), hpos⟩))))
            · rw [dif_pos h, dif_pos h]; exact (hintA_eq _ _).symm
            · rw [dif_neg h, dif_neg h]
      exact haux_fn ⟨(t, s), hpv⟩ a (Equiv.apply_symm_apply _ _)

private lemma step_post_to_cells (G : SRGreedy D) (sub : SubParam ϱ)
    (b : Fin (numGad ^ D.numPairs sub))
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k) :
    (∑ postA : (pe : D.PostEdge G sub b) → Fin (D.postW G sub b pe) → Bool,
      ∏ pv : D.PostVert sub,
        D.postTab G sub b ι extDeg table ext gadTab pv
          (fun pe _ off => postA pe off) (fun pe _ off => postA pe off)) =
    ∑ assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) →
        Fin (D.width_out G sub b e' x') → Bool,
      ∏ v' : Fin (3 * 2 ^ ϱ * H), ∏ x' : Fin (μ - ϱ) → Bool,
        if D.isFrozen (originPos (H := H) (ϱ := ϱ) v') then
          ∏ vx ∈ (Finset.univ.filter (fun vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } =>
              D.frozenPos_out sub vx = (v', x'))).attach,
            table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
              (fun e he bit =>
                match D.tetherOut G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
                | Sum.inl ⟨e', _, bit'⟩ => assign' e' x' bit'
                | Sum.inr ⟨e', _, bit'⟩ => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
              (fun e he bit =>
                match D.tetherIn G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
                | Sum.inl ⟨e', _, bit'⟩ => assign' e' x' bit'
                | Sum.inr ⟨e', _, bit'⟩ => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
        else
          ∑ intA : (ib : Fin (D.cellNumIntBundles G sub b v' x')) →
              Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool,
            (∏ q : Fin (D.cellNumIn sub b v' x'),
              let vx := D.cellInList sub b v' x' q
              table vx.1 vx.2 (fun _ => false)
                (fun e he bit =>
                  match D.inPortWireOut G sub b v' x' q e he bit with
                  | Sum.inl ⟨ib, off⟩ => intA ib off
                  | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                  | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
                (fun e he bit =>
                  match D.inPortWireIn G sub b v' x' q e he bit with
                  | Sum.inl ⟨ib, off⟩ => intA ib off
                  | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                  | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')) *
            (∏ a : Fin (D.cellNumAux G sub b v' x'),
              ι (gadTab (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2 fun p =>
                match D.auxPortWire G sub b v' x' a p with
                | Sum.inl ⟨ib, off⟩ => intA ib off
                | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')) := by
  have hcp := contract_partition K (D.postU G sub b) (D.postV G sub b) (D.postW G sub b)
    (D.postTab G sub b ι extDeg table ext gadTab) (D.postDest G sub b)
  refine (fintype_sum_eq_any _ _ _).trans (hcp.trans ?_)
  refine fintype_sum_equiv_any _ _ (D.outerAssignEquiv G sub b) _ _ fun outerA => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v' _ => Finset.prod_congr rfl fun x' _ => ?_
  by_cases hf : D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = true
  · rw [if_pos hf]
    refine (fintype_sum_prod_congr_any _ _ _ _ _ _ fun intA pv => ?_).trans
      ((D.step_post_to_cells_frozen G sub b ι extDeg table ext gadTab outerA v' x' hf).trans ?_)
    · dsimp only; congr 1
      · funext e he off; by_cases h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e)
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h]
      · funext e he off; by_cases h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e)
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h]
    · refine Finset.prod_congr rfl fun vx _ =>
        congrArg₂ (table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2))
          (funext fun e => funext fun he => funext fun bit => by
            cases D.tetherOut G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit <;> rfl)
          (funext fun e => funext fun he => funext fun bit => by
            cases D.tetherIn G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit <;> rfl)
  · rw [if_neg hf]
    refine (fintype_sum_prod_congr_any _ _ _ _ _ _ fun intA pv => ?_).trans
      ((D.step_post_to_cells_active G sub b ι extDeg table ext gadTab outerA v' x' hf).trans ?_)
    · dsimp only; congr 1
      · funext e he off; by_cases h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e)
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h]
      · funext e he off; by_cases h : D.postDest G sub b (D.postU G sub b e) = D.postDest G sub b (D.postV G sub b e)
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h]
    · refine Finset.sum_congr rfl fun intA _ => congr_arg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun q _ =>
          congrArg₂ (table (D.cellInList sub b v' x' q).1 (D.cellInList sub b v' x' q).2 (fun _ => false))
            (funext fun e => funext fun he => funext fun bit => by
              cases D.inPortWireOut G sub b v' x' q e he bit with
              | inl _ => rfl
              | inr op => cases op <;> rfl)
            (funext fun e => funext fun he => funext fun bit => by
              cases D.inPortWireIn G sub b v' x' q e he bit with
              | inl _ => rfl
              | inr op => cases op <;> rfl)
      · refine Finset.prod_congr rfl fun a _ => congrArg ι (congrArg _ (funext fun p => ?_))
        cases D.auxPortWire G sub b v' x' a p with
        | inl _ => rfl
        | inr op => cases op <;> rfl

private lemma exact_value_preservation (G : SRGreedy D) (sub : SubParam ϱ)
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (extDeg : Fin H → (Fin μ → Bool) → ℕ)
    (hext : ∀ v x, D.isFrozen v = false → extDeg v x = 0)
    (table : ∀ (v : Fin H) (x : Fin μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin E) → D.src e = v → Fin (D.width e x) → Bool) →
      ((e : Fin E) → D.dst e = v → Fin (D.width e (xorVec x (D.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (hgad_id : ∀ (K' : Type) [Field K'] (ι' : k →+* K') (xA xB xC xD : Fin (b_gad * D.zUnit) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (D.bundles γ e * D.zUnit) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (if v.1 < 4 then b_gad * D.zUnit else 0) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (if (E_perm e).1 = v ∨ (E_perm e).2 = v then D.bundles γ e * D.zUnit else 0) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι' (gadTab γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K') else 0) :
    (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (D.width e x) → Bool,
      ∏ v : Fin H, ∏ x : Fin μ → Bool,
        table v x (ext v x) (fun e _ bit => assign e x bit) (fun e _ bit => assign e (xorVec x (D.shift e)) bit)) =
    ∑ b : Fin (numGad ^ D.numPairs sub),
      ∑ assign' : (e' : Fin (D.E_out sub.1)) → (x' : Fin (μ - ϱ) → Bool) →
          Fin (D.width_out G sub b e' x') → Bool,
        ∏ v' : Fin (3 * 2 ^ ϱ * H), ∏ x' : Fin (μ - ϱ) → Bool,
          if D.isFrozen (originPos (H := H) (ϱ := ϱ) v') then
            ∏ vx ∈ (Finset.univ.filter (fun vx : { vx : Fin H × (Fin μ → Bool) // D.isFrozen vx.1 = true } =>
                D.frozenPos_out sub vx = (v', x'))).attach,
              table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                (fun e he bit =>
                  match D.tetherOut G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
                  | Sum.inl ⟨e', _, bit'⟩ => assign' e' x' bit'
                  | Sum.inr ⟨e', _, bit'⟩ => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
                (fun e he bit =>
                  match D.tetherIn G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
                  | Sum.inl ⟨e', _, bit'⟩ => assign' e' x' bit'
                  | Sum.inr ⟨e', _, bit'⟩ => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
          else
            ∑ intA : (ib : Fin (D.cellNumIntBundles G sub b v' x')) →
                Fin (D.cellIntBundleWidth G sub b v' x' ib) → Bool,
              (∏ q : Fin (D.cellNumIn sub b v' x'),
                let vx := D.cellInList sub b v' x' q
                table vx.1 vx.2 (fun _ => false)
                  (fun e he bit =>
                    match D.inPortWireOut G sub b v' x' q e he bit with
                    | Sum.inl ⟨ib, off⟩ => intA ib off
                    | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                    | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')
                  (fun e he bit =>
                    match D.inPortWireIn G sub b v' x' q e he bit with
                    | Sum.inl ⟨ib, off⟩ => intA ib off
                    | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                    | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')) *
              (∏ a : Fin (D.cellNumAux G sub b v' x'),
                ι (gadTab (D.cellAuxType G sub b v' x' a).1 (D.cellAuxType G sub b v' x' a).2 fun p =>
                  match D.auxPortWire G sub b v' x' a p with
                  | Sum.inl ⟨ib, off⟩ => intA ib off
                  | Sum.inr (Sum.inl ⟨e', _, bit'⟩) => assign' e' x' bit'
                  | Sum.inr (Sum.inr ⟨e', _, bit'⟩) => assign' e' (xorVec x' (D.shift_out sub.1 e')) bit')) := by
  rw [D.step_pre_to_post G sub ι extDeg hext table ext gadTab hgad_id]
  exact Finset.sum_congr rfl fun b _ => D.step_post_to_cells G sub b ι extDeg table ext gadTab

end SRData

private lemma fin_foldl_congr {n : ℕ} {α : Type*} {f₁ f₂ : α → Fin n → α} {a₁ a₂ : α}
    (hf : f₁ = f₂) (ha : a₁ = a₂) : Fin.foldl n f₁ a₁ = Fin.foldl n f₂ a₂ := by
  subst hf; subst ha; rfl

private lemma bridge_greedy
    {H μ ϱ u S_scale K_1 A : ℕ} {lam : ℝ}
    {isFrozen : Fin H → Bool} {X T : ℕ} {Z_q σ E_extra ρ_sub : ℝ}
    (pD pH : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → ℕ → ℕ)
    (ti : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → ℕ)
    {tt₁ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → ℕ}
    (tt₂ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → ℕ)
    {g₁ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin A → Option (Fin K_1 × ℕ)}
    (g₂ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin A → Option (Fin K_1 × ℕ))
    (hinv : ∀ sub v g sl, isFrozen v = false →
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, g₁ sub v g sl m = some (rIdx, off)),
          pD sub v g sl m.1) ≤ S_scale * u * tt₁ sub v g sl rIdx) ∧
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, g₁ sub v g sl m = some (rIdx, off)),
          pH sub v g sl m.1) ≤ tt₁ sub v g sl rIdx) ∧
      (∀ m rIdx off, g₁ sub v g sl m = some (rIdx, off) →
        off + pH sub v g sl m.1 ≤ tt₁ sub v g sl rIdx ∧
        off = ∑ j ∈ Finset.univ.filter (fun j : Fin A =>
            j.1 < m.1 ∧ ∃ o, g₁ sub v g sl j = some (rIdx, o)),
          pH sub v g sl j.1))
    (hexp :
      (∑ sub : Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool,
        ((X : ℝ) - ((2 - lam) / 2) *
          ((ti sub +
            (∑ v : Fin H, ∑ gg : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ),
              if isFrozen v then 0
              else ∑ m : Fin A, if (g₁ sub v gg sl.1 m).isSome then pH sub v gg sl.1 m.1 else 0) * u : ℕ) : ℝ))) /
        (Fintype.card (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) : ℝ) ≤
      ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra)
    (htt : tt₁ = tt₂) (hg : g₁ = g₂) :
    (∀ sub v g sl, isFrozen v = false →
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, g₂ sub v g sl m = some (rIdx, off)),
          pD sub v g sl m.1) ≤ S_scale * u * tt₂ sub v g sl rIdx) ∧
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, g₂ sub v g sl m = some (rIdx, off)),
          pH sub v g sl m.1) ≤ tt₂ sub v g sl rIdx) ∧
      (∀ m rIdx off, g₂ sub v g sl m = some (rIdx, off) →
        off + pH sub v g sl m.1 ≤ tt₂ sub v g sl rIdx ∧
        off = ∑ j ∈ Finset.univ.filter (fun j : Fin A =>
            j.1 < m.1 ∧ ∃ o, g₂ sub v g sl j = some (rIdx, o)),
          pH sub v g sl j.1)) ∧
    ((∑ sub : Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool,
      ((X : ℝ) - ((2 - lam) / 2) *
        ((ti sub +
          (∑ v : Fin H, ∑ gg : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ),
            if isFrozen v then 0
            else ∑ m : Fin A, if (g₂ sub v gg sl.1 m).isSome then pH sub v gg sl.1 m.1 else 0) * u : ℕ) : ℝ))) /
      (Fintype.card (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) : ℝ) ≤
    ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) := by
  subst htt; subst hg; exact ⟨hinv, hexp⟩

private def SubroundConclusion
    (k : Type) [Field k] (numGad : ℕ) (lam : ℝ)
    (H E μ ϱ D_full B u S_scale K_1 A c_B_sub c_deg c_nabla_sub : ℕ)
    (σ ρ_sub : ℝ)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ)))
    (X T : ℕ) (Z_q E_extra : ℝ)
    (z : ℕ) (siteArity : ℕ → Fin numGad → Fin 6 → ℕ)
    (gadTab_z : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArity z γ v) → Bool) → k)
    (isTether : Fin E → Bool)
    (highBits : (Fin μ → Bool) → (Fin (μ - ϱ) → Bool))
    (lowBits : (Fin μ → Bool) → (Fin ϱ → Bool))
    (isZeroAct : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → Bool)
    (colSlotOf : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ)
    (packIdx : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ)
    (slotTarget : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → Option (Fin H × Fin (2 ^ (μ - ϱ)) × ℕ))
    (greedyAssign : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin A → Option (Fin K_1 × ℕ))
    (numPairs savedHalf : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → ℕ) : Prop :=
  let r : ℕ := 2 ^ ϱ
  let μ_out : ℕ := μ - ϱ
  let SubParam := Fin (r - 1) × (Fin ϱ → Bool) × Bool
  let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
  let graphDistLe (d : ℕ) (u₀ v₀ : Fin H) : Prop :=
    ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
      len ≤ d ∧ walk 0 = u₀ ∧ walk (Fin.last len) = v₀ ∧
      ∀ j : Fin len, ∃ e : Fin E,
        (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
        (dst e = walk j.castSucc ∧ src e = walk j.succ)
  let originPos (v' : Fin (3 * r * H)) : Fin H :=
    ⟨v'.1 / (3 * r), Nat.div_lt_of_lt_mul v'.2⟩
  let isFrozen_out (v' : Fin (3 * r * H)) : Bool := isFrozen (originPos v')
  let frozenPos_out (sub : SubParam) (vx : FrozenOcc) :
      Fin (3 * r * H) × (Fin μ_out → Bool) :=
    let v := vx.1.1
    let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits vx.1.2), bitsToNat_lt _⟩
    let i : Fin r := ⟨bitsToNat (lowBits vx.1.2), bitsToNat_lt _⟩
    let sl := colSlotOf sub.1 v g i
    (⟨v.1 * (3 * r) + min sl (3 * r - 1),
      Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_eq
            (Nat.add_lt_add_left
              (Nat.lt_of_le_of_lt (Nat.min_le_right sl (3 * r - 1))
                (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
              (v.1 * (3 * r)))
            (Nat.add_one_mul v.1 (3 * r)).symm)
          (Nat.mul_le_mul_right (3 * r) v.2))
        (Nat.mul_comm H (3 * r))⟩,
     highBits vx.1.2)
  ∃ (E_out : Fin (r - 1) → ℕ) (D_full_out : ℕ)
    (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * r * H))
    (shift_out : ∀ α, Fin (E_out α) → (Fin μ_out → Bool))
    (width_out : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
      Fin (E_out sub.1) → (Fin μ_out → Bool) → ℕ)
    (takeCol : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
      Fin H → Fin (2 ^ μ_out) → Fin (2 * r) → Fin A → Bool)
    (cellNumIn : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
      Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
    (cellInList : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
      (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
      Fin (cellNumIn sub b v' x') → Fin H × (Fin μ → Bool))
    (cellNumAux : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
      Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
    (cellAuxType : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
      (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
      Fin (cellNumAux sub b v' x') → Fin numGad × Fin 6)
    (cellNumIntBundles : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
      Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
    (cellIntBundleWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
      (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
      Fin (cellNumIntBundles sub b v' x') → ℕ)
    (numAtomOuter : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → ℕ)
    (atomWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
    (atomSrc atomDst : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) →
      Fin (3 * r * H) × (Fin μ_out → Bool))
    (atomHostEdge : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → Fin (E_out sub.1))
    (atomEdgeOff : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
    (cellNumAtt : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
    (cellAtt : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
      Fin (cellNumAtt sub b v' x') → Fin 7 → ℕ),
    let cellOfIn (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
        (v : Fin H) (x : Fin μ → Bool) : Fin (3 * r * H) × (Fin μ_out → Bool) :=
      let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits x), bitsToNat_lt _⟩
      let i : Fin r := ⟨bitsToNat (lowBits x), bitsToNat_lt _⟩
      let sl := colSlotOf sub.1 v g i
      let mkPos (v₀ : Fin H) (s₀ : ℕ) : Fin (3 * r * H) :=
        ⟨v₀.1 * (3 * r) + min s₀ (3 * r - 1),
          Nat.lt_of_lt_of_eq
            (Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_eq
                (Nat.add_lt_add_left
                  (Nat.lt_of_le_of_lt (Nat.min_le_right s₀ (3 * r - 1))
                    (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
                  (v₀.1 * (3 * r)))
                (Nat.add_one_mul v₀.1 (3 * r)).symm)
              (Nat.mul_le_mul_right (3 * r) v₀.2))
            (Nat.mul_comm H (3 * r))⟩
      if isZeroAct v g i then
        (mkPos v (2 * r + (αPerm sub.1 i).1), highBits x)
      else if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false then
        let m := packIdx sub v g i
        if hsm : sl < 2 * r ∧ m < A then
          Option.elim (greedyAssign sub v g sl ⟨m, hsm.2⟩)
            (mkPos v sl, highBits x)
            fun ro =>
              if takeCol sub b v g ⟨sl, hsm.1⟩ ⟨m, hsm.2⟩ then
                Option.elim (slotTarget sub.1 v g sl ro.1)
                  (mkPos v sl, highBits x)
                  fun tgt => (mkPos tgt.1 tgt.2.2, natToBits tgt.2.1.1)
              else (mkPos v sl, highBits x)
        else (mkPos v sl, highBits x)
      else (mkPos v sl, highBits x)
    let isActEdge_out (α : Fin (r - 1)) (e' : Fin (E_out α)) : Bool :=
      !isFrozen_out (src_out α e') && !isFrozen_out (dst_out α e')
    let outWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
        (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
      ∑ e' ∈ Finset.univ.filter (fun e' => src_out sub.1 e' = v'), width_out sub b e' x'
    let inWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
        (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
      ∑ e' ∈ Finset.univ.filter (fun e' => dst_out sub.1 e' = v'),
        width_out sub b e' (xorVec x' (shift_out sub.1 e'))
    let X_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) : ℕ :=
      ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out sub.1 e' = true),
        ∑ x' : Fin μ_out → Bool, width_out sub b e' x'
    let OutPort (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
        (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) :=
      (Σ' (e' : Fin (E_out sub.1)) (_ : src_out sub.1 e' = v'),
        Fin (width_out sub b e' x')) ⊕
      (Σ' (e' : Fin (E_out sub.1)) (_ : dst_out sub.1 e' = v'),
        Fin (width_out sub b e' (xorVec x' (shift_out sub.1 e'))))
    ∃ (inPortWireOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
        (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
        src e = (cellInList sub b v' x' q).1 →
        Fin (width e (cellInList sub b v' x' q).2) →
        (Σ ib : Fin (cellNumIntBundles sub b v' x'),
          Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
      (inPortWireIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
        (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
        dst e = (cellInList sub b v' x' q).1 →
        Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e))) →
        (Σ ib : Fin (cellNumIntBundles sub b v' x'),
          Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
      (auxPortWire : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
        (a : Fin (cellNumAux sub b v' x')),
        Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) →
        (Σ ib : Fin (cellNumIntBundles sub b v' x'),
          Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
      (tetherOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
        (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
        (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
        OutPort sub b v' x')
      (tetherIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
        (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
        (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
        OutPort sub b v' x')
      (tetherOutSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → (vx : FrozenOcc) → (e : Fin E) →
        src e = vx.1.1 → Fin (E_out sub.1) × ℕ)
      (tetherInSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → (vx : FrozenOcc) → (e : Fin E) →
        dst e = vx.1.1 → Fin (E_out sub.1) × ℕ),
      Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) ∧
      (∀ α,
        (∀ e', ¬(isFrozen_out (src_out α e') = true ∧ isFrozen_out (dst_out α e') = true)) ∧
        (∀ v', isFrozen_out v' = false →
          (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ src_out α e' = v')).card +
          (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ dst_out α e' = v')).card ≤ c_deg) ∧
        (∀ v',
          (Finset.univ.filter (fun e' => src_out α e' = v')).card +
          (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
        (∀ e', graphDistLe 3 (originPos (src_out α e')) (originPos (dst_out α e')))) ∧
      (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)),
        (∀ e' x', isActEdge_out sub.1 e' = true → z ∣ width_out sub b e' x') ∧
        ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
          ∀ e' x', width_out sub b e' x' = 0 ∨ z ≤ width_out sub b e' x') ∧
        (∀ a : Fin (numAtomOuter sub b),
          0 < atomWidth sub b a ∧
          atomSrc sub b a ≠ atomDst sub b a ∧
          (atomSrc sub b a).1 = src_out sub.1 (atomHostEdge sub b a) ∧
          (atomDst sub b a).1 = dst_out sub.1 (atomHostEdge sub b a) ∧
          (atomDst sub b a).2 =
            xorVec (atomSrc sub b a).2 (shift_out sub.1 (atomHostEdge sub b a)) ∧
          atomEdgeOff sub b a + atomWidth sub b a ≤
            width_out sub b (atomHostEdge sub b a) (atomSrc sub b a).2) ∧
        (∀ (e' : Fin (E_out sub.1)) (x' : Fin μ_out → Bool),
          width_out sub b e' x' =
            ∑ a ∈ Finset.univ.filter (fun a : Fin (numAtomOuter sub b) =>
                atomHostEdge sub b a = e' ∧ (atomSrc sub b a).2 = x'),
              atomWidth sub b a) ∧
        (∀ a : Fin (numAtomOuter sub b),
          (Finset.univ.filter fun c : Σ (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
              Fin (cellNumAtt sub b v' x') =>
            cellAtt sub b c.1 c.2.1 c.2.2 5 = 1 ∧
            cellAtt sub b c.1 c.2.1 c.2.2 6 = a.1).card ≤ 2) ∧
        (∀ vx : FrozenOcc,
          originPos (frozenPos_out sub vx).1 = vx.1.1 ∧
          (frozenPos_out sub vx).2 = highBits vx.1.2) ∧
        (∀ v' x', isFrozen_out v' = true →
          let grp := Finset.univ.filter (fun vx : FrozenOcc =>
            frozenPos_out sub vx = (v', x'))
          (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ A * S_scale * B ∧
          outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤
            ∑ vx ∈ grp,
              ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                width e vx.1.2) +
              (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                width e (xorVec vx.1.2 (shift e))))) ∧
        (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
           (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
          let sl := tetherOutSlice sub b vx e he
          Sum.casesOn (motive := fun _ => Prop) (tetherOut sub b v' x' vx hvx e he bit)
            (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
            (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
        (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
           (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
          let sl := tetherInSlice sub b vx e he
          Sum.casesOn (motive := fun _ => Prop) (tetherIn sub b v' x' vx hvx e he bit)
            (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
            (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
        (∀ v₀ x₀, isFrozen v₀ = false →
          isFrozen_out (cellOfIn sub b v₀ x₀).1 = false ∧
          ∃! q : Fin (cellNumIn sub b (cellOfIn sub b v₀ x₀).1
              (cellOfIn sub b v₀ x₀).2),
            cellInList sub b (cellOfIn sub b v₀ x₀).1
              (cellOfIn sub b v₀ x₀).2 q = (v₀, x₀)) ∧
        (∀ v' x', isFrozen_out v' = false →
          outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤ c_B_sub * B ∧
          (∑ q : Fin (cellNumIn sub b v' x'),
            loadNat (cellInList sub b v' x' q).1 (cellInList sub b v' x' q).2) ≤
            2 * A * S_scale * B ∧
          (∑ a : Fin (cellNumAux sub b v' x'),
            siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) ≤
            c_B_sub * B ∧
          (∑ ib : Fin (cellNumIntBundles sub b v' x'),
            cellIntBundleWidth sub b v' x' ib) ≤ c_B_sub * B ∧
          cellNumAux sub b v' x' ≤ c_B_sub * (B / u) ∧
          cellNumIntBundles sub b v' x' ≤ c_B_sub * (B / u) ∧
          ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
            cellNumIn sub b v' x' ≤ c_B_sub * (B / u) ∧
            cellNumAtt sub b v' x' ≤ c_B_sub * (B / u)) ∧
          (∀ q : Fin (cellNumIn sub b v' x'),
            let vx := cellInList sub b v' x' q
            isFrozen vx.1 = false ∧
            cellOfIn sub b vx.1 vx.2 = (v', x') ∧
            graphDistLe 1 (originPos v') vx.1) ∧
          (∀ ib : Fin (cellNumIntBundles sub b v' x'),
            (Finset.univ.filter fun j : Fin (cellNumAtt sub b v' x') =>
              cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = ib.1).card ≤ 2) ∧
          (∀ j : Fin (cellNumAtt sub b v' x'),
            cellAtt sub b v' x' j 0 ≤ 1 ∧
            (cellAtt sub b v' x' j 0 = 0 →
              cellAtt sub b v' x' j 1 < cellNumIn sub b v' x' ∧
              cellAtt sub b v' x' j 2 < E ∧ cellAtt sub b v' x' j 3 ≤ 1) ∧
            (cellAtt sub b v' x' j 0 = 1 →
              cellAtt sub b v' x' j 1 < cellNumAux sub b v' x') ∧
            cellAtt sub b v' x' j 4 ≤ 5 * B ∧
            cellAtt sub b v' x' j 5 ≤ 1 ∧
            (cellAtt sub b v' x' j 5 = 0 →
              cellAtt sub b v' x' j 6 < cellNumIntBundles sub b v' x') ∧
            (cellAtt sub b v' x' j 5 = 1 →
              cellAtt sub b v' x' j 6 < numAtomOuter sub b)) ∧
          (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
             (he : src e = (cellInList sub b v' x' q).1)
             (bit : Fin (width e (cellInList sub b v' x' q).2)),
            ∃ j : Fin (cellNumAtt sub b v' x'),
              cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
              cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 0 ∧
              cellAtt sub b v' x' j 4 ≤ bit.1 ∧
              Sum.casesOn (motive := fun _ => Prop) (inPortWireOut sub b v' x' q e he bit)
                (fun p =>
                  cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                  bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                (fun op =>
                  ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                    cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                    bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                      (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
          (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
             (he : dst e = (cellInList sub b v' x' q).1)
             (bit : Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e)))),
            ∃ j : Fin (cellNumAtt sub b v' x'),
              cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
              cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 1 ∧
              cellAtt sub b v' x' j 4 ≤ bit.1 ∧
              Sum.casesOn (motive := fun _ => Prop) (inPortWireIn sub b v' x' q e he bit)
                (fun p =>
                  cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                  bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                (fun op =>
                  ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                    cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                    bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                      (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
          (∀ (a : Fin (cellNumAux sub b v' x'))
             (p : Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2)),
            ∃ j : Fin (cellNumAtt sub b v' x'),
              cellAtt sub b v' x' j 0 = 1 ∧ cellAtt sub b v' x' j 1 = a.1 ∧
              cellAtt sub b v' x' j 4 ≤ p.1 ∧
              Sum.casesOn (motive := fun _ => Prop) (auxPortWire sub b v' x' a p)
                (fun q =>
                  cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = q.1.1 ∧
                  p.1 = cellAtt sub b v' x' j 4 + q.2.1)
                (fun op =>
                  ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                    cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                    p.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)
                      (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)))) ∧
        (∑ v' ∈ Finset.univ.filter (fun v' => isFrozen_out v' = false),
          ∑ x' : Fin μ_out → Bool,
            ∑ a : Fin (cellNumAux sub b v' x'),
              siteArity z (cellAuxType sub b v' x' a).1
                (cellAuxType sub b v' x' a).2) ≤ 6 * X) ∧
      (∀ (K : Type) [Field K] (ι : k →+* K)
        (extDeg : Fin H → (Fin μ → Bool) → ℕ)
        (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
        (table : ∀ (v : Fin H) (x : Fin μ → Bool),
          (Fin (extDeg v x) → Bool) →
          ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
          ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
        (sub : SubParam) (ext : ∀ v x, Fin (extDeg v x) → Bool),
        (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
          ∏ v : Fin H, ∏ x : Fin μ → Bool,
            table v x (ext v x)
              (fun e _ bit => assign e x bit)
              (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
        ∑ b : Fin (numGad ^ numPairs sub),
          ∑ assign' : (e' : Fin (E_out sub.1)) → (x' : Fin μ_out → Bool) →
              Fin (width_out sub b e' x') → Bool,
            ∏ v' : Fin (3 * r * H), ∏ x' : Fin μ_out → Bool,
              if isFrozen_out v' then
                ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                    frozenPos_out sub vx = (v', x'))).attach,
                  table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                    (fun e he bit =>
                      Sum.casesOn (motive := fun _ => Bool) (tetherOut sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                        (fun p => assign' p.1 x' p.2.2)
                        (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
                    (fun e he bit =>
                      Sum.casesOn (motive := fun _ => Bool) (tetherIn sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                        (fun p => assign' p.1 x' p.2.2)
                        (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
              else
                ∑ intA : (ib : Fin (cellNumIntBundles sub b v' x')) →
                    Fin (cellIntBundleWidth sub b v' x' ib) → Bool,
                  (∏ q : Fin (cellNumIn sub b v' x'),
                    let vx := cellInList sub b v' x' q
                    table vx.1 vx.2 (fun _ => false)
                      (fun e he bit =>
                        Sum.casesOn (motive := fun _ => Bool) (inPortWireOut sub b v' x' q e he bit)
                          (fun p => intA p.1 p.2)
                          (fun op => Sum.casesOn (motive := fun _ => Bool) op
                            (fun p => assign' p.1 x' p.2.2)
                            (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))
                      (fun e he bit =>
                        Sum.casesOn (motive := fun _ => Bool) (inPortWireIn sub b v' x' q e he bit)
                          (fun p => intA p.1 p.2)
                          (fun op => Sum.casesOn (motive := fun _ => Bool) op
                            (fun p => assign' p.1 x' p.2.2)
                            (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))) *
                  (∏ a : Fin (cellNumAux sub b v' x'),
                    ι (gadTab_z
                      (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2 fun p =>
                      Sum.casesOn (motive := fun _ => Bool) (auxPortWire sub b v' x' a p)
                        (fun q => intA q.1 q.2)
                        (fun op => Sum.casesOn (motive := fun _ => Bool) op
                          (fun q => assign' q.1 x' q.2.2)
                          (fun q => assign' q.1 (xorVec x' (shift_out sub.1 q.1)) q.2.2))))) ∧
      (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), (X_out sub b : ℝ) ≤ (X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ)) ∧
      ((∑ sub : SubParam, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
        (Fintype.card SubParam : ℝ) ≤
        ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra)

private lemma transport_SubroundConclusion
    {k : Type} [Field k] {numGad : ℕ} {lam : ℝ}
    {H E μ ϱ D_full B u S_scale K_1 A c_B_sub c_deg c_nabla_sub : ℕ}
    {σ ρ_sub : ℝ}
    {isFrozen : Fin H → Bool} {src dst : Fin E → Fin H}
    {shift : Fin E → (Fin μ → Bool)} {width : Fin E → (Fin μ → Bool) → ℕ}
    {loadNat : Fin H → (Fin μ → Bool) → ℕ}
    {αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ))}
    {X₁ X₂ T : ℕ} {Z_q E_extra : ℝ}
    {z : ℕ} {siteArity : ℕ → Fin numGad → Fin 6 → ℕ}
    {gadTab_z : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArity z γ v) → Bool) → k}
    {isTether₁ isTether₂ : Fin E → Bool}
    {highBits₁ highBits₂ : (Fin μ → Bool) → (Fin (μ - ϱ) → Bool)}
    {lowBits₁ lowBits₂ : (Fin μ → Bool) → (Fin ϱ → Bool)}
    {isZeroAct₁ isZeroAct₂ : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → Bool}
    {colSlotOf₁ colSlotOf₂ : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ}
    {packIdx₁ packIdx₂ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ}
    {slotTarget₁ slotTarget₂ : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → Option (Fin H × Fin (2 ^ (μ - ϱ)) × ℕ)}
    {greedyAssign₁ greedyAssign₂ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin A → Option (Fin K_1 × ℕ)}
    {numPairs₁ numPairs₂ savedHalf₁ savedHalf₂ : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → ℕ}
    (h : SubroundConclusion k numGad lam H E μ ϱ D_full B u S_scale K_1 A c_B_sub c_deg c_nabla_sub
      σ ρ_sub isFrozen src dst shift width loadNat αPerm X₁ T Z_q E_extra z siteArity gadTab_z
      isTether₁ highBits₁ lowBits₁ isZeroAct₁ colSlotOf₁ packIdx₁ slotTarget₁ greedyAssign₁ numPairs₁ savedHalf₁)
    (hX : X₁ = X₂) (ht : isTether₁ = isTether₂) (hhi : highBits₁ = highBits₂) (hlo : lowBits₁ = lowBits₂)
    (hz : isZeroAct₁ = isZeroAct₂) (hcs : colSlotOf₁ = colSlotOf₂) (hpi : packIdx₁ = packIdx₂)
    (hst : slotTarget₁ = slotTarget₂) (hgr : greedyAssign₁ = greedyAssign₂)
    (hnp : numPairs₁ = numPairs₂) (hs : savedHalf₁ = savedHalf₂) :
    SubroundConclusion k numGad lam H E μ ϱ D_full B u S_scale K_1 A c_B_sub c_deg c_nabla_sub
      σ ρ_sub isFrozen src dst shift width loadNat αPerm X₂ T Z_q E_extra z siteArity gadTab_z
      isTether₂ highBits₂ lowBits₂ isZeroAct₂ colSlotOf₂ packIdx₂ slotTarget₂ greedyAssign₂ numPairs₂ savedHalf₂ := by
  subst hX; subst ht; subst hhi; subst hlo; subst hz; subst hcs; subst hpi; subst hst; subst hgr; subst hnp; subst hs
  exact h

private lemma solution_body_SR
    {k : Type} [Field k]
    {H E μ ϱ Δ D_full B u S_scale b_gad numGad A : ℕ} {lam : ℝ}
    (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam)
    (G : D.SRGreedy)
    (D_full_out : ℕ) (T : ℕ) (Z_q σ E_extra : ℝ)
    (gadTab_z : (γ : Fin numGad) → (v : Fin 6) →
      (Fin (siteArityOf b_gad D.bundles D.zUnit γ v) → Bool) → k)
    (hgad_id : ∀ (K : Type) [Field K] (ι : k →+* K)
      (xA xB xC xD : Fin (b_gad * D.zUnit) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (D.bundles γ e * D.zUnit) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (if v.1 < 4 then b_gad * D.zUnit else 0) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (if (E_perm e).1 = v ∨ (E_perm e).2 = v then D.bundles γ e * D.zUnit else 0) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι (gadTab_z γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0)
    (hlog_D : Nat.log 2 (2 * D_full_out) ≤ 512 * (sAct Δ + 10) * Nat.log 2 (2 * D_full))
    (hhost : ∀ α,
      (∀ e', ¬(D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.src_out α e')) = true ∧
               D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.dst_out α e')) = true)) ∧
      (∀ v', D.isFrozen (originPos (H := H) (ϱ := ϱ) v') = false →
        (Finset.univ.filter (fun e' =>
          (!D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.src_out α e')) &&
           !D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.dst_out α e'))) = true ∧ D.src_out α e' = v')).card +
        (Finset.univ.filter (fun e' =>
          (!D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.src_out α e')) &&
           !D.isFrozen (originPos (H := H) (ϱ := ϱ) (D.dst_out α e'))) = true ∧ D.dst_out α e' = v')).card ≤
        2 * (Δ + 1) ^ 3 * (K_rc (sAct Δ)) ^ 3) ∧
      (∀ v',
        (Finset.univ.filter (fun e' => D.src_out α e' = v')).card +
        (Finset.univ.filter (fun e' => D.dst_out α e' = v')).card ≤ D_full_out) ∧
      (∀ e', ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
        len ≤ 3 ∧ walk 0 = originPos (H := H) (ϱ := ϱ) (D.src_out α e') ∧
        walk (Fin.last len) = originPos (H := H) (ϱ := ϱ) (D.dst_out α e') ∧
        ∀ j : Fin len, ∃ e : Fin E,
          (D.src e = walk j.castSucc ∧ D.dst e = walk j.succ) ∨
          (D.dst e = walk j.castSucc ∧ D.src e = walk j.succ)))
    (hexp :
      (∑ sub : SRData.SubParam ϱ,
        ((D.X_in : ℝ) - ((2 - lam) / 2) * ((D.ttIntHalf sub + D.numPairs sub * u : ℕ) : ℝ))) /
        (Fintype.card (SRData.SubParam ϱ) : ℝ) ≤
      (1 - (2 - lam) / 32) * (D.X_in : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) :
    SubroundConclusion k numGad lam H E μ ϱ D_full B u S_scale (K1Of Δ) A
      (100 * A) (2 * (Δ + 1) ^ 3 * (K_rc (sAct Δ)) ^ 3) (512 * (sAct Δ + 10))
      σ (1 - (2 - lam) / 32)
      D.isFrozen D.src D.dst D.shift D.width D.loadNat D.αPerm
      D.X_in T Z_q E_extra D.zUnit (siteArityOf b_gad D.bundles) gadTab_z
      D.isTether D.highBits D.lowBits D.isZeroAct D.colSlotOf D.packIdx D.slotTarget
      D.greedyAssign D.numPairs (fun sub => D.ttIntHalf sub + D.numPairs sub * u) := by
  unfold SubroundConclusion
  refine ⟨D.E_out, D_full_out, D.src_out, D.dst_out, D.shift_out,
    D.width_out G, D.takeCol, D.cellNumIn, D.cellInList,
    D.cellNumAux G, D.cellAuxType G, D.cellNumIntBundles G, D.cellIntBundleWidth G,
    D.numAtomOuter G, D.atomWidth G, D.atomSrc G, D.atomDst G,
    D.atomHostEdge G, D.atomEdgeOff G, D.cellNumAtt G, D.cellAtt G, ?_⟩
  refine ⟨D.inPortWireOut G, D.inPortWireIn G, D.auxPortWire G,
    D.tetherOut G, D.tetherIn G, D.tetherOutSlice G, D.tetherInSlice G,
    hlog_D, hhost, ?_, ?_, ?_, hexp⟩
  · intro sub b
    refine ⟨D.width_out_dvd_z G sub b, D.width_out_guard G sub b, ?_, fun _ _ => rfl,
      D.outer_fanout_le_two G sub b, D.frozen_pos_props sub, D.frozen_load_and_width_bounds G sub b,
      ?_, ?_, D.active_partition_spec sub b, ?_, D.global_aux_arity_le G sub b⟩
    · intro a
      have hsp := D.atomHostEdge_spec G sub b a
      exact ⟨D.postW_pos G sub b (D.outerEquiv G sub b a).1, (D.outerEquiv G sub b a).2,
        hsp.1, hsp.2.1, hsp.2.2, D.atomEdgeOff_add_le G sub b a⟩
    · intro v' x' vx hvx e he bit
      have h := D.tetherOut_slice_spec G sub b v' x' vx hvx e he bit
      cases ht : D.tetherOut G sub b v' x' vx hvx e he bit with
      | inl p => rcases p with ⟨e', hsrc, bit'⟩; rw [ht] at h; exact h
      | inr p => rcases p with ⟨e', hdst, bit'⟩; rw [ht] at h; exact h
    · intro v' x' vx hvx e he bit
      have h := D.tetherIn_slice_spec G sub b v' x' vx hvx e he bit
      cases ht : D.tetherIn G sub b v' x' vx hvx e he bit with
      | inl p => rcases p with ⟨e', hsrc, bit'⟩; rw [ht] at h; exact h
      | inr p => rcases p with ⟨e', hdst, bit'⟩; rw [ht] at h; exact h
    · intro v' x' hact
      have hwi := D.cell_width_and_int_bounds G sub b v' x' hact
      have haux := D.cell_aux_bounds G sub b v' x' hact
      have h20 : 20 * A * B ≤ 100 * A * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul_right A (by decide))
      refine ⟨hwi.1, D.cell_loadNat_le G sub b v' x' hact, le_trans haux.2.2 h20, hwi.2.1,
        haux.2.1, hwi.2.2, D.cell_guard_bounds G sub b v' x' hact, ?_,
        D.int_fanout_le_two G sub b v' x', D.cellAtt_field_bounds G sub b v' x', ?_, ?_, ?_⟩
      · intro q
        have hp := D.cellInList_props G sub b v' x' q
        refine ⟨hp.1, hp.2.1, ?_⟩
        rcases hp.2.2 with heq | ⟨e, he⟩
        · exact ⟨0, fun _ => originPos (H := H) (ϱ := ϱ) v', Nat.zero_le 1, rfl, heq, fun j => Fin.elim0 j⟩
        · exact ⟨1, ![originPos (H := H) (ϱ := ϱ) v', (D.cellInList sub b v' x' q).1], le_rfl, rfl, rfl,
            fun j => ⟨e, by fin_cases j; exact he⟩⟩
      · intro q e he bit
        rcases D.inPortWireOut_att_exists G sub b v' x' q e he bit with ⟨j, h0, h1, h2, h3, h4, h5⟩
        refine ⟨j, h0, h1, h2, h3, h4, ?_⟩
        cases hw : D.inPortWireOut G sub b v' x' q e he bit with
        | inl p => rcases p with ⟨ib, off⟩; rw [hw] at h5; exact h5
        | inr op =>
          rw [hw] at h5
          rcases h5 with ⟨ao, off, ha, hb, hc, hd⟩
          refine ⟨ao, off, ha, hb, hc, ?_⟩
          cases op with
          | inl p => rcases p with ⟨e', hsrc, bit'⟩; exact hd
          | inr p => rcases p with ⟨e', hdst, bit'⟩; exact hd
      · intro q e he bit
        rcases D.inPortWireIn_att_exists G sub b v' x' q e he bit with ⟨j, h0, h1, h2, h3, h4, h5⟩
        refine ⟨j, h0, h1, h2, h3, h4, ?_⟩
        cases hw : D.inPortWireIn G sub b v' x' q e he bit with
        | inl p => rcases p with ⟨ib, off⟩; rw [hw] at h5; exact h5
        | inr op =>
          rw [hw] at h5
          rcases h5 with ⟨ao, off, ha, hb, hc, hd⟩
          refine ⟨ao, off, ha, hb, hc, ?_⟩
          cases op with
          | inl p => rcases p with ⟨e', hsrc, bit'⟩; exact hd
          | inr p => rcases p with ⟨e', hdst, bit'⟩; exact hd
      · intro a p
        rcases D.auxPortWire_att_exists G sub b v' x' a p with ⟨j, h0, h1, h4, h5⟩
        refine ⟨j, h0, h1, h4, ?_⟩
        cases hw : D.auxPortWire G sub b v' x' a p with
        | inl q => rcases q with ⟨ib, off⟩; rw [hw] at h5; exact h5
        | inr op =>
          rw [hw] at h5
          rcases h5 with ⟨ao, off, ha, hb, hc, hd⟩
          refine ⟨ao, off, ha, hb, hc, ?_⟩
          cases op with
          | inl q => rcases q with ⟨e', hsrc, bit'⟩; exact hd
          | inr q => rcases q with ⟨e', hdst, bit'⟩; exact hd
  · intro K _ ι extDeg hext table sub ext
    rw [D.exact_value_preservation G sub ι extDeg hext table ext gadTab_z hgad_id]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun assign' _ =>
      Finset.prod_congr rfl fun v' _ => Finset.prod_congr rfl fun x' _ => ?_
    dsimp only [originPos]
    by_cases hf : D.isFrozen ⟨v'.1 / (3 * 2 ^ ϱ), Nat.div_lt_of_lt_mul v'.2⟩ = true
    · simp only [hf, ite_true]
      refine Finset.prod_congr rfl fun vx _ => congrArg₂ (table _ _ _) ?_ ?_
      · funext e he bit
        cases D.tetherOut G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
        | inl p => rcases p with ⟨e', _, bit'⟩; rfl
        | inr p => rcases p with ⟨e', _, bit'⟩; rfl
      · funext e he bit
        cases D.tetherIn G sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit with
        | inl p => rcases p with ⟨e', _, bit'⟩; rfl
        | inr p => rcases p with ⟨e', _, bit'⟩; rfl
    · simp only [hf]
      refine Finset.sum_congr rfl fun intA _ => congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun q _ => congrArg₂ (table _ _ _) ?_ ?_
        · funext e he bit
          cases D.inPortWireOut G sub b v' x' q e he bit with
          | inl p => rcases p with ⟨ib, off⟩; rfl
          | inr op => cases op with
            | inl p => rcases p with ⟨e', _, bit'⟩; rfl
            | inr p => rcases p with ⟨e', _, bit'⟩; rfl
        · funext e he bit
          cases D.inPortWireIn G sub b v' x' q e he bit with
          | inl p => rcases p with ⟨ib, off⟩; rfl
          | inr op => cases op with
            | inl p => rcases p with ⟨e', _, bit'⟩; rfl
            | inr p => rcases p with ⟨e', _, bit'⟩; rfl
      · refine Finset.prod_congr rfl fun a _ => congrArg ι (congrArg _ (funext fun p => ?_))
        cases D.auxPortWire G sub b v' x' a p with
        | inl q => rcases q with ⟨ib, off⟩; rfl
        | inr op => cases op with
          | inl q => rcases q with ⟨e', _, bit'⟩; rfl
          | inr q => rcases q with ⟨e', _, bit'⟩; rfl
  · intro sub b
    exact D.X_out_le_savedHalf G sub b

private lemma solution_body
    (k : Type) [Field k]
    (b_gad numGad : ℕ) (lam : ℝ) (bundles : Fin numGad → Fin 8 → ℕ)
    (hb_gad : 1 ≤ b_gad) (hlam_pos : 0 < lam) (hlam_lt : lam < 2) (hnumGad : 1 ≤ numGad)
    (hbundles_sum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ))
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (K_1 A c_B_sub c_deg c_nabla_sub : ℕ) (hA_pos : 1 ≤ A)
    (hK1 : K_1 = K1Of Δ) (hcB : c_B_sub = 100 * A)
    (hcdeg : c_deg = 2 * (Δ + 1) ^ 3 * (K_rc (sAct Δ)) ^ 3)
    (hcnabla : c_nabla_sub = 512 * (sAct Δ + 10))
    (siteArity : ℕ → Fin numGad → Fin 6 → ℕ) (hsite : siteArity = siteArityOf b_gad bundles)
    (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ)
    (hϱ : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (hΔD : Δ ≤ D_full) (hu_pos : 1 ≤ u) (huB : u ≤ B)
    (hb_dvd : (2 * b_gad) ∣ u) (hS : 1 ≤ S_scale)
    (gadTab_z : (γ : Fin numGad) → (v : Fin 6) →
      (Fin (siteArity (u / (2 * b_gad)) γ v) → Bool) → k)
    (hgad_id : ∀ (K : Type) [Field K] (ι : k →+* K)
      (xA xB xC xD : Fin (b_gad * (u / (2 * b_gad))) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * (u / (2 * b_gad))) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (if v.1 < 4 then b_gad * (u / (2 * b_gad)) else 0) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * (u / (2 * b_gad)) else 0) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι (gadTab_z γ v fun p =>
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7)))))))))
                (p.cast (congrFun (congrFun (congrFun hsite (u / (2 * b_gad))) γ) v)))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (tethInc : Fin H → Fin D_full → Option (Fin E × Bool))
    (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ)))
    (colDepth : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ)
    (E_out : Fin (2 ^ ϱ - 1) → ℕ) (D_full_out : ℕ)
    (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * 2 ^ ϱ * H))
    (shift_out : ∀ α, Fin (E_out α) → (Fin (μ - ϱ) → Bool))
    (X T : ℕ) (Z_q E_extra : ℝ)
    (isActEdge isTether : Fin E → Bool)
    (highBits : (Fin μ → Bool) → (Fin (μ - ϱ) → Bool))
    (lowBits : (Fin μ → Bool) → (Fin ϱ → Bool))
    (isZeroAct : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → Bool)
    (colSlotOf : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ)
    (packIdx : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℕ)
    (packDem packHalfCount : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → ℕ → ℕ)
    (slotTarget : Fin (2 ^ ϱ - 1) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → Option (Fin H × Fin (2 ^ (μ - ϱ)) × ℕ))
    (ttHalfCount : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin K_1 → ℕ)
    (greedyAssign : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → Fin H → Fin (2 ^ (μ - ϱ)) → ℕ → Fin A → Option (Fin K_1 × ℕ))
    (numPairs ttIntHalf savedHalf : (Fin (2 ^ ϱ - 1) × (Fin ϱ → Bool) × Bool) → ℕ)
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (htethInc_iff : ∀ v : Fin H,
      ∀ (e : Fin E) (isDst : Bool),
        (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin D_full, tethInc v idx = some (e, isDst))
    (htethInc_inj : ∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂)
    (hact_dvd : ∀ e x, isActEdge e = true → u ∣ width e x)
    (hload_le : ∀ v x, loadNat v x ≤ S_scale * B)
    (hload_ge : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
                 (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤ loadNat v x)
    (hα_lin : ∀ α (i₁ i₂ : Fin (2 ^ ϱ)),
      (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
        (αPerm α i₁).1 ^^^ (αPerm α i₂).1)
    (hcolLoad : ∀ α v g i,
      let j := colDepth α v g i
      j ≤ ϱ ∧
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
          (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
        loadNat v (fun j' => if h : j'.1 < ϱ then natToBits i'.1 ⟨j'.1, h⟩
          else natToBits g.1 ⟨j'.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j'.2⟩)) ≤ A * S_scale * B)
    (hcolStep : ∀ α e g i,
      let shHi : Fin (2 ^ (μ - ϱ)) := ⟨bitsToNat (highBits (shift e)), bitsToNat_lt _⟩
      let shLo : Fin (2 ^ ϱ) := ⟨bitsToNat (lowBits (shift e)), bitsToNat_lt _⟩
      let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ shHi.1, Nat.xor_lt_two_pow g.2 shHi.2⟩
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ shLo.1, Nat.xor_lt_two_pow i.2 shLo.2⟩
      let j₁ := colDepth α (src e) g i
      let j₂ := colDepth α (dst e) g' i'
      j₁ ≤ j₂ + edgeStep Δ D_full (isTether e) ∧
      j₂ ≤ j₁ + edgeStep Δ D_full (isTether e))
    (hlog_D : Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full))
    (hhost : ∀ α,
      (∀ e', ¬(isFrozen (originPos (H := H) (ϱ := ϱ) (src_out α e')) = true ∧
               isFrozen (originPos (H := H) (ϱ := ϱ) (dst_out α e')) = true)) ∧
      (∀ v', isFrozen (originPos (H := H) (ϱ := ϱ) v') = false →
        (Finset.univ.filter (fun e' =>
          (!isFrozen (originPos (H := H) (ϱ := ϱ) (src_out α e')) &&
           !isFrozen (originPos (H := H) (ϱ := ϱ) (dst_out α e'))) = true ∧ src_out α e' = v')).card +
        (Finset.univ.filter (fun e' =>
          (!isFrozen (originPos (H := H) (ϱ := ϱ) (src_out α e')) &&
           !isFrozen (originPos (H := H) (ϱ := ϱ) (dst_out α e'))) = true ∧ dst_out α e' = v')).card ≤
        c_deg) ∧
      (∀ v',
        (Finset.univ.filter (fun e' => src_out α e' = v')).card +
        (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
      (∀ e', ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
        len ≤ 3 ∧ walk 0 = originPos (H := H) (ϱ := ϱ) (src_out α e') ∧
        walk (Fin.last len) = originPos (H := H) (ϱ := ϱ) (dst_out α e') ∧
        ∀ j : Fin len, ∃ e : Fin E,
          (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
          (dst e = walk j.castSucc ∧ src e = walk j.succ)))
    (hex_act : ∀ α (v₀ : Fin H) (sl₀ : ℕ) (st1 st2 st3 : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
       (oa1 oa2 oa3 : Option (Fin Δ)) (rc1 rc2 rc3 : Fin (K_rc (sAct Δ))),
      let stepAct1 (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool)) (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) :=
        let v := st.1; let sl := st.2.1; let sh := st.2.2
        if isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
        else Option.elim oa
          (if rc.1 = 0 then some (v, sl, sh) else none)
          fun aIdx =>
            Option.elim (actInc v aIdx) none fun p =>
              let e := p.1; let isDst := p.2
              let v' := if isDst then src e else dst e
              let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
              Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (αPerm α lo_e).1 rc.1)
                none fun jp =>
                  if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                    some (v', colSlot jp.1 jp.2, xorVec sh (fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩))
                  else none
      stepAct1 (v₀, sl₀, fun _ => false) oa1 rc1 = some st1 →
      stepAct1 st1 oa2 rc2 = some st2 →
      stepAct1 st2 oa3 rc3 = some st3 →
      ∃ e' : Fin (E_out α),
        src_out α e' = mkHostPos (H := H) (ϱ := ϱ) v₀ sl₀ ∧
        dst_out α e' = mkHostPos (H := H) (ϱ := ϱ) st3.1 st3.2.1 ∧
        shift_out α e' = st3.2.2)
    (hex_teth : ∀ α (v_f : Fin H) (sl_f : ℕ) (st1 st2 : Fin H × ℕ × (Fin (μ - ϱ) → Bool))
       (tIdx : Fin D_full) (rc_t : Fin (K_rc (sTeth D_full)))
       (oa : Option (Fin Δ)) (rc_a : Fin (K_rc (sAct Δ))),
      let stepTeth1 :=
        if isFrozen v_f = false ∨ !(sl_f < 2 * 2 ^ ϱ - 1) then none
        else Option.elim (tethInc v_f tIdx) none fun p =>
          let e := p.1; let isDst := p.2
          let v_a0 := if isDst then src e else dst e
          let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
          Option.elim (applyRelCode ϱ (sTeth D_full) (depthOfSlot sl_f) (prefixOfSlot sl_f) (αPerm α lo_e).1 rc_t.1)
            none fun jp =>
              if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                some (v_a0, colSlot jp.1 jp.2, fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩)
              else none
      let stepAct1 (st : Fin H × ℕ × (Fin (μ - ϱ) → Bool)) (oa : Option (Fin Δ)) (rc : Fin (K_rc (sAct Δ))) :=
        let v := st.1; let sl := st.2.1; let sh := st.2.2
        if isFrozen v = true ∨ !(sl < 2 * 2 ^ ϱ - 1) then none
        else Option.elim oa
          (if rc.1 = 0 then some (v, sl, sh) else none)
          fun aIdx =>
            Option.elim (actInc v aIdx) none fun p =>
              let e := p.1; let isDst := p.2
              let v' := if isDst then src e else dst e
              let lo_e : Fin (2 ^ ϱ) := ⟨bitsToNat (fun j : Fin ϱ => shift e ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩), bitsToNat_lt _⟩
              Option.elim (applyRelCode ϱ (sAct Δ) (depthOfSlot sl) (prefixOfSlot sl) (αPerm α lo_e).1 rc.1)
                none fun jp =>
                  if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                    some (v', colSlot jp.1 jp.2, xorVec sh (fun j : Fin (μ - ϱ) => shift e ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩))
                  else none
      stepTeth1 = some st1 →
      stepAct1 st1 oa rc_a = some st2 →
      ∃ e' : Fin (E_out α),
        src_out α e' = mkHostPos (H := H) (ϱ := ϱ) v_f sl_f ∧
        dst_out α e' = mkHostPos (H := H) (ϱ := ϱ) st2.1 st2.2.1 ∧
        shift_out α e' = st2.2.2)
    (hpack_lt : ∀ sub v g i, isFrozen v = false → isZeroAct v g i = false → packIdx sub v g i < A)
    (hgreedy_inv : ∀ sub v g sl, isFrozen v = false →
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
          packDem sub v g sl m.1) ≤ S_scale * u * ttHalfCount sub v g sl rIdx) ∧
      (∀ rIdx : Fin K_1,
        (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
          packHalfCount sub v g sl m.1) ≤ ttHalfCount sub v g sl rIdx) ∧
      (∀ m rIdx off, greedyAssign sub v g sl m = some (rIdx, off) →
        off + packHalfCount sub v g sl m.1 ≤ ttHalfCount sub v g sl rIdx ∧
        off = ∑ j ∈ Finset.univ.filter (fun j : Fin A =>
            j.1 < m.1 ∧ ∃ o, greedyAssign sub v g sl j = some (rIdx, o)),
          packHalfCount sub v g sl j.1))
    (hexp :
      (∑ sub : SRData.SubParam ϱ, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
        (Fintype.card (SRData.SubParam ϱ) : ℝ) ≤
      (1 - (2 - lam) / 32) * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra)
    (h_isAct : isActEdge = fun e => !isFrozen (src e) && !isFrozen (dst e))
    (h_isTeth : isTether = fun e => isFrozen (src e) != isFrozen (dst e))
    (h_hi : highBits = fun x j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩)
    (h_lo : lowBits = fun x j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩)
    (h_X : X = ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true), ∑ x : Fin μ → Bool, width e x)
    (h_isZero : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.isZeroAct = isZeroAct)
    (h_colSlot : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.αPerm = αPerm → D.colDepth = colDepth → D.colSlotOf = colSlotOf)
    (h_packIdx : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.loadNat = loadNat → D.αPerm = αPerm → D.colDepth = colDepth → D.packIdx = packIdx)
    (h_packDem : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.loadNat = loadNat → D.αPerm = αPerm → D.colDepth = colDepth → D.packDem = packDem)
    (h_packHalf : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.loadNat = loadNat → D.actInc = actInc → D.αPerm = αPerm → D.colDepth = colDepth →
      D.packHalfCount = packHalfCount)
    (h_slotTarget : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.src = src → D.dst = dst → D.shift = shift → D.actInc = actInc → D.αPerm = αPerm →
      ∀ α v g sl rIdx, D.slotTarget α v g sl rIdx = slotTarget α v g sl ⟨rIdx.1, hK1 ▸ rIdx.2⟩)
    (h_ttHalf : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.actInc = actInc → D.αPerm = αPerm → D.colDepth = colDepth →
      ∀ sub v g sl rIdx, D.ttHalfCount sub v g sl rIdx = ttHalfCount sub v g sl ⟨rIdx.1, hK1 ▸ rIdx.2⟩)
    (h_ttInt : ∀ (D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam),
      D.isFrozen = isFrozen → D.src = src → D.dst = dst → D.shift = shift → D.width = width →
      D.αPerm = αPerm → D.colDepth = colDepth → D.ttIntHalf = ttIntHalf)
    (h_greedy_eq : ∀ sub v g sl,
      greedyAssign sub v g sl =
        (Fin.foldl A
          (fun (st : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool)
              (m : Fin A) =>
            let remCap := st.1; let usedH := st.2.1; let asgn := st.2.2.1; let stopped := st.2.2.2
            let km := packHalfCount sub v g sl m.1
            let dm := packDem sub v g sl m.1
            if stopped || decide (km = 0) then st
            else Option.elim ((List.finRange K_1).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
              (remCap, usedH, asgn, true)
              fun rIdx =>
                (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
                 fun r' => if r' = rIdx then usedH r' + km else usedH r',
                 fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
                 false))
          (fun rIdx => S_scale * u * ttHalfCount sub v g sl rIdx, fun _ => 0, fun _ => none, false)).2.2.1)
    (h_numPairs_eq : ∀ sub,
      numPairs sub = ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ sl : Fin (2 * 2 ^ ϱ),
        if isFrozen v then 0
        else ∑ m : Fin A, if (greedyAssign sub v g sl.1 m).isSome then packHalfCount sub v g sl.1 m.1 else 0)
    (h_saved_eq : ∀ sub, savedHalf sub = ttIntHalf sub + numPairs sub * u) :
    SubroundConclusion k numGad lam H E μ ϱ D_full B u S_scale K_1 A
      c_B_sub c_deg c_nabla_sub
      σ (1 - (2 - lam) / 32)
      isFrozen src dst shift width loadNat αPerm
      X T Z_q E_extra (u / (2 * b_gad)) siteArity gadTab_z
      isTether highBits lowBits isZeroAct colSlotOf packIdx slotTarget
      greedyAssign numPairs savedHalf := by
  subst hK1; subst hcB; subst hcdeg; subst hcnabla; subst hsite
  let D : SRData H E μ ϱ Δ D_full B u S_scale b_gad numGad A lam :=
    { hϱ := hϱ, hϱμ := hϱμ, hΔ := hΔ, hΔD := hΔD, hu_pos := hu_pos, huB := huB,
      hb_gad := hb_gad, hb_dvd := hb_dvd, hS := hS, hlam_pos := hlam_pos, hlam_lt := hlam_lt,
      hnumGad := hnumGad, hA_pos := hA_pos, bundles := bundles, hbundles_sum := hbundles_sum,
      isFrozen := isFrozen, src := src, dst := dst, shift := shift, width := width,
      loadNat := loadNat, actInc := actInc, tethInc := tethInc, hnoFF := hnoFF,
      hactInc_iff := fun v hv e isDst => by rw [← congrFun h_isAct e]; exact hactInc_iff v hv e isDst,
      hactInc_inj := hactInc_inj,
      htethInc_iff := fun v e isDst => by rw [← congrFun h_isTeth e]; exact htethInc_iff v e isDst,
      htethInc_inj := htethInc_inj,
      hact_dvd := fun e x => by rw [← congrFun h_isAct e]; exact hact_dvd e x,
      hload_le := hload_le, hload_ge := hload_ge,
      αPerm := αPerm, colDepth := colDepth, hα_lin := hα_lin,
      hcolLoad := hcolLoad,
      hcolStep := by
        intro α e g i
        have hc := hcolStep α e g i
        rw [h_isTeth, h_hi, h_lo] at hc
        exact hc,
      E_out := E_out, src_out := src_out, dst_out := dst_out, shift_out := shift_out,
      hex_act := hex_act, hex_teth := hex_teth }
  have e_isTeth : D.isTether = isTether := h_isTeth.symm
  have e_hi : D.highBits = highBits := h_hi.symm
  have e_lo : D.lowBits = lowBits := h_lo.symm
  have e_X : D.X_in = X := by
    rw [h_X, h_isAct]; rfl
  have e_isZero : D.isZeroAct = isZeroAct := h_isZero D rfl rfl rfl rfl rfl
  have e_colSlot : D.colSlotOf = colSlotOf := h_colSlot D rfl rfl
  have e_packIdx : D.packIdx = packIdx := h_packIdx D rfl rfl rfl rfl rfl rfl rfl rfl
  have e_packDem : D.packDem = packDem := h_packDem D rfl rfl rfl rfl rfl rfl rfl rfl
  have e_packHalf : D.packHalfCount = packHalfCount := h_packHalf D rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have e_slotTarget : D.slotTarget = slotTarget :=
    funext fun α => funext fun v => funext fun g => funext fun sl => funext fun rIdx =>
      h_slotTarget D rfl rfl rfl rfl rfl α v g sl rIdx
  have e_ttHalf : D.ttHalfCount = ttHalfCount :=
    funext fun sub => funext fun v => funext fun g => funext fun sl => funext fun rIdx =>
      h_ttHalf D rfl rfl rfl rfl rfl rfl rfl rfl sub v g sl rIdx
  have e_ttInt : D.ttIntHalf = ttIntHalf := h_ttInt D rfl rfl rfl rfl rfl rfl rfl
  have e_greedy : D.greedyAssign = greedyAssign := by
    funext sub v g sl
    rw [h_greedy_eq sub v g sl]
    unfold SRData.greedyAssign
    refine congrArg (fun (x : (Fin (K1Of Δ) → ℕ) × (Fin (K1Of Δ) → ℕ) × (Fin A → Option (Fin (K1Of Δ) × ℕ)) × Bool) => x.2.2.1) (fin_foldl_congr ?_ ?_)
    · funext st m; rw [e_packHalf, e_packDem]
    · exact congrArg (fun f => (f, fun _ => 0, fun _ => none, false))
        (funext fun rIdx => congrArg (S_scale * u * ·) (congrFun (congrFun (congrFun (congrFun (congrFun e_ttHalf sub) v) g) sl) rIdx))
  have e_numPairs : D.numPairs = numPairs := by
    funext sub
    rw [h_numPairs_eq sub]
    unfold SRData.numPairs SRData.numPairsCol
    rw [e_greedy, e_packHalf]
  have e_saved : (fun sub => D.ttIntHalf sub + D.numPairs sub * u) = savedHalf := by
    funext sub
    rw [h_saved_eq sub, e_ttInt, e_numPairs]
  let G : D.SRGreedy :=
    { hpack_lt := by rw [e_isZero, e_packIdx]; exact hpack_lt
      hgreedy_dem := by rw [e_greedy, e_packDem, e_ttHalf]; exact fun sub v g sl hv => (hgreedy_inv sub v g sl hv).1
      hgreedy_half := by rw [e_greedy, e_packHalf, e_ttHalf]; exact fun sub v g sl hv => (hgreedy_inv sub v g sl hv).2.1
      hgreedy_off := by rw [e_greedy, e_packHalf, e_ttHalf]; exact fun sub v g sl hv => (hgreedy_inv sub v g sl hv).2.2 }
  have hexp_SR :
      (∑ sub : SRData.SubParam ϱ,
        ((D.X_in : ℝ) - ((2 - lam) / 2) * ((D.ttIntHalf sub + D.numPairs sub * u : ℕ) : ℝ))) /
        (Fintype.card (SRData.SubParam ϱ) : ℝ) ≤
      (1 - (2 - lam) / 32) * (D.X_in : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra := by
    rw [e_X]; simp_rw [congrFun e_saved]; exact hexp
  have hSR := solution_body_SR D G D_full_out T Z_q σ E_extra gadTab_z hgad_id hlog_D hhost hexp_SR
  exact transport_SubroundConclusion hSR e_X e_isTeth e_hi e_lo e_isZero e_colSlot e_packIdx
    e_slotTarget e_greedy e_numPairs e_saved

end SimpleOmega94.HalvingSubround

section
attribute [local irreducible] Nat.clog
open SimpleOmega94 in
theorem solution
    (k : Type) [Field k]
    (b_gad numGad : ℕ) (lam : ℝ) (bundles : Fin numGad → Fin 8 → ℕ)
    (hb_gad : 1 ≤ b_gad) (hlam_pos : 0 < lam) (hlam_lt : lam < 2) (hnumGad : 1 ≤ numGad)
    (hbundles_sum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ))
    (gadTab : ∀ (z : ℕ), 1 ≤ z → (γ : Fin numGad) → (v : Fin 6) →
      let E_perm : Fin 8 → Fin 6 × Fin 6 :=
        ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
      let extBits : ℕ := if v.1 < 4 then b_gad * z else 0
      let edgeLen (e : Fin 8) : ℕ :=
        if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
      (Fin (extBits + (edgeLen 0 + (edgeLen 1 + (edgeLen 2 + (edgeLen 3 +
        (edgeLen 4 + (edgeLen 5 + (edgeLen 6 + edgeLen 7)))))))) → Bool) → k)
    (hgad_id : ∀ (K : Type) [Field K] (ι : k →+* K) (z : ℕ) (hz : 1 ≤ z)
      (xA xB xC xD : Fin (b_gad * z) → Bool),
      let E_perm : Fin 8 → Fin 6 × Fin 6 :=
        ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
      let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
      let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
        if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (extBits v) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
              else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
              else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
              else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
              else false
            let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast (if_pos h))
              else fun _ => false
            ι (gadTab z hz γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let E_perm : Fin 8 → Fin 6 × Fin 6 :=
      ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
    let siteArity (z : ℕ) (γ : Fin numGad) (v : Fin 6) : ℕ :=
      (if v.1 < 4 then b_gad * z else 0) +
        ((if (E_perm 0).1 = v ∨ (E_perm 0).2 = v then bundles γ 0 * z else 0) +
         ((if (E_perm 1).1 = v ∨ (E_perm 1).2 = v then bundles γ 1 * z else 0) +
          ((if (E_perm 2).1 = v ∨ (E_perm 2).2 = v then bundles γ 2 * z else 0) +
           ((if (E_perm 3).1 = v ∨ (E_perm 3).2 = v then bundles γ 3 * z else 0) +
            ((if (E_perm 4).1 = v ∨ (E_perm 4).2 = v then bundles γ 4 * z else 0) +
             ((if (E_perm 5).1 = v ∨ (E_perm 5).2 = v then bundles γ 5 * z else 0) +
              ((if (E_perm 6).1 = v ∨ (E_perm 6).2 = v then bundles γ 6 * z else 0) +
               (if (E_perm 7).1 = v ∨ (E_perm 7).2 = v then bundles γ 7 * z else 0))))))))
    let b_star : ℕ := 2 * b_gad
    let ρ_sub : ℝ := 1 - (2 - lam) / 32
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * K_rc s_c
      let A : ℕ := 2 ^ Nat.clog 2 (1024 * (1 + K_1))
      let c_sub : ℕ := 2 * K_1 + 1
      let c_B_sub : ℕ := 100 * A
      let c_deg : ℕ := 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
      let c_nabla_sub : ℕ := 512 * (s_c + 10)
      ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (hϱμ : ϱ ≤ μ), Δ ≤ D_full → ∀ (hu_pos : 1 ≤ u), u ≤ B → ∀ (hb_dvd : b_star ∣ u),
        1 ≤ S_scale → c_sub ≤ 2 ^ ϱ →
        ((c_sub * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let μ_out : ℕ := μ - ϱ
          let z : ℕ := u / b_star
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let highBits (x : Fin μ → Bool) : Fin μ_out → Bool :=
            fun j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩
          let lowBits (x : Fin μ → Bool) : Fin ϱ → Bool :=
            fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩
          let joinVec (g : Fin μ_out → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
            fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j.2⟩
          let xOf (g : Fin (2 ^ μ_out)) (i : Fin r) : Fin μ → Bool :=
            joinVec (natToBits g.1) (natToBits i.1)
          let shiftHi (e : Fin E) : Fin (2 ^ μ_out) :=
            ⟨bitsToNat (highBits (shift e)), bitsToNat_lt _⟩
          let shiftLo (e : Fin E) : Fin r :=
            ⟨bitsToNat (lowBits (shift e)), bitsToNat_lt _⟩
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let X : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true),
              ∑ x : Fin μ → Bool, width e x
          let T : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isTether e = true),
              ∑ x : Fin μ → Bool, width e x
          let Z_q : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = true),
              ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let E_extra : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = false),
              ∑ x : Fin μ → Bool,
                ((loadNat v x - S_scale * (outWidth v x + inWidth v x) : ℕ) : ℝ)) /
              (S_scale : ℝ)
          let graphDistLe (d : ℕ) (u₀ v₀ : Fin H) : Prop :=
            ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
              len ≤ d ∧ walk 0 = u₀ ∧ walk (Fin.last len) = v₀ ∧
              ∀ j : Fin len, ∃ e : Fin E,
                (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
                (dst e = walk j.castSucc ∧ src e = walk j.succ)
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          ∀ (αPerm : Fin (r - 1) → Equiv.Perm (Fin r))
            (colDepth : Fin (r - 1) → Fin H → Fin (2 ^ μ_out) → Fin r → ℕ),
            (∀ α (i₁ i₂ : Fin r),
              (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
                (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
            (∀ α v g i,
              let j := colDepth α v g i
              j ≤ ϱ ∧
              (∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
                loadNat v (xOf g i')) ≤ A * S_scale * B) →
            (∀ α e g i,
              let g' : Fin (2 ^ μ_out) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
              let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
              let j₁ := colDepth α (src e) g i
              let j₂ := colDepth α (dst e) g' i'
              j₁ ≤ j₂ + edgeStep Δ D_full (isTether e) ∧
              j₂ ≤ j₁ + edgeStep Δ D_full (isTether e)) →
            (let colCount (α : Fin (r - 1)) : ℕ :=
               ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out),
                 (Finset.univ.image fun i : Fin r =>
                   let j := colDepth α v g i
                   (j, (αPerm α i).1 >>> (ϱ - j))).card
             (∑ α : Fin (r - 1), (colCount α : ℝ)) / ((r - 1 : ℕ) : ℝ) ≤
               ((H * 2 ^ μ_out : ℕ) : ℝ) +
               (12 / ((A * S_scale * B : ℕ) : ℝ)) *
                 ∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) →
            let SubParam := Fin (r - 1) × (Fin ϱ → Bool) × Bool
            let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
            let isZeroAct (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : Bool :=
              !isFrozen v && decide (outWidth v (xOf g i) + inWidth v (xOf g i) = 0)
            let colSlotOf (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let j := colDepth α v g i
              colSlot j ((αPerm α i).1 >>> (ϱ - j))
            let thinPref (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  isZeroAct v g i' = false ∧
                  affineColor ϱ φ b₀ i'.1 = false ∧
                  colSlotOf α v g i' = colSlotOf α v g i ∧
                  (αPerm α i').1 < (αPerm α i).1),
                loadNat v (xOf g i')
            let packIdx (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              thinPref sub v g i / (S_scale * B)
            let packDem (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                loadNat v (xOf g i)
            let edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              if isDst then width e (xorVec (xOf g i) (shift e)) else width e (xOf g i)
            let actWidthAt (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 (fun p => edgeWidthAt p.1 p.2 g i)
            let packHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                (actWidthAt v g i / u)
            let slotTarget (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : Option (Fin H × Fin (2 ^ μ_out) × ℕ) :=
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c,
                Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc s_c) ▸ rIdx.2)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) none fun p =>
                let e := p.1; let isDst := p.2
                let v' := if isDst then src e else dst e
                let g' : Fin (2 ^ μ_out) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                Option.elim
                  (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                    (αPerm α (shiftLo e)).1 rc)
                  none fun jp => some (v', g', colSlot jp.1 jp.2)
            let ttHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c,
                Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc s_c) ▸ rIdx.2)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) 0 fun p =>
                let e := p.1; let isDst := p.2
                if bitParity ϱ (φ &&& (shiftLo e).1) = true then 0
                else
                  let v' := if isDst then src e else dst e
                  let g' : Fin (2 ^ μ_out) :=
                    ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                  Option.elim
                    (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                      (αPerm α (shiftLo e)).1 rc)
                    0 fun jp =>
                      let sl' := colSlot jp.1 jp.2
                      if v' = v ∧ g' = g ∧ sl' = sl then 0
                      else
                        ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                            isZeroAct v g i = false ∧
                            affineColor ϱ φ b₀ i.1 = true ∧
                            colSlotOf α v g i = sl ∧
                            let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                            colSlotOf α v' g' i' = sl' ∧
                            relCodeOf ϱ s_c (colDepth α v g i) (colDepth α v' g' i')
                              ((αPerm α i').1 >>> (ϱ - colDepth α v' g' i'))
                              (αPerm α (shiftLo e)).1 = rc),
                          (edgeWidthAt e isDst g i / u)
            let greedyAssign (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) :
                Fin A → Option (Fin K_1 × ℕ) :=
              (Fin.foldl A
                (fun (st : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool)
                    (m : Fin A) =>
                  let remCap := st.1
                  let usedH := st.2.1
                  let asgn := st.2.2.1
                  let stopped := st.2.2.2
                  let km := packHalfCount sub v g sl m.1
                  let dm := packDem sub v g sl m.1
                  if stopped || decide (km = 0) then st
                  else
                    Option.elim
                      ((List.finRange K_1).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
                      (remCap, usedH, asgn, true)
                      fun rIdx =>
                        (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
                         fun r' => if r' = rIdx then usedH r' + km else usedH r',
                         fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
                         false))
                (fun rIdx => S_scale * u * ttHalfCount sub v g sl rIdx,
                 fun _ => 0,
                 fun _ => none,
                 false)).2.2.1
            let numPairsCol (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) : ℕ :=
              if isFrozen v then 0
              else ∑ m : Fin A,
                if (greedyAssign sub v g sl m).isSome then packHalfCount sub v g sl m.1 else 0
            let numPairs (sub : SubParam) : ℕ :=
              ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out), ∑ sl : Fin (2 * r), numPairsCol sub v g sl.1
            let ttIntHalf (sub : SubParam) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true ∧ src e = dst e ∧
                  (shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (shiftLo e).1) = false),
                ∑ g : Fin (2 ^ μ_out), ∑ i : Fin r,
                  let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                  if affineColor ϱ φ b₀ i.1 = true ∧
                     colSlotOf α (src e) g i = colSlotOf α (src e) g i' then
                    width e (xOf g i)
                  else 0
            let savedHalf (sub : SubParam) : ℕ :=
              ttIntHalf sub + numPairs sub * u
            let originPos (v' : Fin (3 * r * H)) : Fin H :=
              ⟨v'.1 / (3 * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (3 * r * H)) : Bool := isFrozen (originPos v')
            let frozenPos_out (sub : SubParam) (vx : FrozenOcc) :
                Fin (3 * r * H) × (Fin μ_out → Bool) :=
              let v := vx.1.1
              let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits vx.1.2), bitsToNat_lt _⟩
              let i : Fin r := ⟨bitsToNat (lowBits vx.1.2), bitsToNat_lt _⟩
              let sl := colSlotOf sub.1 v g i
              (⟨v.1 * (3 * r) + min sl (3 * r - 1),
                Nat.lt_of_lt_of_eq
                  (Nat.lt_of_lt_of_le
                    (Nat.lt_of_lt_of_eq
                      (Nat.add_lt_add_left
                        (Nat.lt_of_le_of_lt (Nat.min_le_right sl (3 * r - 1))
                          (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
                        (v.1 * (3 * r)))
                      (Nat.add_one_mul v.1 (3 * r)).symm)
                    (Nat.mul_le_mul_right (3 * r) v.2))
                  (Nat.mul_comm H (3 * r))⟩,
               highBits vx.1.2)
            ∃ (E_out : Fin (r - 1) → ℕ) (D_full_out : ℕ)
              (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * r * H))
              (shift_out : ∀ α, Fin (E_out α) → (Fin μ_out → Bool))
              (width_out : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (E_out sub.1) → (Fin μ_out → Bool) → ℕ)
              (takeCol : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin H → Fin (2 ^ μ_out) → Fin (2 * r) → Fin A → Bool)
              (cellNumIn : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellInList : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIn sub b v' x') → Fin H × (Fin μ → Bool))
              (cellNumAux : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAuxType : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAux sub b v' x') → Fin numGad × Fin 6)
              (cellNumIntBundles : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellIntBundleWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIntBundles sub b v' x') → ℕ)
              (numAtomOuter : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → ℕ)
              (atomWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
              (atomSrc atomDst : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) →
                Fin (3 * r * H) × (Fin μ_out → Bool))
              (atomHostEdge : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → Fin (E_out sub.1))
              (atomEdgeOff : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
              (cellNumAtt : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAtt : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAtt sub b v' x') → Fin 7 → ℕ),
              let cellOfIn (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v : Fin H) (x : Fin μ → Bool) : Fin (3 * r * H) × (Fin μ_out → Bool) :=
                let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits x), bitsToNat_lt _⟩
                let i : Fin r := ⟨bitsToNat (lowBits x), bitsToNat_lt _⟩
                let sl := colSlotOf sub.1 v g i
                let mkPos (v₀ : Fin H) (s₀ : ℕ) : Fin (3 * r * H) :=
                  ⟨v₀.1 * (3 * r) + min s₀ (3 * r - 1),
                    Nat.lt_of_lt_of_eq
                      (Nat.lt_of_lt_of_le
                        (Nat.lt_of_lt_of_eq
                          (Nat.add_lt_add_left
                            (Nat.lt_of_le_of_lt (Nat.min_le_right s₀ (3 * r - 1))
                              (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
                            (v₀.1 * (3 * r)))
                          (Nat.add_one_mul v₀.1 (3 * r)).symm)
                        (Nat.mul_le_mul_right (3 * r) v₀.2))
                      (Nat.mul_comm H (3 * r))⟩
                if isZeroAct v g i then
                  (mkPos v (2 * r + (αPerm sub.1 i).1), highBits x)
                else if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false then
                  let m := packIdx sub v g i
                  if hsm : sl < 2 * r ∧ m < A then
                    Option.elim (greedyAssign sub v g sl ⟨m, hsm.2⟩)
                      (mkPos v sl, highBits x)
                      fun ro =>
                        if takeCol sub b v g ⟨sl, hsm.1⟩ ⟨m, hsm.2⟩ then
                          Option.elim (slotTarget sub.1 v g sl ro.1)
                            (mkPos v sl, highBits x)
                            fun tgt => (mkPos tgt.1 tgt.2.2, natToBits tgt.2.1.1)
                        else (mkPos v sl, highBits x)
                  else (mkPos v sl, highBits x)
                else (mkPos v sl, highBits x)
              let isActEdge_out (α : Fin (r - 1)) (e' : Fin (E_out α)) : Bool :=
                !isFrozen_out (src_out α e') && !isFrozen_out (dst_out α e')
              let outWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => src_out sub.1 e' = v'), width_out sub b e' x'
              let inWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => dst_out sub.1 e' = v'),
                  width_out sub b e' (xorVec x' (shift_out sub.1 e'))
              let X_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out sub.1 e' = true),
                  ∑ x' : Fin μ_out → Bool, width_out sub b e' x'
              let OutPort (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) :=
                (Σ' (e' : Fin (E_out sub.1)) (_ : src_out sub.1 e' = v'),
                  Fin (width_out sub b e' x')) ⊕
                (Σ' (e' : Fin (E_out sub.1)) (_ : dst_out sub.1 e' = v'),
                  Fin (width_out sub b e' (xorVec x' (shift_out sub.1 e'))))
              ∃ (inPortWireOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
                  src e = (cellInList sub b v' x' q).1 →
                  Fin (width e (cellInList sub b v' x' q).2) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (inPortWireIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
                  dst e = (cellInList sub b v' x' q).1 →
                  Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e))) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (auxPortWire : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (a : Fin (cellNumAux sub b v' x')),
                  Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (tetherOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
                  (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
                  OutPort sub b v' x')
                (tetherIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
                  (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
                  OutPort sub b v' x')
                (tetherOutSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                  (vx : FrozenOcc) → (e : Fin E) → src e = vx.1.1 → Fin (E_out sub.1) × ℕ)
                (tetherInSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                  (vx : FrozenOcc) → (e : Fin E) → dst e = vx.1.1 → Fin (E_out sub.1) × ℕ),
                Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) ∧
                (∀ α,
                  (∀ e', ¬(isFrozen_out (src_out α e') = true ∧ isFrozen_out (dst_out α e') = true)) ∧
                  (∀ v', isFrozen_out v' = false →
                    (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ src_out α e' = v')).card +
                    (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ dst_out α e' = v')).card ≤ c_deg) ∧
                  (∀ v',
                    (Finset.univ.filter (fun e' => src_out α e' = v')).card +
                    (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
                  (∀ e', graphDistLe 3 (originPos (src_out α e')) (originPos (dst_out α e')))) ∧
                (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)),
                  (∀ e' x', isActEdge_out sub.1 e' = true → z ∣ width_out sub b e' x') ∧
                  ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                    ∀ e' x', width_out sub b e' x' = 0 ∨ z ≤ width_out sub b e' x') ∧
                  (∀ a : Fin (numAtomOuter sub b),
                    0 < atomWidth sub b a ∧
                    atomSrc sub b a ≠ atomDst sub b a ∧
                    (atomSrc sub b a).1 = src_out sub.1 (atomHostEdge sub b a) ∧
                    (atomDst sub b a).1 = dst_out sub.1 (atomHostEdge sub b a) ∧
                    (atomDst sub b a).2 =
                      xorVec (atomSrc sub b a).2 (shift_out sub.1 (atomHostEdge sub b a)) ∧
                    atomEdgeOff sub b a + atomWidth sub b a ≤
                      width_out sub b (atomHostEdge sub b a) (atomSrc sub b a).2) ∧
                  (∀ (e' : Fin (E_out sub.1)) (x' : Fin μ_out → Bool),
                    width_out sub b e' x' =
                      ∑ a ∈ Finset.univ.filter (fun a : Fin (numAtomOuter sub b) =>
                          atomHostEdge sub b a = e' ∧ (atomSrc sub b a).2 = x'),
                        atomWidth sub b a) ∧
                  (∀ a : Fin (numAtomOuter sub b),
                    (Finset.univ.filter fun c : Σ (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                        Fin (cellNumAtt sub b v' x') =>
                      cellAtt sub b c.1 c.2.1 c.2.2 5 = 1 ∧
                      cellAtt sub b c.1 c.2.1 c.2.2 6 = a.1).card ≤ 2) ∧
                  (∀ vx : FrozenOcc,
                    originPos (frozenPos_out sub vx).1 = vx.1.1 ∧
                    (frozenPos_out sub vx).2 = highBits vx.1.2) ∧
                  (∀ v' x', isFrozen_out v' = true →
                    let grp := Finset.univ.filter (fun vx : FrozenOcc =>
                      frozenPos_out sub vx = (v', x'))
                    (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ A * S_scale * B ∧
                    outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤
                      ∑ vx ∈ grp,
                        ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                          width e vx.1.2) +
                        (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                          width e (xorVec vx.1.2 (shift e))))) ∧
                  (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
                     (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
                    let sl := tetherOutSlice sub b vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherOut sub b v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
                     (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
                    let sl := tetherInSlice sub b vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherIn sub b v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ v₀ x₀, isFrozen v₀ = false →
                    isFrozen_out (cellOfIn sub b v₀ x₀).1 = false ∧
                    ∃! q : Fin (cellNumIn sub b (cellOfIn sub b v₀ x₀).1
                        (cellOfIn sub b v₀ x₀).2),
                      cellInList sub b (cellOfIn sub b v₀ x₀).1
                        (cellOfIn sub b v₀ x₀).2 q = (v₀, x₀)) ∧
                  (∀ v' x', isFrozen_out v' = false →
                    outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤ c_B_sub * B ∧
                    (∑ q : Fin (cellNumIn sub b v' x'),
                      loadNat (cellInList sub b v' x' q).1 (cellInList sub b v' x' q).2) ≤
                      2 * A * S_scale * B ∧
                    (∑ a : Fin (cellNumAux sub b v' x'),
                      siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) ≤
                      c_B_sub * B ∧
                    (∑ ib : Fin (cellNumIntBundles sub b v' x'),
                      cellIntBundleWidth sub b v' x' ib) ≤ c_B_sub * B ∧
                    cellNumAux sub b v' x' ≤ c_B_sub * (B / u) ∧
                    cellNumIntBundles sub b v' x' ≤ c_B_sub * (B / u) ∧
                    ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                      cellNumIn sub b v' x' ≤ c_B_sub * (B / u) ∧
                      cellNumAtt sub b v' x' ≤ c_B_sub * (B / u)) ∧
                    (∀ q : Fin (cellNumIn sub b v' x'),
                      let vx := cellInList sub b v' x' q
                      isFrozen vx.1 = false ∧
                      cellOfIn sub b vx.1 vx.2 = (v', x') ∧
                      graphDistLe 1 (originPos v') vx.1) ∧
                    (∀ ib : Fin (cellNumIntBundles sub b v' x'),
                      (Finset.univ.filter fun j : Fin (cellNumAtt sub b v' x') =>
                        cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = ib.1).card ≤ 2) ∧
                    (∀ j : Fin (cellNumAtt sub b v' x'),
                      cellAtt sub b v' x' j 0 ≤ 1 ∧
                      (cellAtt sub b v' x' j 0 = 0 →
                        cellAtt sub b v' x' j 1 < cellNumIn sub b v' x' ∧
                        cellAtt sub b v' x' j 2 < E ∧ cellAtt sub b v' x' j 3 ≤ 1) ∧
                      (cellAtt sub b v' x' j 0 = 1 →
                        cellAtt sub b v' x' j 1 < cellNumAux sub b v' x') ∧
                      cellAtt sub b v' x' j 4 ≤ 5 * B ∧
                      cellAtt sub b v' x' j 5 ≤ 1 ∧
                      (cellAtt sub b v' x' j 5 = 0 →
                        cellAtt sub b v' x' j 6 < cellNumIntBundles sub b v' x') ∧
                      (cellAtt sub b v' x' j 5 = 1 →
                        cellAtt sub b v' x' j 6 < numAtomOuter sub b)) ∧
                    (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
                       (he : src e = (cellInList sub b v' x' q).1)
                       (bit : Fin (width e (cellInList sub b v' x' q).2)),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
                        cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 0 ∧
                        cellAtt sub b v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut sub b v' x' q e he bit)
                          (fun p =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
                    (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
                       (he : dst e = (cellInList sub b v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e)))),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
                        cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 1 ∧
                        cellAtt sub b v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn sub b v' x' q e he bit)
                          (fun p =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
                    (∀ (a : Fin (cellNumAux sub b v' x'))
                       (p : Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2)),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 1 ∧ cellAtt sub b v' x' j 1 = a.1 ∧
                        cellAtt sub b v' x' j 4 ≤ p.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire sub b v' x' a p)
                          (fun q =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = q.1.1 ∧
                            p.1 = cellAtt sub b v' x' j 4 + q.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              p.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)))) ∧
                  (∑ v' ∈ Finset.univ.filter (fun v' => isFrozen_out v' = false),
                    ∑ x' : Fin μ_out → Bool,
                      ∑ a : Fin (cellNumAux sub b v' x'),
                        siteArity z (cellAuxType sub b v' x' a).1
                          (cellAuxType sub b v' x' a).2) ≤ 6 * X) ∧
                (∀ (K : Type) [Field K] (ι : k →+* K)
                  (extDeg : Fin H → (Fin μ → Bool) → ℕ)
                  (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
                  (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                    (Fin (extDeg v x) → Bool) →
                    ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                    ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
                  (sub : SubParam) (ext : ∀ v x, Fin (extDeg v x) → Bool),
                  (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                    ∏ v : Fin H, ∏ x : Fin μ → Bool,
                      table v x (ext v x)
                        (fun e _ bit => assign e x bit)
                        (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
                  ∑ b : Fin (numGad ^ numPairs sub),
                    ∑ assign' : (e' : Fin (E_out sub.1)) → (x' : Fin μ_out → Bool) →
                        Fin (width_out sub b e' x') → Bool,
                      ∏ v' : Fin (3 * r * H), ∏ x' : Fin μ_out → Bool,
                        if isFrozen_out v' then
                          ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                              frozenPos_out sub vx = (v', x'))).attach,
                            table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (tetherOut sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                  (fun p => assign' p.1 x' p.2.2)
                                  (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (tetherIn sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                  (fun p => assign' p.1 x' p.2.2)
                                  (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
                        else
                          ∑ intA : (ib : Fin (cellNumIntBundles sub b v' x')) →
                              Fin (cellIntBundleWidth sub b v' x' ib) → Bool,
                            (∏ q : Fin (cellNumIn sub b v' x'),
                              let vx := cellInList sub b v' x' q
                              table vx.1 vx.2 (fun _ => false)
                                (fun e he bit =>
                                  Sum.casesOn (motive := fun _ => Bool) (inPortWireOut sub b v' x' q e he bit)
                                    (fun p => intA p.1 p.2)
                                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                      (fun p => assign' p.1 x' p.2.2)
                                      (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))
                                (fun e he bit =>
                                  Sum.casesOn (motive := fun _ => Bool) (inPortWireIn sub b v' x' q e he bit)
                                    (fun p => intA p.1 p.2)
                                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                      (fun p => assign' p.1 x' p.2.2)
                                      (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))) *
                            (∏ a : Fin (cellNumAux sub b v' x'),
                              ι (gadTab z (Nat.div_pos (Nat.le_of_dvd hu_pos hb_dvd) (Nat.mul_pos (Nat.zero_lt_succ 1) hb_gad))
                                (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2 fun p =>
                                Sum.casesOn (motive := fun _ => Bool) (auxPortWire sub b v' x' a p)
                                  (fun q => intA q.1 q.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun q => assign' q.1 x' q.2.2)
                                    (fun q => assign' q.1 (xorVec x' (shift_out sub.1 q.1)) q.2.2))))) ∧
                (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), (X_out sub b : ℝ) ≤ (X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ)) ∧
                ((∑ sub : SubParam, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
                  (Fintype.card SubParam : ℝ) ≤
                  ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) := by
  intro xorVec natToBits E_perm siteArity b_star ρ_sub edgeStep K_rc colSlot depthOfSlot
    prefixOfSlot applyRelCode relCodeOf bitParity affineColor
    Δ hΔ s_c K_1 A c_sub c_B_sub c_deg c_nabla_sub
    H E μ ϱ D_full B u S_scale σ
    hϱ hϱμ hΔD hu_pos huB hb_dvd hS hr_ge hσ
    isFrozen src dst shift width loadNat actInc tethInc
    r μ_out z isActEdge isTether highBits lowBits joinVec xOf shiftHi shiftLo
    outWidth inWidth X T Z_q E_extra graphDistLe
    hnoFF hactInc_iff hactInc_inj htethInc_iff htethInc_inj hact_dvd hload_le hload_ge
    αPerm colDepth hα_lin hcolLoad hcolStep hcolCount
    SubParam FrozenOcc isZeroAct colSlotOf thinPref packIdx packDem edgeWidthAt actWidthAt
    packHalfCount slotTarget ttHalfCount greedyAssign numPairsCol numPairs ttIntHalf savedHalf
    originPos isFrozen_out frozenPos_out
  have hprep := SimpleOmega94.halving_subround_prep lam hlam_pos hlam_lt Δ hΔ
    H E μ ϱ D_full B u S_scale b_gad σ
    hϱ hϱμ hΔD hu_pos huB hb_gad hb_dvd hS hr_ge hσ
    isFrozen src dst shift width loadNat actInc tethInc
    hnoFF hactInc_iff hactInc_inj htethInc_iff htethInc_inj hact_dvd hload_le hload_ge
    αPerm colDepth hα_lin hcolLoad hcolStep hcolCount
  rcases hprep with ⟨E_out, D_full_out, src_out, dst_out, shift_out,
    hlog_D, hhost_all, hpack_lt, hgreedy_inv, hexp⟩
  have hbridged := HalvingSubround.bridge_greedy (A := A) (K_1 := K_1)
    packDem packHalfCount ttIntHalf ttHalfCount greedyAssign
    hgreedy_inv hexp
    (by funext sub v g sl rIdx; rfl)
    (by
      funext sub v g sl
      refine congrArg (fun (x : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool) => x.2.2.1)
        (HalvingSubround.fin_foldl_congr rfl ?_)
      exact congrArg (fun f => (f, fun _ => 0, fun _ => none, false))
        (funext fun rIdx => congrArg (S_scale * u * ·) rfl))
  have hz_pos : 1 ≤ z := Nat.div_pos (Nat.le_of_dvd hu_pos hb_dvd) (Nat.mul_pos (Nat.zero_lt_succ 1) hb_gad)
  exact HalvingSubround.solution_body k b_gad numGad lam bundles
    hb_gad hlam_pos hlam_lt hnumGad hbundles_sum
    Δ hΔ K_1 A c_B_sub c_deg c_nabla_sub Nat.one_le_two_pow
    rfl rfl rfl rfl siteArity rfl
    H E μ ϱ D_full B u S_scale σ
    hϱ hϱμ hΔD hu_pos huB hb_dvd hS
    (gadTab z hz_pos)
    (fun K _ ι xA xB xC xD => hgad_id K ι z hz_pos xA xB xC xD)
    isFrozen src dst shift width loadNat actInc tethInc
    αPerm colDepth E_out D_full_out src_out dst_out shift_out
    X T Z_q E_extra isActEdge isTether highBits lowBits isZeroAct colSlotOf
    packIdx packDem packHalfCount slotTarget ttHalfCount greedyAssign numPairs ttIntHalf savedHalf
    hnoFF hactInc_iff hactInc_inj htethInc_iff htethInc_inj hact_dvd hload_le hload_ge
    hα_lin hcolLoad hcolStep
    hlog_D (fun α => ⟨(hhost_all α).1, (hhost_all α).2.1, (hhost_all α).2.2.1, (hhost_all α).2.2.2.1⟩)
    (fun α => (hhost_all α).2.2.2.2.1) (fun α => (hhost_all α).2.2.2.2.2)
    hpack_lt hbridged.1 hbridged.2
    rfl rfl rfl rfl rfl
    (by rintro D rfl rfl rfl rfl rfl; rfl)
    (by rintro D rfl rfl; rfl)
    (by rintro D rfl rfl rfl rfl rfl rfl rfl rfl; rfl)
    (by rintro D rfl rfl rfl rfl rfl rfl rfl rfl; rfl)
    (by rintro D rfl rfl rfl rfl rfl rfl rfl rfl rfl; rfl)
    (by rintro D rfl rfl rfl rfl rfl α v g sl rIdx; rfl)
    (by rintro D rfl rfl rfl rfl rfl rfl rfl rfl sub v g sl rIdx; rfl)
    (by rintro D rfl rfl rfl rfl rfl rfl rfl; rfl)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

end
