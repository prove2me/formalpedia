-- Prove2me | solution 1 for SimpleOmega94.compression_batched_verify
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:33:47.06957+00:00
-- url     : https://prove2.me/submissions/10d5d5d6-dbac-45bf-b37a-8825f1a3b64a

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_ba.hex_26.Thm_SimpleOmega94_sorting_and_batched_lookup
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.BatchedVerify

/-! ## Section 1: Core Modular Compilation & Bit Utilities -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin d =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hv ⊢
      exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq hv)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ => f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet; simp

private lemma singleVertNet_triv {K : Type} [Field K] (d : ℕ) (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma singleVertNet_size {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    (singleVertNet d f).size = 1 + d := by
  unfold TensorNet.size singleVertNet; simp

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [DecidableEq IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x = ∑ assign : IntVar → Bool,
          ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  obtain ⟨N, hDeg, hEval, hSize⟩ := SimpleOmega94.compression_prep.2.2.1 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  refine ⟨N, fun v => (hDeg v).resolve_right (fun ⟨r, _⟩ => r.elim0), ?_, ?_⟩
  · intro x; rw [hEval x]
    exact congrArg₂ (@Finset.sum (IntVar → Bool) K _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) rfl
  · refine le_trans hSize ?_
    dsimp only
    have hsum : (∑ m : Mod, ((net m).numVerts + (net m).numIntEdges + 3 * arity m)) ≤
        ∑ m : Mod, 3 * (net m).size :=
      Finset.sum_le_sum fun m _ => by dsimp only [TensorNet.size]; omega
    omega

private lemma sum_ite_eq_val {α K : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid K]
    (a₀ : α) (v : K) : (∑ a : α, if a = a₀ then v else 0) = v := by
  simp

private lemma exists_trivalent_ctrl {K : Type} [Field K] :
    ∀ (n : ℕ) (f : (Fin n → Bool) → K),
      ∃ N : TensorNet K (n + 1), N.isTrivalent ∧
        ∀ x : Fin (n + 1) → Bool,
          N.eval x = if x 0 = true then f (fun i => x i.succ) else 1 := by
  intro n
  induction n with
  | zero =>
    intro f
    refine ⟨singleVertNet 1 (fun x => if x 0 = true then f Fin.elim0 else 1),
      singleVertNet_triv 1 (by omega) _, fun x => ?_⟩
    rw [singleVertNet_eval]
    split_ifs with h
    · congr 1; funext i; exact i.elim0
    · rfl
  | succ m ih =>
    intro g
    obtain ⟨N0, hT0, hE0⟩ := ih (fun y => g (Fin.cons false y))
    obtain ⟨N1, hT1, hE1⟩ := ih (fun y => g (Fin.cons true y))
    let gate0 : TensorNet K 3 := singleVertNet 3 (fun z => if z 2 = (z 0 && !z 1) then 1 else 0)
    let gate1 : TensorNet K 3 := singleVertNet 3 (fun z => if z 2 = (z 0 && z 1) then 1 else 0)
    let arity : Fin 4 → ℕ
      | ⟨0, _⟩ => m + 1
      | ⟨1, _⟩ => m + 1
      | ⟨2, _⟩ => 3
      | ⟨3, _⟩ => 3
    let nets : ∀ i : Fin 4, TensorNet K (arity i) := fun i =>
      match i with
      | ⟨0, _⟩ => N0
      | ⟨1, _⟩ => N1
      | ⟨2, _⟩ => gate0
      | ⟨3, _⟩ => gate1
    have hTrivs : ∀ i : Fin 4, (nets i).isTrivalent := fun i =>
      match i with
      | ⟨0, _⟩ => hT0
      | ⟨1, _⟩ => hT1
      | ⟨2, _⟩ => singleVertNet_triv 3 (by omega) _
      | ⟨3, _⟩ => singleVertNet_triv 3 (by omega) _
    let wire : ∀ i : Fin 4, Fin (arity i) → Bool ⊕ Fin (m + 2) := fun i =>
      match i with
      | ⟨0, _⟩ => fun p => if hp : p.1 = 0 then Sum.inl false else Sum.inr ⟨p.1 + 1, by have := p.2; dsimp only [arity] at this; omega⟩
      | ⟨1, _⟩ => fun p => if hp : p.1 = 0 then Sum.inl true else Sum.inr ⟨p.1 + 1, by have := p.2; dsimp only [arity] at this; omega⟩
      | ⟨2, _⟩ => fun p => match p with | ⟨0, _⟩ => Sum.inr 0 | ⟨1, _⟩ => Sum.inr 1 | ⟨2, _⟩ => Sum.inl false
      | ⟨3, _⟩ => fun p => match p with | ⟨0, _⟩ => Sum.inr 0 | ⟨1, _⟩ => Sum.inr 1 | ⟨2, _⟩ => Sum.inl true
    obtain ⟨N, hTrivN, hEval, _⟩ := compileTrivModNet Bool (Fin 4) arity nets hTrivs wire
    refine ⟨N, hTrivN, fun x => ?_⟩
    rw [hEval x]
    let good : Bool → Bool := fun b => if b then (x 0 && x 1) else (x 0 && !x 1)
    have hterm : ∀ assign : Bool → Bool,
        (∏ i : Fin 4, (nets i).eval (fun p => Sum.elim assign x (wire i p))) =
        if assign = good then (if x 0 = true then g (fun i => x i.succ) else 1) else 0 := by
      intro assign
      rw [Fin.prod_univ_four]
      dsimp only [nets, gate0, gate1]
      rw [singleVertNet_eval, singleVertNet_eval]
      have hgate0 : (fun p : Fin 3 => Sum.elim assign x (wire 2 p)) 2 = assign false ∧
          (fun p : Fin 3 => Sum.elim assign x (wire 2 p)) 0 = x 0 ∧
          (fun p : Fin 3 => Sum.elim assign x (wire 2 p)) 1 = x 1 := ⟨rfl, rfl, rfl⟩
      have hgate1 : (fun p : Fin 3 => Sum.elim assign x (wire 3 p)) 2 = assign true ∧
          (fun p : Fin 3 => Sum.elim assign x (wire 3 p)) 0 = x 0 ∧
          (fun p : Fin 3 => Sum.elim assign x (wire 3 p)) 1 = x 1 := ⟨rfl, rfl, rfl⟩
      rw [hgate0.1, hgate0.2.1, hgate0.2.2, hgate1.1]
      by_cases ha : assign = good
      · subst ha
        simp only [good, Bool.false_eq_true, ↓reduceIte, mul_one, hE0, hE1]
        have hx0 : (fun i : Fin m => Sum.elim good x (wire 0 i.succ)) = (fun i => x i.succ.succ) := by
          funext i; dsimp only [wire]; rw [dif_neg (by simp)]; rfl
        have hx1 : (fun i : Fin m => Sum.elim good x (wire 1 i.succ)) = (fun i => x i.succ.succ) := by
          funext i; dsimp only [wire]; rw [dif_neg (by simp)]; rfl
        have h00 : Sum.elim good x (wire 0 0) = (x 0 && !x 1) := rfl
        have h10 : Sum.elim good x (wire 1 0) = (x 0 && x 1) := rfl
        rw [hx0, hx1, h00, h10]
        cases hx0b : x 0 <;> cases hx1b : x 1 <;> simp
        · congr 1; funext j; refine Fin.cases ?_ ?_ j
          · simp [hx1b]
          · intro k; simp
        · congr 1; funext j; refine Fin.cases ?_ ?_ j
          · simp [hx1b]
          · intro k; simp
      · rw [if_neg ha]
        have hne : ¬ (assign false = (x 0 && !x 1) ∧ assign true = (x 0 && x 1)) := by
          intro ⟨h0, h1⟩; apply ha; funext b; cases b <;> assumption
        by_cases h0 : assign false = (x 0 && !x 1)
        · have h1 : assign true ≠ (x 0 && x 1) := fun h1 => hne ⟨h0, h1⟩
          rw [if_neg h1, mul_zero]
        · rw [if_neg h0, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    exact sum_ite_eq_val good _

private lemma exists_trivalent_of_netVol {K : Type} [Field K] {n : ℕ} {f : (Fin n → Bool) → K}
    {B : ℕ} (h : netVol K f ≤ B) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ (∀ x, N.eval x = f x) ∧ N.size ≤ B := by
  have hne : (∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = f) := by
    obtain ⟨N0, hT0, hE0⟩ := exists_trivalent_ctrl n f
    let pin : TensorNet K 1 := singleVertNet 1 (fun z => if z 0 = true then 1 else 0)
    let arity : Fin 2 → ℕ
      | ⟨0, _⟩ => n + 1
      | ⟨1, _⟩ => 1
    let nets : ∀ i : Fin 2, TensorNet K (arity i) := fun i =>
      match i with | ⟨0, _⟩ => N0 | ⟨1, _⟩ => pin
    let wire : ∀ i : Fin 2, Fin (arity i) → Unit ⊕ Fin n := fun i =>
      match i with
      | ⟨0, _⟩ => fun p => if hp : p.1 = 0 then Sum.inl () else Sum.inr ⟨p.1 - 1, by have hp2 := p.2; dsimp only [arity] at hp2; omega⟩
      | ⟨1, _⟩ => fun _ => Sum.inl ()
    obtain ⟨N, hTrivN, hEval, _⟩ := compileTrivModNet Unit (Fin 2) arity nets
      (fun i => match i with | ⟨0, _⟩ => hT0 | ⟨1, _⟩ => singleVertNet_triv 1 (by omega) _) wire
    refine ⟨N, hTrivN, funext fun x => ?_⟩
    rw [hEval x]
    let good : Unit → Bool := fun _ => true
    have hterm : ∀ assign : Unit → Bool,
        (∏ i : Fin 2, (nets i).eval (fun p => Sum.elim assign x (wire i p))) =
        if assign = good then f x else 0 := by
      intro assign
      rw [Fin.prod_univ_two]; dsimp only [nets, pin]; rw [singleVertNet_eval]
      have hpin0 : (fun p : Fin 1 => Sum.elim assign x (wire 1 p)) 0 = assign () := rfl
      rw [hpin0]
      by_cases ha : assign = good
      · subst ha; dsimp only [good]; rw [if_pos rfl, if_pos rfl, mul_one, hE0]
        have h0 : Sum.elim good x (wire 0 0) = true := rfl
        rw [if_pos h0]; congr 1
      · rw [if_neg ha]
        have hf : assign () ≠ true := fun ht => ha (funext fun () => ht)
        rw [if_neg hf, mul_zero]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    exact sum_ite_eq_val good (f x)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (show { k : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧
      N.eval = f ∧ N.size = k }.Nonempty from by
    obtain ⟨N, hT, hE⟩ := hne; exact ⟨N.size, N, hT, hE, rfl⟩)
  exact ⟨N, hN.1, fun x => congrFun hN.2.1 x, by rw [hN.2.2]; exact h⟩

private lemma bitsToNat_testBit {m : ℕ} (b : Fin m → Bool) (k : ℕ) :
    Nat.testBit (bitsToNat b) k = if hk : k < m then b ⟨k, hk⟩ else false := by
  induction m generalizing k with
  | zero =>
    have h0 : bitsToNat b = 0 := by unfold bitsToNat; simp
    rw [h0, Nat.zero_testBit]; simp
  | succ m ih =>
    have hsplit : bitsToNat b =
        bitsToNat (fun i : Fin m => b i.castSucc) + (if b (Fin.last m) then 2 ^ m else 0) := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun i : Fin m => b i.castSucc) < 2 ^ m := bitsToNat_lt _
    rw [hsplit]
    by_cases hkm : k < m
    · rw [dif_pos (Nat.lt_succ_of_lt hkm)]
      cases hb : b (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ih, dif_pos hkm]; rfl
      · simp only [↓reduceIte]
        have h2m : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkm)]
        have hdiv : (bitsToNat (fun i : Fin m => b i.castSucc) + 2 ^ m) / 2 ^ k =
            bitsToNat (fun i : Fin m => b i.castSucc) / 2 ^ k + 2 ^ (m - k) := by
          rw [h2m, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        have heven : 2 ^ (m - k) % 2 = 0 := by
          have hm1 : m - k = (m - k - 1) + 1 := by omega
          rw [hm1, pow_succ]; omega
        have htb : Nat.testBit (bitsToNat (fun i : Fin m => b i.castSucc) + 2 ^ m) k =
            Nat.testBit (bitsToNat (fun i : Fin m => b i.castSucc)) k := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1 _, Nat.and_one_is_mod]
          have : (bitsToNat (fun i : Fin m => b i.castSucc) / 2 ^ k + 2 ^ (m - k)) % 2 =
              bitsToNat (fun i : Fin m => b i.castSucc) / 2 ^ k % 2 := by omega
          rw [this]
        rw [htb, ih, dif_pos hkm]; rfl
    · by_cases hkeq : k = m
      · subst k
        rw [dif_pos (Nat.lt_succ_self m)]
        cases hb : b (Fin.last m)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [Nat.testBit_lt_two_pow hlt]; exact hb.symm
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlt]
          simp; exact hb
      · have hgt : m < k := by omega
        rw [dif_neg (by omega)]
        have hlt2 : bitsToNat (fun i : Fin m => b i.castSucc) + (if b (Fin.last m) then 2 ^ m else 0) < 2 ^ k := by
          have h1 : bitsToNat (fun i : Fin m => b i.castSucc) + (if b (Fin.last m) then 2 ^ m else 0) < 2 ^ (m + 1) := by
            rw [pow_succ]; split_ifs <;> omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.testBit_lt_two_pow hlt2

private lemma bitsToNat_eq_iff {m : ℕ} (a b : Fin m → Bool) :
    bitsToNat a = bitsToNat b ↔ a = b := by
  constructor
  · intro h; funext i
    have ht := congrArg (fun n => Nat.testBit n i.1) h
    simp only [bitsToNat_testBit, dif_pos i.2] at ht
    exact ht
  · intro h; rw [h]

private lemma testBit_mod_succ_xor {μ : ℕ} (τ : Fin μ → Bool) (s : Fin μ) :
    bitsToNat τ % 2 ^ (s.1 + 1) = (bitsToNat τ % 2 ^ s.1) ^^^ (if τ s then 2 ^ s.1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases h1 : k < s.1
  · have h2 : k < s.1 + 1 := by omega
    simp only [decide_eq_true h1, decide_eq_true h2, Bool.true_and]
    cases τ s
    · simp
    · simp [show s.1 ≠ k by omega]
  · by_cases h2 : k = s.1
    · subst h2
      simp only [decide_eq_true (Nat.lt_succ_self s.1), decide_eq_false (Nat.lt_irrefl s.1),
        Bool.true_and, Bool.false_and, Bool.false_xor, bitsToNat_testBit, dif_pos s.2]
      cases τ s <;> simp
    · have h3 : ¬ (k < s.1 + 1) := by omega
      simp only [decide_eq_false h1, decide_eq_false h3, Bool.false_and, Bool.false_xor]
      cases τ s
      · simp
      · simp [show s.1 ≠ k by omega]

/-! ## Section 2: Part 1 — Universal Batched Table Compiler (`batchTableNet`) -/

private lemma batchTable_exists
    (k : Type) [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
      ∀ (K : Type) [Field K], (k →+* K) →
        ∀ (M u : ℕ) (f : (Fin u → Bool) → K),
          (∃ z₀ : Fin u → Bool, f z₀ = 1) →
          ∃ N : TensorNet K (M * u),
            N.isTrivalent ∧
            (∀ x : Fin (M * u) → Bool,
              N.eval x =
                ∏ i : Fin M,
                  f fun b : Fin u =>
                    x ⟨i.1 * u + b.1, by
                      have h1 : (i.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt i.2)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩) ∧
            (N.size : ℝ) ≤
              (60 : ℝ) * C_lk * ((M + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) +
              (60 : ℝ) * ((M * u + 2 ^ u * u + 1 : ℕ) : ℝ) := by
  obtain ⟨κ, hκ0, hκ1, _, C_lk, hClk, hBat⟩ := SimpleOmega94.sorting_and_batched_lookup k hWide
  refine ⟨κ, C_lk, hκ0, hκ1, hClk, ?_⟩
  intro K _ ι M u f ⟨z₀, hz₀⟩
  by_cases hM : M = 0
  · subst hM
    refine ⟨singleVertNet (0 * u) (fun _ => 1), singleVertNet_triv (0 * u) (by omega) _, fun x => ?_, ?_⟩
    · rw [singleVertNet_eval]; simp
    · rw [singleVertNet_size]
      have h1 : (0 : ℝ) ≤ (60 : ℝ) * C_lk * ((0 + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hClk)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (by positivity) _)
      have h2 : ((1 + 0 * u : ℕ) : ℝ) ≤ (60 : ℝ) * ((0 * u + 2 ^ u * u + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 + 0 * u ≤ 60 * (0 * u + 2 ^ u * u + 1) by omega)
      linarith
  · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM
    have h2u_pos : 0 < 2 ^ u := Nat.two_pow_pos u
    let q : ℕ := (M + 2 ^ u - 1) / 2 ^ u
    have hq_ge : M ≤ q * 2 ^ u := by
      dsimp only [q]
      have hdm := Nat.div_add_mod (M + 2 ^ u - 1) (2 ^ u)
      have hmod := Nat.mod_lt (M + 2 ^ u - 1) h2u_pos
      rw [mul_comm] at hdm; omega
    have hq_le : q * 2 ^ u ≤ M + 2 ^ u := by
      dsimp only [q]
      have hle := Nat.div_mul_le_self (M + 2 ^ u - 1) (2 ^ u)
      omega
    let T : TensorNet K u := singleVertNet u f
    have hT_deg : ∀ v : Fin T.numVerts, T.deg v ≤ u := fun _ => le_refl u
    have hT_eval : T.eval = f := funext (singleVertNet_eval u f)
    have hVol := hBat K ι u u T hT_deg
    rw [hT_eval, singleVertNet_size] at hVol
    obtain ⟨N_blk, hBlkT, hBlkE, hBlkS_nat⟩ :=
      exists_trivalent_of_netVol (K := K) (f := tensorPowFun (2 ^ u) f) (le_refl _)
    have hBlkS : (N_blk.size : ℝ) ≤ C_lk * (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) := by
      have hcast : (N_blk.size : ℝ) ≤ (netVol K (tensorPowFun (2 ^ u) f) : ℝ) := by exact_mod_cast hBlkS_nat
      refine le_trans hcast (le_trans hVol ?_)
      have hpos : (0 : ℝ) < 1 + (u : ℝ) := by positivity
      have hrp : (1 + (u : ℝ)) ^ (1 + κ) = (1 + (u : ℝ)) * (1 + (u : ℝ)) ^ κ := by
        rw [Real.rpow_add hpos, Real.rpow_one]
      rw [hrp]; push_cast; ring_nf; exact le_refl _
    let arity : Fin q ⊕ Fin u → ℕ
      | Sum.inl _ => 2 ^ u * u
      | Sum.inr _ => 1
    let net : ∀ m : Fin q ⊕ Fin u, TensorNet K (arity m)
      | Sum.inl _ => N_blk
      | Sum.inr b => singleVertNet 1 (fun z => if z 0 = z₀ b then 1 else 0)
    have hTriv : ∀ m : Fin q ⊕ Fin u, (net m).isTrivalent := fun m => by
      cases m with
      | inl _ => exact hBlkT
      | inr _ => exact singleVertNet_triv 1 (by omega) _
    let wire : ∀ m : Fin q ⊕ Fin u, Fin (arity m) → Fin u ⊕ Fin (M * u)
      | Sum.inl c => fun p =>
          let rb := finProdFinEquiv.symm p
          let idx := c.1 * 2 ^ u + rb.1.1
          if hlt : idx < M then
            Sum.inr ⟨idx * u + rb.2.1, by
              have h1 : (idx + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
              rw [Nat.add_mul, one_mul] at h1; omega⟩
          else Sum.inl rb.2
      | Sum.inr b => fun _ => Sum.inl b
    obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet (Fin u) (Fin q ⊕ Fin u) arity net hTriv wire
    refine ⟨N, hNT, fun x => ?_, ?_⟩
    · rw [hNE x]
      have hterm : ∀ assign : Fin u → Bool,
          (∏ m : Fin q ⊕ Fin u, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
          if assign = z₀ then
            ∏ i : Fin M,
              f fun b : Fin u =>
                x ⟨i.1 * u + b.1, by
                  have h1 : (i.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt i.2)
                  rw [Nat.add_mul, one_mul] at h1; omega⟩
          else 0 := by
        intro assign
        rw [Fintype.prod_sum_type]
        have hPin : (∏ b : Fin u, (net (Sum.inr b)).eval (fun p => Sum.elim assign x (wire (Sum.inr b) p))) =
            if assign = z₀ then 1 else 0 := by
          have h1 : ∀ b : Fin u,
              (net (Sum.inr b)).eval (fun p => Sum.elim assign x (wire (Sum.inr b) p)) =
              if assign b = z₀ b then 1 else 0 := fun b => by
            dsimp only [net, wire]; rw [singleVertNet_eval]; rfl
          rw [Finset.prod_congr rfl fun b _ => h1 b]
          by_cases ha : assign = z₀
          · rw [if_pos ha]; subst ha; simp
          · rw [if_neg ha]
            have hex : ∃ b : Fin u, assign b ≠ z₀ b := by
              by_contra hall; push Not at hall; exact ha (funext hall)
            obtain ⟨b, hb⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
        rw [hPin]
        by_cases ha : assign = z₀
        · rw [if_pos ha, mul_one]; subst assign
          have hBlkEval : ∀ c : Fin q,
              (net (Sum.inl c)).eval (fun p => Sum.elim z₀ x (wire (Sum.inl c) p)) =
              ∏ r : Fin (2 ^ u),
                if hlt : c.1 * 2 ^ u + r.1 < M then
                  f fun b : Fin u =>
                    x ⟨(c.1 * 2 ^ u + r.1) * u + b.1, by
                      have h1 : (c.1 * 2 ^ u + r.1 + 1) * u ≤ M * u :=
                        Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩
                else 1 := fun c => by
            dsimp only [net]; rw [hBlkE]; unfold tensorPowFun
            refine Finset.prod_congr rfl fun r _ => ?_
            by_cases hlt : c.1 * 2 ^ u + r.1 < M
            · rw [dif_pos hlt]; congr 1; funext b
              dsimp only [wire]; simp only [Equiv.symm_apply_apply]
              rw [dif_pos hlt]; rfl
            · rw [dif_neg hlt, ← hz₀]; congr 1; funext b
              dsimp only [wire]; simp only [Equiv.symm_apply_apply]
              rw [dif_neg hlt]; rfl
          rw [Finset.prod_congr rfl fun c _ => hBlkEval c]
          rw [← Fintype.prod_prod_type']
          rw [← Equiv.prod_comp finProdFinEquiv.symm]
          have hStep : ∀ k : Fin (q * 2 ^ u),
              (if hlt : (finProdFinEquiv.symm k).1.1 * 2 ^ u + (finProdFinEquiv.symm k).2.1 < M then
                f fun b : Fin u =>
                  x ⟨((finProdFinEquiv.symm k).1.1 * 2 ^ u + (finProdFinEquiv.symm k).2.1) * u + b.1, by
                    have h1 : ((finProdFinEquiv.symm k).1.1 * 2 ^ u + (finProdFinEquiv.symm k).2.1 + 1) * u ≤ M * u :=
                      Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
                    rw [Nat.add_mul, one_mul] at h1; omega⟩
              else 1) =
              (if hlt : k.1 < M then
                f fun b : Fin u =>
                  x ⟨k.1 * u + b.1, by
                    have h1 : (k.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
                    rw [Nat.add_mul, one_mul] at h1; omega⟩
              else 1) := fun k => by
            have hk : (finProdFinEquiv.symm k).1.1 * 2 ^ u + (finProdFinEquiv.symm k).2.1 = k.1 := by
              have h1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
              change (finProdFinEquiv.symm k).2.1 + 2 ^ u * (finProdFinEquiv.symm k).1.1 = k.1 at h1
              linarith
            by_cases hlt : k.1 < M
            · rw [dif_pos (hk.symm ▸ hlt), dif_pos hlt]; congr 1; funext b
              congr 1; exact Fin.ext (by dsimp only; rw [hk])
            · rw [dif_neg (hk.symm ▸ hlt), dif_neg hlt]
          rw [Finset.prod_congr rfl fun k _ => hStep k]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin (q * 2 ^ u) => k.1 < M)]
          have hOne : (∏ k ∈ Finset.univ.filter (fun k : Fin (q * 2 ^ u) => ¬ k.1 < M),
              if hlt : k.1 < M then
                f fun b : Fin u =>
                  x ⟨k.1 * u + b.1, by
                    have h1 : (k.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
                    rw [Nat.add_mul, one_mul] at h1; omega⟩
              else 1) = 1 :=
            Finset.prod_eq_one fun k hk => dif_neg (Finset.mem_filter.mp hk).2
          rw [hOne, mul_one, if_pos rfl]
          refine Finset.prod_bij (M := K) (fun (k : Fin (q * 2 ^ u)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin M)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val (n := M)) h)
          · intro i _
            exact ⟨⟨i.1, lt_of_lt_of_le i.2 hq_ge⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
          · intro k hk
            have hlt : k.1 < M := (Finset.mem_filter.mp hk).2
            rw [dif_pos hlt]
        · rw [if_neg ha, if_neg ha, mul_zero]
      rw [Finset.sum_congr rfl fun assign _ => hterm assign]
      exact sum_ite_eq_val z₀ _
    · -- Size bound
      have hSum : (∑ m : Fin q ⊕ Fin u, 3 * (net m).size) = 3 * q * N_blk.size + 6 * u := by
        rw [Fintype.sum_sum_type]
        have h1 : (∑ _c : Fin q, 3 * (net (Sum.inl _c)).size) = 3 * q * N_blk.size := by
          dsimp only [net]
          rw [Finset.sum_const (3 * N_blk.size), Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        have h2 : (∑ b : Fin u, 3 * (net (Sum.inr b)).size) = 6 * u := by
          have : ∀ b : Fin u, 3 * (net (Sum.inr b)).size = 6 := fun _ => by
            dsimp only [net, arity]; rw [singleVertNet_size]
          rw [Finset.sum_congr rfl fun b _ => this b]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        rw [h1, h2]
      have hN_nat : N.size ≤ 3 * q * N_blk.size + (7 * u + M * u) := by
        rw [hSum, Fintype.card_fin] at hNS; omega
      have hN_R : (N.size : ℝ) ≤ 3 * (q : ℝ) * (N_blk.size : ℝ) + ((7 * u + M * u : ℕ) : ℝ) := by
        have h1 : (N.size : ℝ) ≤ ((3 * q * N_blk.size + (7 * u + M * u) : ℕ) : ℝ) := by exact_mod_cast hN_nat
        push_cast at h1 ⊢; exact h1
      have hTerm1 : 3 * (q : ℝ) * (N_blk.size : ℝ) ≤
          (60 : ℝ) * C_lk * ((M + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) := by
        have h1 : 3 * (q : ℝ) * (N_blk.size : ℝ) ≤
            3 * (q : ℝ) * (C_lk * (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ))) :=
          mul_le_mul_of_nonneg_left hBlkS (by positivity)
        have h2 : (q : ℝ) * (2 ^ u : ℝ) ≤ ((M + 2 ^ u : ℕ) : ℝ) := by
          exact_mod_cast hq_le
        have h3 : 3 * (q : ℝ) * (C_lk * (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ))) =
            3 * C_lk * ((q : ℝ) * (2 ^ u : ℝ)) * ((1 + (u : ℝ)) ^ (1 + κ)) := by ring
        rw [h3] at h1
        have h4 : 3 * C_lk * ((q : ℝ) * (2 ^ u : ℝ)) * ((1 + (u : ℝ)) ^ (1 + κ)) ≤
            (60 : ℝ) * C_lk * ((M + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          have h5 : 3 * C_lk * ((q : ℝ) * (2 ^ u : ℝ)) ≤ 3 * C_lk * ((M + 2 ^ u : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h6 : (0 : ℝ) ≤ C_lk * ((M + 2 ^ u : ℕ) : ℝ) := mul_nonneg (le_of_lt hClk) (Nat.cast_nonneg _)
          linarith
        exact le_trans h1 h4
      have hTerm2 : ((7 * u + M * u : ℕ) : ℝ) ≤ (60 : ℝ) * ((M * u + 2 ^ u * u + 1 : ℕ) : ℝ) := by
        have hu : u ≤ 2 ^ u * u := Nat.le_mul_of_pos_left u h2u_pos
        exact_mod_cast (show 7 * u + M * u ≤ 60 * (M * u + 2 ^ u * u + 1) by omega)
      linarith

/-! ## Section 3: Part 2 — Dynamic `μ`-Stage XOR-Shift Butterfly (`xorButterflyNet`) -/

private lemma xorButterfly_exists {K : Type} [Field K] (μ W : ℕ) :
    let totIn : ℕ := μ + 2 ^ μ * W + 2 ^ μ * W
    ∃ N : TensorNet K totIn,
      N.isTrivalent ∧
      (∀ x : Fin totIn → Bool,
        let τ : Fin μ → Bool := fun j => x ⟨j.1, by dsimp only [totIn]; omega⟩
        let arrIn (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
          x ⟨μ + i.1 * W + b.1, by
            have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
        let arrOut (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
          x ⟨μ + 2 ^ μ * W + i.1 * W + b.1, by
            have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
        let xorIdx (i : Fin (2 ^ μ)) : Fin (2 ^ μ) :=
          ⟨i.1 ^^^ (bitsToNat τ % 2 ^ μ),
            Nat.xor_lt_two_pow i.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
        N.eval x =
          if ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
          then 1 else 0) ∧
      N.size ≤ 60 * (2 ^ μ * (μ + 1) * W + μ + 1) := by
  intro totIn
  let IntVar := (Fin (μ + 1) × Fin (2 ^ μ) × Fin W) ⊕ (Fin μ × Fin (2 ^ μ) × Fin W × Bool)
  let Mod := (Fin (2 ^ μ) × Fin W) ⊕ (Fin (2 ^ μ) × Fin W) ⊕ (Fin μ × Fin (2 ^ μ) × Fin W × Fin 3)
  let flipIdx (s : Fin μ) (i : Fin (2 ^ μ)) : Fin (2 ^ μ) :=
    ⟨i.1 ^^^ 2 ^ s.1, Nat.xor_lt_two_pow i.2 (Nat.pow_lt_pow_right (by omega) s.2)⟩
  let eqGate : TensorNet K 2 := singleVertNet 2 (fun z => if z 0 = z 1 then 1 else 0)
  let andNotGate : TensorNet K 3 := singleVertNet 3 (fun z => if z 2 = (!z 0 && z 1) then 1 else 0)
  let andGate : TensorNet K 3 := singleVertNet 3 (fun z => if z 2 = (z 0 && z 1) then 1 else 0)
  let orGate : TensorNet K 3 := singleVertNet 3 (fun z => if z 2 = (z 0 || z 1) then 1 else 0)
  let arity : Mod → ℕ
    | Sum.inl _ => 2
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _) => 3
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl _ => eqGate
    | Sum.inr (Sum.inl _) => eqGate
    | Sum.inr (Sum.inr (_, _, _, ⟨0, _⟩)) => andNotGate
    | Sum.inr (Sum.inr (_, _, _, ⟨1, _⟩)) => andGate
    | Sum.inr (Sum.inr (_, _, _, ⟨2, _⟩)) => orGate
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with _ | _ | ⟨_, _, _, ⟨k, hk⟩⟩
    · exact singleVertNet_triv 2 (by omega) _
    · exact singleVertNet_triv 2 (by omega) _
    · match k, hk with
      | 0, _ => exact singleVertNet_triv 3 (by omega) _
      | 1, _ => exact singleVertNet_triv 3 (by omega) _
      | 2, _ => exact singleVertNet_triv 3 (by omega) _
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin totIn
    | Sum.inl (i, b) => fun p => match p with
        | ⟨0, _⟩ => Sum.inl (Sum.inl (0, i, b))
        | ⟨1, _⟩ => Sum.inr ⟨μ + i.1 * W + b.1, by
            have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
    | Sum.inr (Sum.inl (i, b)) => fun p => match p with
        | ⟨0, _⟩ => Sum.inl (Sum.inl (Fin.last μ, i, b))
        | ⟨1, _⟩ => Sum.inr ⟨μ + 2 ^ μ * W + i.1 * W + b.1, by
            have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
    | Sum.inr (Sum.inr (s, i, b, ⟨0, _⟩)) => fun p => match p with
        | ⟨0, _⟩ => Sum.inr ⟨s.1, by dsimp only [totIn]; omega⟩
        | ⟨1, _⟩ => Sum.inl (Sum.inl (s.castSucc, i, b))
        | ⟨2, _⟩ => Sum.inl (Sum.inr (s, i, b, false))
    | Sum.inr (Sum.inr (s, i, b, ⟨1, _⟩)) => fun p => match p with
        | ⟨0, _⟩ => Sum.inr ⟨s.1, by dsimp only [totIn]; omega⟩
        | ⟨1, _⟩ => Sum.inl (Sum.inl (s.castSucc, flipIdx s i, b))
        | ⟨2, _⟩ => Sum.inl (Sum.inr (s, i, b, true))
    | Sum.inr (Sum.inr (s, i, b, ⟨2, _⟩)) => fun p => match p with
        | ⟨0, _⟩ => Sum.inl (Sum.inr (s, i, b, false))
        | ⟨1, _⟩ => Sum.inl (Sum.inr (s, i, b, true))
        | ⟨2, _⟩ => Sum.inl (Sum.inl (s.succ, i, b))
  obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hNT, fun x => ?_, ?_⟩
  · intro τ arrIn arrOut xorIdx
    rw [hNE x]
    let stepIdx (s : Fin (μ + 1)) (i : Fin (2 ^ μ)) : Fin (2 ^ μ) :=
      ⟨i.1 ^^^ (bitsToNat τ % 2 ^ s.1),
        Nat.xor_lt_two_pow i.2 (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s.1))
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ s.2)))⟩
    let good : IntVar → Bool
      | Sum.inl (s, i, b) => arrIn (stepIdx s i) b
      | Sum.inr (s, i, b, false) => !τ s && arrIn (stepIdx s.castSucc i) b
      | Sum.inr (s, i, b, true) => τ s && arrIn (stepIdx s.castSucc (flipIdx s i)) b
    have hstep_recur : ∀ (s : Fin μ) (i : Fin (2 ^ μ)) (b : Fin W),
        ((!τ s && arrIn (stepIdx s.castSucc i) b) || (τ s && arrIn (stepIdx s.castSucc (flipIdx s i)) b)) =
        arrIn (stepIdx s.succ i) b := fun s i b => by
      have hidx : stepIdx s.succ i = if τ s then stepIdx s.castSucc (flipIdx s i) else stepIdx s.castSucc i := by
        apply Fin.ext
        dsimp only [stepIdx, flipIdx, Fin.val_succ, Fin.val_castSucc]
        rw [testBit_mod_succ_xor τ s]
        cases τ s
        · simp
        · simp [Nat.xor_assoc, Nat.xor_comm (2 ^ s.1)]
      rw [hidx]; cases τ s <;> simp
    have hterm : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good ∧ ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
        then 1 else 0 := by
      intro assign
      let evalM (m : Mod) : K := (net m).eval (fun p => Sum.elim assign x (wire m p))
      have hIn : ∀ i b, evalM (Sum.inl (i, b)) =
          if assign (Sum.inl (0, i, b)) = arrIn i b then 1 else 0 := fun i b => by
        dsimp only [evalM, net, eqGate, wire]; rw [singleVertNet_eval]; rfl
      have hOut : ∀ i b, evalM (Sum.inr (Sum.inl (i, b))) =
          if assign (Sum.inl (Fin.last μ, i, b)) = arrOut i b then 1 else 0 := fun i b => by
        dsimp only [evalM, net, eqGate, wire]; rw [singleVertNet_eval]; rfl
      have hM0 : ∀ s i b, evalM (Sum.inr (Sum.inr (s, i, b, ⟨0, by omega⟩))) =
          if assign (Sum.inr (s, i, b, false)) = (!τ s && assign (Sum.inl (s.castSucc, i, b))) then 1 else 0 :=
        fun s i b => by dsimp only [evalM, net, andNotGate, wire]; rw [singleVertNet_eval]; rfl
      have hM1 : ∀ s i b, evalM (Sum.inr (Sum.inr (s, i, b, ⟨1, by omega⟩))) =
          if assign (Sum.inr (s, i, b, true)) = (τ s && assign (Sum.inl (s.castSucc, flipIdx s i, b))) then 1 else 0 :=
        fun s i b => by dsimp only [evalM, net, andGate, wire]; rw [singleVertNet_eval]; rfl
      have hM2 : ∀ s i b, evalM (Sum.inr (Sum.inr (s, i, b, ⟨2, by omega⟩))) =
          if assign (Sum.inl (s.succ, i, b)) = (assign (Sum.inr (s, i, b, false)) || assign (Sum.inr (s, i, b, true)))
          then 1 else 0 :=
        fun s i b => by dsimp only [evalM, net, orGate, wire]; rw [singleVertNet_eval]; rfl
      by_cases hAll : assign = good ∧ ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
      · rw [if_pos hAll]
        rcases hAll with ⟨rfl, hOutEq⟩
        refine Finset.prod_eq_one fun m _ => ?_
        rcases m with ⟨i, b⟩ | ⟨i, b⟩ | ⟨s, i, b, ⟨k, hk⟩⟩
        · change evalM (Sum.inl (i, b)) = 1; rw [hIn]
          have h0 : stepIdx 0 i = i := Fin.ext (by dsimp only [stepIdx]; simp [Nat.mod_one])
          simp [good, h0]
        · change evalM (Sum.inr (Sum.inl (i, b))) = 1; rw [hOut]
          have hL : stepIdx (Fin.last μ) i = xorIdx i := Fin.ext rfl
          simp [good, hL, hOutEq i b]
        · match k, hk with
          | 0, _ => change evalM (Sum.inr (Sum.inr (s, i, b, ⟨0, by omega⟩))) = 1; rw [hM0]; simp [good]
          | 1, _ => change evalM (Sum.inr (Sum.inr (s, i, b, ⟨1, by omega⟩))) = 1; rw [hM1]; simp [good]
          | 2, _ => change evalM (Sum.inr (Sum.inr (s, i, b, ⟨2, by omega⟩))) = 1; rw [hM2]; simp [good, hstep_recur]
      · rw [if_neg hAll]
        by_contra hne
        have hnz : ∀ m : Mod, evalM m ≠ 0 := fun m hm => hne (Finset.prod_eq_zero (Finset.mem_univ m) hm)
        have hIn' : ∀ i b, assign (Sum.inl (0, i, b)) = arrIn i b := fun i b => by
          have := hnz (Sum.inl (i, b)); rw [hIn] at this; by_contra hc; exact this (if_neg hc)
        have hOut' : ∀ i b, assign (Sum.inl (Fin.last μ, i, b)) = arrOut i b := fun i b => by
          have := hnz (Sum.inr (Sum.inl (i, b))); rw [hOut] at this; by_contra hc; exact this (if_neg hc)
        have hM0' : ∀ s i b, assign (Sum.inr (s, i, b, false)) = (!τ s && assign (Sum.inl (s.castSucc, i, b))) :=
          fun s i b => by have := hnz (Sum.inr (Sum.inr (s, i, b, ⟨0, by omega⟩))); rw [hM0] at this; by_contra hc; exact this (if_neg hc)
        have hM1' : ∀ s i b, assign (Sum.inr (s, i, b, true)) = (τ s && assign (Sum.inl (s.castSucc, flipIdx s i, b))) :=
          fun s i b => by have := hnz (Sum.inr (Sum.inr (s, i, b, ⟨1, by omega⟩))); rw [hM1] at this; by_contra hc; exact this (if_neg hc)
        have hM2' : ∀ s i b, assign (Sum.inl (s.succ, i, b)) =
            (assign (Sum.inr (s, i, b, false)) || assign (Sum.inr (s, i, b, true))) :=
          fun s i b => by have := hnz (Sum.inr (Sum.inr (s, i, b, ⟨2, by omega⟩))); rw [hM2] at this; by_contra hc; exact this (if_neg hc)
        have hLayer : ∀ (n : ℕ) (hn : n ≤ μ) (i : Fin (2 ^ μ)) (b : Fin W),
            assign (Sum.inl (⟨n, Nat.lt_succ_of_le hn⟩, i, b)) = arrIn (stepIdx ⟨n, Nat.lt_succ_of_le hn⟩ i) b := by
          intro n
          induction n with
          | zero =>
            intro _ i b
            have h0 : stepIdx 0 i = i := Fin.ext (by dsimp only [stepIdx]; simp [Nat.mod_one])
            exact (hIn' i b).trans (congrArg (fun idx => arrIn idx b) h0.symm)
          | succ n ih =>
            intro hn i b
            let s : Fin μ := ⟨n, by omega⟩
            have h1 := hM2' s i b
            rw [hM0' s i b, hM1' s i b] at h1
            have hcs : s.castSucc = ⟨n, Nat.lt_succ_of_le (Nat.le_of_lt s.2)⟩ := Fin.ext rfl
            have hsc : s.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := Fin.ext rfl
            rw [hsc] at h1
            rw [h1, hcs, ih (Nat.le_of_lt s.2) i b, ih (Nat.le_of_lt s.2) (flipIdx s i) b]
            simpa [hcs, hsc] using hstep_recur s i b
        have hEqGood : assign = good := by
          funext v
          rcases v with ⟨⟨n, hn⟩, i, b⟩ | ⟨s, i, b, flg⟩
          · exact hLayer n (Nat.le_of_lt_succ hn) i b
          · have hcs : s.castSucc = ⟨s.1, Nat.lt_succ_of_le (Nat.le_of_lt s.2)⟩ := Fin.ext rfl
            cases flg
            · rw [hM0' s i b, hcs, hLayer s.1 (Nat.le_of_lt s.2) i b]; rfl
            · rw [hM1' s i b, hcs, hLayer s.1 (Nat.le_of_lt s.2) (flipIdx s i) b]; rfl
        have hOutEq : ∀ i b, arrOut i b = arrIn (xorIdx i) b := fun i b => by
          have h1 := hOut' i b
          rw [hEqGood] at h1
          have hL : stepIdx (Fin.last μ) i = xorIdx i := Fin.ext rfl
          exact h1.symm.trans (by dsimp only [good]; rw [hL])
        exact hAll ⟨hEqGood, hOutEq⟩
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    by_cases hC : ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
    · rw [if_pos hC]
      have h1 : ∀ assign : IntVar → Bool,
          (if assign = good ∧ ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b then (1 : K) else 0) =
          if assign = good then 1 else 0 := fun assign => by
        by_cases ha : assign = good
        · rw [if_pos ⟨ha, hC⟩, if_pos ha]
        · rw [if_neg (fun h => ha h.1), if_neg ha]
      rw [Finset.sum_congr rfl fun assign _ => h1 assign]
      exact sum_ite_eq_val good (1 : K)
    · rw [if_neg hC]
      refine Finset.sum_eq_zero fun assign _ => if_neg (fun h => hC h.2)
  · -- Size bound
    have hModSum : (∑ m : Mod, 3 * (net m).size) =
        9 * (2 ^ μ * W) + 9 * (2 ^ μ * W) + 36 * (μ * 2 ^ μ * W) := by
      have hSz : ∀ m : Mod, 3 * (net m).size =
          match m with | Sum.inl _ => 9 | Sum.inr (Sum.inl _) => 9 | Sum.inr (Sum.inr _) => 12 := fun m => by
        rcases m with _ | _ | ⟨_, _, _, ⟨k, hk⟩⟩
        · dsimp only [net, eqGate]; rw [singleVertNet_size]; rfl
        · dsimp only [net, eqGate]; rw [singleVertNet_size]; rfl
        · match k, hk with
          | 0, _ => dsimp only [net, andNotGate]; rw [singleVertNet_size]; rfl
          | 1, _ => dsimp only [net, andGate]; rw [singleVertNet_size]; rfl
          | 2, _ => dsimp only [net, orGate]; rw [singleVertNet_size]; rfl
      rw [Finset.sum_congr rfl fun m _ => hSz m]
      simp [Mod, Fintype.sum_sum_type, Finset.sum_const, smul_eq_mul]; ring
    have hCardInt : Fintype.card IntVar = (μ + 1) * 2 ^ μ * W + 2 * μ * 2 ^ μ * W := by
      simp [IntVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    have hDist : 2 ^ μ * (μ + 1) * W = μ * 2 ^ μ * W + 2 ^ μ * W := by ring
    have hCardInt2 : Fintype.card IntVar = 3 * (μ * 2 ^ μ * W) + 2 ^ μ * W := by rw [hCardInt]; ring
    rw [hModSum, hCardInt2] at hNS
    dsimp only [totIn] at hNS
    rw [hDist]
    omega

/-! ## Section 4: Part 3 — Fixed-Length Dynamic Inter-Position Router (`fixedEdgeRouteNet`) -/

private lemma fixedEdgeRoute_iff
    (H_src H_dst D_out D_in L_msg w_chk B_e B_c K_chk : ℕ)
    (hw : 1 ≤ w_chk) (hKpos : 1 ≤ K_chk) (hKmul : L_msg ≤ K_chk * w_chk)
    (hBc : K_chk ≤ 2 ^ B_c)
    (actOut : Fin H_src → Fin D_out → Bool)
    (eidOutBits : Fin H_src → Fin D_out → Fin B_e → Bool)
    (msgOut : Fin H_src → Fin D_out → Fin L_msg → Bool)
    (actIn : Fin H_dst → Fin D_in → Bool)
    (eidInBits : Fin H_dst → Fin D_in → Fin B_e → Bool)
    (msgIn : Fin H_dst → Fin D_in → Fin L_msg → Bool)
    (hOutInj : ∀ i₁ d₁ i₂ d₂, actOut i₁ d₁ = true → actOut i₂ d₂ = true →
      bitsToNat (eidOutBits i₁ d₁) = bitsToNat (eidOutBits i₂ d₂) → i₁ = i₂ ∧ d₁ = d₂)
    (hInInj : ∀ j₁ d₁ j₂ d₂, actIn j₁ d₁ = true → actIn j₂ d₂ = true →
      bitsToNat (eidInBits j₁ d₁) = bitsToNat (eidInBits j₂ d₂) → j₁ = j₂ ∧ d₁ = d₂)
    (y : Fin ((H_src * D_out * K_chk + H_dst * D_in * K_chk) * ((B_e + B_c + w_chk) + 1)) → Bool)
    (srcEquiv : (Fin H_src × Fin D_out) × Fin K_chk ≃ Fin (H_src * D_out * K_chk))
    (dstEquiv : (Fin H_dst × Fin D_in) × Fin K_chk ≃ Fin (H_dst * D_in * K_chk))
    (hActO : ∀ i d c hlt, y ⟨(srcEquiv ((i, d), c)).1 * ((B_e + B_c + w_chk) + 1), hlt⟩ = actOut i d)
    (hActI : ∀ j d c hlt,
      y ⟨(H_src * D_out * K_chk + (dstEquiv ((j, d), c)).1) * ((B_e + B_c + w_chk) + 1), hlt⟩ = actIn j d)
    (hPayO : ∀ i d c (b : Fin (B_e + B_c + w_chk)) hlt,
      y ⟨(srcEquiv ((i, d), c)).1 * ((B_e + B_c + w_chk) + 1) + 1 + b.1, hlt⟩ =
        if hb1 : b.1 < B_e then eidOutBits i d ⟨b.1, hb1⟩
        else if _hb2 : b.1 < B_e + B_c then Nat.testBit c.1 (b.1 - B_e)
        else if hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgOut i d ⟨c.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false)
    (hPayI : ∀ j d c (b : Fin (B_e + B_c + w_chk)) hlt,
      y ⟨(H_src * D_out * K_chk + (dstEquiv ((j, d), c)).1) * ((B_e + B_c + w_chk) + 1) + 1 + b.1, hlt⟩ =
        if hb1 : b.1 < B_e then eidInBits j d ⟨b.1, hb1⟩
        else if _hb2 : b.1 < B_e + B_c then Nat.testBit c.1 (b.1 - B_e)
        else if hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgIn j d ⟨c.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false) :
    let N_src_chk := H_src * D_out * K_chk
    let N_dst_chk := H_dst * D_in * K_chk
    let w := B_e + B_c + w_chk
    (∃ e : { s : Fin N_src_chk //
        y ⟨s.1 * (w + 1), by
          have h2 : s.1 * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
            calc s.1 * (w + 1) + (w + 1) = (s.1 + 1) * (w + 1) := by ring
              _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega⟩ = true } ≃
      { t : Fin N_dst_chk //
        y ⟨(N_src_chk + t.1) * (w + 1), by
          have h2 : (N_src_chk + t.1) * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
            calc (N_src_chk + t.1) * (w + 1) + (w + 1) = (N_src_chk + t.1 + 1) * (w + 1) := by ring
              _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega⟩ = true },
      ∀ s,
        (fun b : Fin w => y ⟨(N_src_chk + (e s).1.1) * (w + 1) + 1 + b.1, by
          have h2 : (N_src_chk + (e s).1.1) * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
            calc (N_src_chk + (e s).1.1) * (w + 1) + (w + 1) = (N_src_chk + (e s).1.1 + 1) * (w + 1) := by ring
              _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega⟩) =
        (fun b : Fin w => y ⟨s.1.1 * (w + 1) + 1 + b.1, by
          have h2 : s.1.1 * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
            calc s.1.1 * (w + 1) + (w + 1) = (s.1.1 + 1) * (w + 1) := by ring
              _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega⟩)) ↔
    ((∀ i d, actOut i d = true →
        ∃ j d', actIn j d' = true ∧
          bitsToNat (eidInBits j d') = bitsToNat (eidOutBits i d) ∧ msgIn j d' = msgOut i d) ∧
     (∀ j d', actIn j d' = true →
        ∃ i d, actOut i d = true ∧
          bitsToNat (eidOutBits i d) = bitsToNat (eidInBits j d') ∧ msgOut i d = msgIn j d')) := by
  intro N_src_chk N_dst_chk w
  have hSrcLt : ∀ s : Fin N_src_chk,
      s.1 * (B_e + B_c + w_chk + 1) < (H_src * D_out * K_chk + H_dst * D_in * K_chk) * (B_e + B_c + w_chk + 1) := fun s => by
    have h2 : s.1 * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
      calc s.1 * (w + 1) + (w + 1) = (s.1 + 1) * (w + 1) := by ring
        _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega
  have hDstLt : ∀ t : Fin N_dst_chk,
      (H_src * D_out * K_chk + t.1) * (B_e + B_c + w_chk + 1) <
        (H_src * D_out * K_chk + H_dst * D_in * K_chk) * (B_e + B_c + w_chk + 1) := fun t => by
    have h2 : (N_src_chk + t.1) * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
      calc (N_src_chk + t.1) * (w + 1) + (w + 1) = (N_src_chk + t.1 + 1) * (w + 1) := by ring
        _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [N_src_chk, N_dst_chk, w] at h2 ⊢; omega
  have hSrcPayLt : ∀ (s : Fin N_src_chk) (b : Fin w),
      s.1 * (B_e + B_c + w_chk + 1) + 1 + b.1 <
        (H_src * D_out * K_chk + H_dst * D_in * K_chk) * (B_e + B_c + w_chk + 1) := fun s b => by
    have h2 : s.1 * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
      calc s.1 * (w + 1) + (w + 1) = (s.1 + 1) * (w + 1) := by ring
        _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [N_src_chk, N_dst_chk, w] at h2 b ⊢; omega
  have hDstPayLt : ∀ (t : Fin N_dst_chk) (b : Fin w),
      (H_src * D_out * K_chk + t.1) * (B_e + B_c + w_chk + 1) + 1 + b.1 <
        (H_src * D_out * K_chk + H_dst * D_in * K_chk) * (B_e + B_c + w_chk + 1) := fun t b => by
    have h2 : (N_src_chk + t.1) * (w + 1) + (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) := by
      calc (N_src_chk + t.1) * (w + 1) + (w + 1) = (N_src_chk + t.1 + 1) * (w + 1) := by ring
        _ ≤ (N_src_chk + N_dst_chk) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [N_src_chk, N_dst_chk, w] at h2 b ⊢; omega
  have hPayEq_iff : ∀ (i : Fin H_src) (d : Fin D_out) (c : Fin K_chk)
      (j : Fin H_dst) (d' : Fin D_in) (c' : Fin K_chk),
      (∀ b : Fin w,
        (if hb1 : b.1 < B_e then eidInBits j d' ⟨b.1, hb1⟩
        else if hb2 : b.1 < B_e + B_c then Nat.testBit c'.1 (b.1 - B_e)
        else if hq : c'.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgIn j d' ⟨c'.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false) =
        (if hb1 : b.1 < B_e then eidOutBits i d ⟨b.1, hb1⟩
        else if _hb2 : b.1 < B_e + B_c then Nat.testBit c.1 (b.1 - B_e)
        else if hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgOut i d ⟨c.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false)) ↔
      bitsToNat (eidInBits j d') = bitsToNat (eidOutBits i d) ∧ c' = c ∧
      ∀ q : Fin L_msg, q.1 / w_chk = c.1 → msgIn j d' q = msgOut i d q := by
    intro i d c j d' c'
    constructor
    · intro hAll
      have hEid : bitsToNat (eidInBits j d') = bitsToNat (eidOutBits i d) := by
        rw [bitsToNat_eq_iff]; funext b
        have := hAll ⟨b.1, by dsimp only [w]; omega⟩
        simpa [dif_pos b.2] using this
      have hCeq : c' = c := by
        apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < B_c
        · have := hAll ⟨B_e + k, by dsimp only [w]; omega⟩
          simpa [dif_neg (by omega : ¬ B_e + k < B_e), dif_pos (by omega : B_e + k < B_e + B_c),
            hk, Nat.add_sub_cancel_left] using this
        · have hlt1 : c'.1 < 2 ^ k := lt_of_lt_of_le (lt_of_lt_of_le c'.2 hBc) (Nat.pow_le_pow_right (by omega) (by omega))
          have hlt2 : c.1 < 2 ^ k := lt_of_lt_of_le (lt_of_lt_of_le c.2 hBc) (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
      refine ⟨hEid, hCeq, fun q hqdiv => ?_⟩
      subst hCeq
      have hmod : q.1 % w_chk < w_chk := Nat.mod_lt _ (by omega)
      have hdm : c'.1 * w_chk + q.1 % w_chk = q.1 := by
        rw [← hqdiv, mul_comm]; exact Nat.div_add_mod q.1 w_chk
      have := hAll ⟨B_e + B_c + q.1 % w_chk, by dsimp only [w]; omega⟩
      simp only [dif_neg (by omega : ¬ B_e + B_c + q.1 % w_chk < B_e),
        dif_neg (by omega : ¬ B_e + B_c + q.1 % w_chk < B_e + B_c)] at this
      have hsub : B_e + B_c + q.1 % w_chk - B_e - B_c = q.1 % w_chk := by omega
      simp only [hsub, hdm, dif_pos q.2] at this
      exact this
    · rintro ⟨hEid, rfl, hMsg⟩ b
      by_cases hb1 : b.1 < B_e
      · rw [dif_pos hb1, dif_pos hb1]
        exact congrFun ((bitsToNat_eq_iff _ _).mp hEid) ⟨b.1, hb1⟩
      · rw [dif_neg hb1, dif_neg hb1]
        by_cases hb2 : b.1 < B_e + B_c
        · rw [dif_pos hb2, dif_pos hb2]
        · rw [dif_neg hb2, dif_neg hb2]
          by_cases hq : c'.1 * w_chk + (b.1 - B_e - B_c) < L_msg
          · rw [dif_pos hq, dif_pos hq]
            refine hMsg ⟨c'.1 * w_chk + (b.1 - B_e - B_c), hq⟩ ?_
            have hrem : b.1 - B_e - B_c < w_chk := by dsimp only [w] at b; omega
            change (c'.1 * w_chk + (b.1 - B_e - B_c)) / w_chk = c'.1
            rw [mul_comm _ w_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
          · rw [dif_neg hq, dif_neg hq]
  constructor
  · rintro ⟨e, he⟩
    constructor
    · intro i d haO
      let c0 : Fin K_chk := ⟨0, by omega⟩
      let s0 := srcEquiv ((i, d), c0)
      have hs0 : y ⟨s0.1 * (w + 1), hSrcLt s0⟩ = true := (hActO i d c0 (hSrcLt s0)).trans haO
      let t0 := (e ⟨s0, hs0⟩).1
      let j := (dstEquiv.symm t0).1.1
      let d' := (dstEquiv.symm t0).1.2
      let c0' := (dstEquiv.symm t0).2
      have ht0_eq : t0 = dstEquiv ((j, d'), c0') := (dstEquiv.apply_symm_apply t0).symm
      have haI : actIn j d' = true := by
        have h := (e ⟨s0, hs0⟩).2
        rw [← hActI j d' c0' (hDstLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val ht0_eq]))).symm.trans h
      have hP0 := fun b => congrFun (he ⟨s0, hs0⟩) b
      have hP0' : bitsToNat (eidInBits j d') = bitsToNat (eidOutBits i d) ∧ c0' = c0 ∧ _ :=
        (hPayEq_iff i d c0 j d' c0').mp (fun b => by
          have hb := hP0 b
          have h1 := hPayO i d c0 b (hSrcPayLt _ b)
          have h2 := hPayI j d' c0' b (hDstPayLt _ b)
          have ht0v : t0.1 = (dstEquiv ((j, d'), c0')).1 := congrArg Fin.val ht0_eq
          exact h2.symm.trans ((congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [ht0v]))).trans (hb.trans h1)))
      refine ⟨j, d', haI, hP0'.1, funext fun q => ?_⟩
      let cq : Fin K_chk := ⟨q.1 / w_chk, by
        by_contra hge; push Not at hge
        have : K_chk * w_chk ≤ (q.1 / w_chk) * w_chk := Nat.mul_le_mul_right w_chk hge
        have := Nat.div_mul_le_self q.1 w_chk; omega⟩
      let sq := srcEquiv ((i, d), cq)
      have hsq : y ⟨sq.1 * (w + 1), hSrcLt sq⟩ = true := (hActO i d cq (hSrcLt sq)).trans haO
      let tq := (e ⟨sq, hsq⟩).1
      let jq := (dstEquiv.symm tq).1.1
      let dq' := (dstEquiv.symm tq).1.2
      let cq' := (dstEquiv.symm tq).2
      have htq_eq : tq = dstEquiv ((jq, dq'), cq') := (dstEquiv.apply_symm_apply tq).symm
      have haIq : actIn jq dq' = true := by
        have h := (e ⟨sq, hsq⟩).2
        rw [← hActI jq dq' cq' (hDstLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val htq_eq]))).symm.trans h
      have hPq' : bitsToNat (eidInBits jq dq') = bitsToNat (eidOutBits i d) ∧ cq' = cq ∧
          ∀ q' : Fin L_msg, q'.1 / w_chk = cq.1 → msgIn jq dq' q' = msgOut i d q' :=
        (hPayEq_iff i d cq jq dq' cq').mp (fun b => by
          have hb := congrFun (he ⟨sq, hsq⟩) b
          have h1 := hPayO i d cq b (hSrcPayLt _ b)
          have h2 := hPayI jq dq' cq' b (hDstPayLt _ b)
          have htqv : tq.1 = (dstEquiv ((jq, dq'), cq')).1 := congrArg Fin.val htq_eq
          exact h2.symm.trans ((congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [htqv]))).trans (hb.trans h1)))
      have hjd : jq = j ∧ dq' = d' := hInInj jq dq' j d' haIq haI (hPq'.1.trans hP0'.1.symm)
      have h1 : jq = j := hjd.1
      have h2 : dq' = d' := hjd.2
      rw [← h1, ← h2]
      exact hPq'.2.2 q rfl
    · intro j d' haI
      let c0 : Fin K_chk := ⟨0, by omega⟩
      let t0 := dstEquiv ((j, d'), c0)
      have ht0 : y ⟨(N_src_chk + t0.1) * (w + 1), hDstLt t0⟩ = true := (hActI j d' c0 (hDstLt t0)).trans haI
      let s0 := (e.symm ⟨t0, ht0⟩).1
      let i := (srcEquiv.symm s0).1.1
      let d := (srcEquiv.symm s0).1.2
      let c0s := (srcEquiv.symm s0).2
      have hs0_eq : s0 = srcEquiv ((i, d), c0s) := (srcEquiv.apply_symm_apply s0).symm
      have haO : actOut i d = true := by
        have h := (e.symm ⟨t0, ht0⟩).2
        rw [← hActO i d c0s (hSrcLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val hs0_eq]))).symm.trans h
      have heqv : (e (e.symm ⟨t0, ht0⟩)).1.1 = t0.1 :=
        congrArg (fun z => z.1.1) (e.apply_symm_apply ⟨t0, ht0⟩)
      have hP0 := fun b => congrFun (he (e.symm ⟨t0, ht0⟩)) b
      have hP0' : bitsToNat (eidInBits j d') = bitsToNat (eidOutBits i d) ∧ _ :=
        (hPayEq_iff i d c0s j d' c0).mp (fun b => by
          have hb := hP0 b
          have h1 := hPayO i d c0s b (hSrcPayLt _ b)
          have h2 := hPayI j d' c0 b (hDstPayLt _ b)
          have hs0v : s0.1 = (srcEquiv ((i, d), c0s)).1 := congrArg Fin.val hs0_eq
          have hL := congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [heqv]) :
            (⟨(N_src_chk + (e (e.symm ⟨t0, ht0⟩)).1.1) * (w + 1) + 1 + b.1, hDstPayLt _ b⟩ : Fin _) =
            ⟨(N_src_chk + t0.1) * (w + 1) + 1 + b.1, hDstPayLt t0 b⟩)
          exact h2.symm.trans (hL.symm.trans (hb.trans ((congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [hs0v]))).trans h1))))
      refine ⟨i, d, haO, hP0'.1.symm, funext fun q => ?_⟩
      let cq : Fin K_chk := ⟨q.1 / w_chk, by
        by_contra hge; push Not at hge
        have : K_chk * w_chk ≤ (q.1 / w_chk) * w_chk := Nat.mul_le_mul_right w_chk hge
        have := Nat.div_mul_le_self q.1 w_chk; omega⟩
      let sq := srcEquiv ((i, d), cq)
      have hsq : y ⟨sq.1 * (w + 1), hSrcLt sq⟩ = true := (hActO i d cq (hSrcLt sq)).trans haO
      let tq := (e ⟨sq, hsq⟩).1
      let jq := (dstEquiv.symm tq).1.1
      let dq' := (dstEquiv.symm tq).1.2
      let cq' := (dstEquiv.symm tq).2
      have htq_eq : tq = dstEquiv ((jq, dq'), cq') := (dstEquiv.apply_symm_apply tq).symm
      have haIq : actIn jq dq' = true := by
        have h := (e ⟨sq, hsq⟩).2
        rw [← hActI jq dq' cq' (hDstLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val htq_eq]))).symm.trans h
      have hPq' : bitsToNat (eidInBits jq dq') = bitsToNat (eidOutBits i d) ∧ cq' = cq ∧
          ∀ q' : Fin L_msg, q'.1 / w_chk = cq.1 → msgIn jq dq' q' = msgOut i d q' :=
        (hPayEq_iff i d cq jq dq' cq').mp (fun b => by
          have hb := congrFun (he ⟨sq, hsq⟩) b
          have h1 := hPayO i d cq b (hSrcPayLt _ b)
          have h2 := hPayI jq dq' cq' b (hDstPayLt _ b)
          have htqv : tq.1 = (dstEquiv ((jq, dq'), cq')).1 := congrArg Fin.val htq_eq
          exact h2.symm.trans ((congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [htqv]))).trans (hb.trans h1)))
      have hjd : jq = j ∧ dq' = d' := hInInj jq dq' j d' haIq haI (hPq'.1.trans hP0'.1.symm)
      have h1 : jq = j := hjd.1
      have h2 : dq' = d' := hjd.2
      rw [← h1, ← h2]
      exact (hPq'.2.2 q rfl).symm
  · rintro ⟨hFwd, hBwd⟩
    let toFun : { s : Fin N_src_chk // y ⟨s.1 * (w + 1), hSrcLt s⟩ = true } →
        { t : Fin N_dst_chk // y ⟨(N_src_chk + t.1) * (w + 1), hDstLt t⟩ = true } := fun s =>
      let i := (srcEquiv.symm s.1).1.1
      let d := (srcEquiv.symm s.1).1.2
      let c := (srcEquiv.symm s.1).2
      have haO : actOut i d = true := by
        rw [← hActO i d c (hSrcLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val (srcEquiv.apply_symm_apply s.1)]))).trans s.2
      let hEx := hFwd i d haO
      let j := Classical.choose hEx
      let d' := Classical.choose (Classical.choose_spec hEx)
      have hsp := Classical.choose_spec (Classical.choose_spec hEx)
      ⟨dstEquiv ((j, d'), c), (hActI j d' c (hDstLt _)).trans hsp.1⟩
    let invFun : { t : Fin N_dst_chk // y ⟨(N_src_chk + t.1) * (w + 1), hDstLt t⟩ = true } →
        { s : Fin N_src_chk // y ⟨s.1 * (w + 1), hSrcLt s⟩ = true } := fun t =>
      let j := (dstEquiv.symm t.1).1.1
      let d' := (dstEquiv.symm t.1).1.2
      let c := (dstEquiv.symm t.1).2
      have haI : actIn j d' = true := by
        rw [← hActI j d' c (hDstLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val (dstEquiv.apply_symm_apply t.1)]))).trans t.2
      let hEx := hBwd j d' haI
      let i := Classical.choose hEx
      let d := Classical.choose (Classical.choose_spec hEx)
      have hsp := Classical.choose_spec (Classical.choose_spec hEx)
      ⟨srcEquiv ((i, d), c), (hActO i d c (hSrcLt _)).trans hsp.1⟩
    refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
    · intro s
      apply Subtype.ext
      let i := (srcEquiv.symm s.1).1.1
      let d := (srcEquiv.symm s.1).1.2
      let c := (srcEquiv.symm s.1).2
      have haO : actOut i d = true := by
        rw [← hActO i d c (hSrcLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val (srcEquiv.apply_symm_apply s.1)]))).trans s.2
      have hsp1 := Classical.choose_spec (Classical.choose_spec (hFwd i d haO))
      let j := Classical.choose (hFwd i d haO)
      let d' := Classical.choose (Classical.choose_spec (hFwd i d haO))
      let t := toFun s
      have ht_symm : dstEquiv.symm t.1 = ((j, d'), c) := dstEquiv.symm_apply_apply _
      let j2 := (dstEquiv.symm t.1).1.1
      let d2' := (dstEquiv.symm t.1).1.2
      let c2 := (dstEquiv.symm t.1).2
      have hj2 : j2 = j := congrArg (fun p => p.1.1) ht_symm
      have hd2' : d2' = d' := congrArg (fun p => p.1.2) ht_symm
      have hc2 : c2 = c := congrArg Prod.snd ht_symm
      have haI : actIn j2 d2' = true := by rw [hj2, hd2']; exact hsp1.1
      have hsp2 := Classical.choose_spec (Classical.choose_spec (hBwd j2 d2' haI))
      have heid2 : bitsToNat (eidInBits j2 d2') = bitsToNat (eidInBits j d') := by rw [hj2, hd2']
      have hid := hOutInj _ _ i d hsp2.1 haO (hsp2.2.1.trans (heid2.trans hsp1.2.1))
      have hpair : ((Classical.choose (hBwd j2 d2' haI),
          Classical.choose (Classical.choose_spec (hBwd j2 d2' haI))), c2) = srcEquiv.symm s.1 :=
        Prod.ext (Prod.ext hid.1 hid.2) hc2
      exact (congrArg srcEquiv hpair).trans (srcEquiv.apply_symm_apply s.1)
    · intro t
      apply Subtype.ext
      let j := (dstEquiv.symm t.1).1.1
      let d' := (dstEquiv.symm t.1).1.2
      let c := (dstEquiv.symm t.1).2
      have haI : actIn j d' = true := by
        rw [← hActI j d' c (hDstLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val (dstEquiv.apply_symm_apply t.1)]))).trans t.2
      have hsp1 := Classical.choose_spec (Classical.choose_spec (hBwd j d' haI))
      let i := Classical.choose (hBwd j d' haI)
      let d := Classical.choose (Classical.choose_spec (hBwd j d' haI))
      let s := invFun t
      have hs_symm : srcEquiv.symm s.1 = ((i, d), c) := srcEquiv.symm_apply_apply _
      let i2 := (srcEquiv.symm s.1).1.1
      let d2 := (srcEquiv.symm s.1).1.2
      let c2 := (srcEquiv.symm s.1).2
      have hi2 : i2 = i := congrArg (fun p => p.1.1) hs_symm
      have hd2 : d2 = d := congrArg (fun p => p.1.2) hs_symm
      have hc2 : c2 = c := congrArg Prod.snd hs_symm
      have haO : actOut i2 d2 = true := by rw [hi2, hd2]; exact hsp1.1
      have hsp2 := Classical.choose_spec (Classical.choose_spec (hFwd i2 d2 haO))
      have heid2 : bitsToNat (eidOutBits i2 d2) = bitsToNat (eidOutBits i d) := by rw [hi2, hd2]
      have hjd := hInInj _ _ j d' hsp2.1 haI (hsp2.2.1.trans (heid2.trans hsp1.2.1))
      have hpair : ((Classical.choose (hFwd i2 d2 haO),
          Classical.choose (Classical.choose_spec (hFwd i2 d2 haO))), c2) = dstEquiv.symm t.1 :=
        Prod.ext (Prod.ext hjd.1 hjd.2) hc2
      exact (congrArg dstEquiv hpair).trans (dstEquiv.apply_symm_apply t.1)
    · intro s; funext b
      let i := (srcEquiv.symm s.1).1.1
      let d := (srcEquiv.symm s.1).1.2
      let c := (srcEquiv.symm s.1).2
      have haO : actOut i d = true := by
        rw [← hActO i d c (hSrcLt _)]
        exact (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [congrArg Fin.val (srcEquiv.apply_symm_apply s.1)]))).trans s.2
      have hsp := Classical.choose_spec (Classical.choose_spec (hFwd i d haO))
      have hs_eq : (srcEquiv ((i, d), c)).1 = s.1.1 := congrArg Fin.val (srcEquiv.apply_symm_apply s.1)
      have h1 := hPayO i d c b (hSrcPayLt _ b)
      have h2 := hPayI (Classical.choose (hFwd i d haO)) (Classical.choose (Classical.choose_spec (hFwd i d haO))) c b (hDstPayLt _ b)
      have h3 := (hPayEq_iff i d c _ _ c).mpr ⟨hsp.2.1, rfl, fun q _ => congrFun hsp.2.2 q⟩ b
      dsimp only [toFun]
      exact h2.trans (h3.trans (h1.symm.trans (congrArg y (Fin.ext (by dsimp only [N_src_chk, N_dst_chk, w]; rw [hs_eq])))))

private lemma fixedEdgeRoute_exists {K : Type} [Field K]
    (a : ℕ) (C_rt ζ : ℝ) (_ha : 2 ≤ a) (hCrt : 0 < C_rt) (_hζ : 0 < ζ)
    (hBij : ∀ (N_src N_dst w : ℕ),
      let M : ℕ := max 1 (max N_src N_dst)
      let h_c : ℕ := max 1 (Nat.clog 2 M)
      h_c ^ a ≤ w + 1 →
      let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
        let act_out (i : Fin N_src) : Bool :=
          input ⟨i.1 * (w + 1), by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
          input ⟨i.1 * (w + 1) + 1 + b.1, by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let act_in (j : Fin N_dst) : Bool :=
          input ⟨(N_src + j.1) * (w + 1), by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
          input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
      (netVol K activeBijFun : ℝ) ≤
        C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ)
    (H_src H_dst D_out D_in L_msg w_chk B_e B_c : ℕ)
    (hw : 1 ≤ w_chk)
    (hBc : max 1 ((L_msg + w_chk - 1) / w_chk) ≤ 2 ^ B_c)
    (hWide :
      let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
      let N_src_chk : ℕ := H_src * D_out * K_chk
      let N_dst_chk : ℕ := H_dst * D_in * K_chk
      let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
      let h_st : ℕ := max 1 (Nat.clog 2 M_st)
      h_st ^ a ≤ B_e + B_c + w_chk + 1) :
    let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
    let N_src_chk : ℕ := H_src * D_out * K_chk
    let N_dst_chk : ℕ := H_dst * D_in * K_chk
    let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
    let h_st : ℕ := max 1 (Nat.clog 2 M_st)
    let recW : ℕ := 1 + B_e + L_msg
    let totSrc : ℕ := H_src * D_out * recW
    let totDst : ℕ := H_dst * D_in * recW
    let totIn : ℕ := totSrc + totDst
    ∃ N : TensorNet K totIn,
      N.isTrivalent ∧
      (∀ x : Fin totIn → Bool,
        let actOut (i : Fin H_src) (d : Fin D_out) : Bool :=
          x ⟨(i.1 * D_out + d.1) * recW, by
            have h0 : i.1 * D_out + d.1 < H_src * D_out := by
              have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
              rw [Nat.succ_mul] at this; omega
            have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
              Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
        let eidOut (i : Fin H_src) (d : Fin D_out) : ℕ :=
          bitsToNat fun b : Fin B_e =>
            x ⟨(i.1 * D_out + d.1) * recW + 1 + b.1, by
              have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                rw [Nat.succ_mul] at this; omega
              have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
        let msgOut (i : Fin H_src) (d : Fin D_out) (q : Fin L_msg) : Bool :=
          x ⟨(i.1 * D_out + d.1) * recW + 1 + B_e + q.1, by
            have h0 : i.1 * D_out + d.1 < H_src * D_out := by
              have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
              rw [Nat.succ_mul] at this; omega
            have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
              Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
        let actIn (j : Fin H_dst) (d : Fin D_in) : Bool :=
          x ⟨totSrc + (j.1 * D_in + d.1) * recW, by
            have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
              have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
              rw [Nat.succ_mul] at this; omega
            have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
              Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
        let eidIn (j : Fin H_dst) (d : Fin D_in) : ℕ :=
          bitsToNat fun b : Fin B_e =>
            x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + b.1, by
              have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                rw [Nat.succ_mul] at this; omega
              have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
        let msgIn (j : Fin H_dst) (d : Fin D_in) (q : Fin L_msg) : Bool :=
          x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + B_e + q.1, by
            have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
              have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
              rw [Nat.succ_mul] at this; omega
            have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
              Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
        (∀ i₁ d₁ i₂ d₂, actOut i₁ d₁ = true → actOut i₂ d₂ = true →
          eidOut i₁ d₁ = eidOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
        (∀ j₁ d₁ j₂ d₂, actIn j₁ d₁ = true → actIn j₂ d₂ = true →
          eidIn j₁ d₁ = eidIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) →
        N.eval x =
          if (∀ i d, actOut i d = true →
                ∃ j d', actIn j d' = true ∧ eidIn j d' = eidOut i d ∧ msgIn j d' = msgOut i d) ∧
             (∀ j d', actIn j d' = true →
                ∃ i d, actOut i d = true ∧ eidOut i d = eidIn j d' ∧ msgOut i d = msgIn j d')
          then 1 else 0) ∧
      (N.size : ℝ) ≤
        (60 : ℝ) *
          ((((H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) +
            C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  intro K_chk N_src_chk N_dst_chk M_st h_st recW totSrc totDst totIn
  have hKpos : 1 ≤ K_chk := le_max_left _ _
  have hKmul : L_msg ≤ K_chk * w_chk := by
    have h1 : (L_msg + w_chk - 1) / w_chk ≤ K_chk := le_max_right _ _
    have h2 : L_msg ≤ ((L_msg + w_chk - 1) / w_chk) * w_chk := by
      have hdm := Nat.div_add_mod (L_msg + w_chk - 1) w_chk
      have hmod := Nat.mod_lt (L_msg + w_chk - 1) (by omega : 0 < w_chk)
      rw [mul_comm] at hdm; omega
    exact le_trans h2 (Nat.mul_le_mul_right w_chk h1)
  let w : ℕ := B_e + B_c + w_chk
  have hVol := hBij N_src_chk N_dst_chk w hWide
  obtain ⟨N_bij, hBijT, hBijE, hBijS_nat⟩ := exists_trivalent_of_netVol (K := K) (le_refl _)
  have hBijS : (N_bij.size : ℝ) ≤ C_rt * (M_st : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ :=
    le_trans (by exact_mod_cast hBijS_nat) hVol
  let arity : Unit ⊕ Bool → ℕ
    | Sum.inl () => (N_src_chk + N_dst_chk) * (w + 1)
    | Sum.inr _ => 1
  let net : ∀ m : Unit ⊕ Bool, TensorNet K (arity m)
    | Sum.inl () => N_bij
    | Sum.inr false => singleVertNet 1 (fun z => if z 0 = false then 1 else 0)
    | Sum.inr true => singleVertNet 1 (fun z => if z 0 = true then 1 else 0)
  have hTriv : ∀ m : Unit ⊕ Bool, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨_ | _⟩
    · exact hBijT
    · exact singleVertNet_triv 1 (by omega) _
    · exact singleVertNet_triv 1 (by omega) _
  let wire : ∀ m : Unit ⊕ Bool, Fin (arity m) → Bool ⊕ Fin totIn
    | Sum.inr b => fun _ => Sum.inl b
    | Sum.inl () => fun p =>
        let slot := p.1 / (w + 1)
        let off := p.1 % (w + 1)
        if hS : slot < N_src_chk then
          let pair := slot / K_chk
          let c := slot % K_chk
          have hpair : pair < H_src * D_out :=
            Nat.div_lt_of_lt_mul (by dsimp only [N_src_chk] at hS; rw [mul_comm]; exact hS)
          if h0 : off = 0 then
            Sum.inr ⟨pair * recW, by
              have h1 : (pair + 1) * recW ≤ H_src * D_out * recW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
          else if h1 : off < 1 + B_e then
            Sum.inr ⟨pair * recW + 1 + (off - 1), by
              have hm : (pair + 1) * recW ≤ H_src * D_out * recW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totSrc, recW] at hm ⊢; omega⟩
          else if h2 : off < 1 + B_e + B_c then
            Sum.inl (Nat.testBit c (off - 1 - B_e))
          else
            let q := c * w_chk + (off - 1 - B_e - B_c)
            if hq : q < L_msg then
              Sum.inr ⟨pair * recW + 1 + B_e + q, by
                have hm : (pair + 1) * recW ≤ H_src * D_out * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totSrc, recW] at hm ⊢; omega⟩
            else Sum.inl false
        else
          let slotD := slot - N_src_chk
          have hD : slotD < N_dst_chk := by
            have hlt : slot < N_src_chk + N_dst_chk :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact p.2)
            omega
          let pair := slotD / K_chk
          let c := slotD % K_chk
          have hpair : pair < H_dst * D_in :=
            Nat.div_lt_of_lt_mul (by dsimp only [N_dst_chk] at hD; rw [mul_comm]; exact hD)
          if h0 : off = 0 then
            Sum.inr ⟨totSrc + pair * recW, by
              have h1 : (pair + 1) * recW ≤ H_dst * D_in * recW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
          else if h1 : off < 1 + B_e then
            Sum.inr ⟨totSrc + pair * recW + 1 + (off - 1), by
              have hm : (pair + 1) * recW ≤ H_dst * D_in * recW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totDst, recW] at hm ⊢; omega⟩
          else if h2 : off < 1 + B_e + B_c then
            Sum.inl (Nat.testBit c (off - 1 - B_e))
          else
            let q := c * w_chk + (off - 1 - B_e - B_c)
            if hq : q < L_msg then
              Sum.inr ⟨totSrc + pair * recW + 1 + B_e + q, by
                have hm : (pair + 1) * recW ≤ H_dst * D_in * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totDst, recW] at hm ⊢; omega⟩
            else Sum.inl false
  obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet Bool (Unit ⊕ Bool) arity net hTriv wire
  refine ⟨N, hNT, fun x => ?_, ?_⟩
  · intro actOut eidOut msgOut actIn eidIn msgIn hOutInj hInInj
    rw [hNE x]
    let good : Bool → Bool := id
    have hterm : ∀ assign : Bool → Bool,
        (∏ m : Unit ⊕ Bool, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then N_bij.eval (fun p => Sum.elim good x (wire (Sum.inl ()) p)) else 0 := by
      intro assign
      rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_bool]
      dsimp only [net]
      rw [singleVertNet_eval, singleVertNet_eval]
      have h0 : (fun p : Fin 1 => Sum.elim assign x (wire (Sum.inr false) p)) 0 = assign false := rfl
      have h1 : (fun p : Fin 1 => Sum.elim assign x (wire (Sum.inr true) p)) 0 = assign true := rfl
      rw [h0, h1]
      by_cases ha : assign = good
      · subst assign; simp [good]; rfl
      · rw [if_neg ha]
        have hne : ¬ (assign false = false ∧ assign true = true) := by
          intro ⟨hf, ht⟩; apply ha; funext b; cases b <;> assumption
        by_cases hf : assign false = false
        · have ht : assign true ≠ true := fun ht => hne ⟨hf, ht⟩
          rw [if_neg ht, zero_mul, mul_zero]
        · rw [if_neg hf, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign, sum_ite_eq_val good _]
    rw [hBijE]
    let y : Fin ((N_src_chk + N_dst_chk) * (w + 1)) → Bool := fun p => Sum.elim good x (wire (Sum.inl ()) p)
    -- Decode src/dst chunk indices `(i, d, c)`
    let srcEquiv : (Fin H_src × Fin D_out) × Fin K_chk ≃ Fin N_src_chk :=
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
    let dstEquiv : (Fin H_dst × Fin D_in) × Fin K_chk ≃ Fin N_dst_chk :=
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
    have hSrcVal : ∀ (i : Fin H_src) (d : Fin D_out) (c : Fin K_chk),
        (srcEquiv ((i, d), c)).1 = (i.1 * D_out + d.1) * K_chk + c.1 := fun i d c => by
      change c.1 + K_chk * (d.1 + D_out * i.1) = (i.1 * D_out + d.1) * K_chk + c.1
      ring
    have hDstVal : ∀ (j : Fin H_dst) (d : Fin D_in) (c : Fin K_chk),
        (dstEquiv ((j, d), c)).1 = (j.1 * D_in + d.1) * K_chk + c.1 := fun j d c => by
      change c.1 + K_chk * (d.1 + D_in * j.1) = (j.1 * D_in + d.1) * K_chk + c.1
      ring
    have hActO : ∀ (i : Fin H_src) (d : Fin D_out) (c : Fin K_chk),
        y ⟨(srcEquiv ((i, d), c)).1 * (w + 1), by
          have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt (srcEquiv ((i, d), c)).2)
          have : ((srcEquiv ((i, d), c)).1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩ = actOut i d := fun i d c => by
      dsimp only [y, wire]
      have hdiv : (srcEquiv ((i, d), c)).1 * (w + 1) / (w + 1) = (srcEquiv ((i, d), c)).1 :=
        Nat.mul_div_cancel _ (Nat.succ_pos w)
      have hmod : (srcEquiv ((i, d), c)).1 * (w + 1) % (w + 1) = 0 := Nat.mul_mod_left _ _
      rw [dif_pos (by rw [hdiv]; exact (srcEquiv ((i, d), c)).2), dif_pos hmod]
      have hp : (srcEquiv ((i, d), c)).1 / K_chk = i.1 * D_out + d.1 := by
        rw [hSrcVal, mul_comm _ K_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
      dsimp only [Sum.elim, actOut]; congr 1
      exact Fin.ext (by dsimp only; rw [hdiv, hp])
    have hActI : ∀ (j : Fin H_dst) (d : Fin D_in) (c : Fin K_chk),
        y ⟨(N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1), by
          have : (N_src_chk + (dstEquiv ((j, d), c)).1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩ = actIn j d := fun j d c => by
      dsimp only [y, wire]
      have hdiv : (N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) / (w + 1) = N_src_chk + (dstEquiv ((j, d), c)).1 :=
        Nat.mul_div_cancel _ (Nat.succ_pos w)
      have hmod : (N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) % (w + 1) = 0 := Nat.mul_mod_left _ _
      rw [dif_neg (by rw [hdiv]; omega), dif_pos hmod]
      have hp : (N_src_chk + (dstEquiv ((j, d), c)).1 - N_src_chk) / K_chk = j.1 * D_in + d.1 := by
        rw [Nat.add_sub_cancel_left, hDstVal, mul_comm _ K_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
      dsimp only [Sum.elim, actIn]; congr 1
      exact Fin.ext (by dsimp only; rw [hdiv, hp])
    have hPayO : ∀ (i : Fin H_src) (d : Fin D_out) (c : Fin K_chk) (b : Fin w),
        y ⟨(srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1, by
          have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt (srcEquiv ((i, d), c)).2)
          have : ((srcEquiv ((i, d), c)).1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩ =
        if hb1 : b.1 < B_e then
          x ⟨(i.1 * D_out + d.1) * recW + 1 + b.1, by
            have h0 : i.1 * D_out + d.1 < H_src * D_out := by
              have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2); rw [Nat.succ_mul] at this; omega
            have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
        else if _hb2 : b.1 < B_e + B_c then Nat.testBit c.1 (b.1 - B_e)
        else if hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgOut i d ⟨c.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false := fun i d c b => by
      dsimp only [y, wire]
      have hrew : (srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1 = (1 + b.1) + (srcEquiv ((i, d), c)).1 * (w + 1) := by omega
      have hdiv : ((srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1) / (w + 1) = (srcEquiv ((i, d), c)).1 := by
        rw [hrew, Nat.add_mul_div_right _ _ (Nat.succ_pos w), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1) % (w + 1) = 1 + b.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hp : (srcEquiv ((i, d), c)).1 / K_chk = i.1 * D_out + d.1 := by
        rw [hSrcVal, mul_comm _ K_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
      have hc : (srcEquiv ((i, d), c)).1 % K_chk = c.1 := by
        rw [hSrcVal, mul_comm _ K_chk, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      rw [dif_pos (by rw [hdiv]; exact (srcEquiv ((i, d), c)).2), dif_neg (by rw [hmod]; omega)]
      by_cases hb1 : b.1 < B_e
      · rw [dif_pos (by rw [hmod]; omega), dif_pos hb1]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hdiv, hp, hmod]; omega)
      · rw [dif_neg (by rw [hmod]; omega), dif_neg hb1]
        by_cases hb2 : b.1 < B_e + B_c
        · rw [dif_pos (by rw [hmod]; omega), dif_pos hb2]
          dsimp only [Sum.elim, good, id]; rw [hdiv, hc, hmod]; congr 1; omega
        · rw [dif_neg (by rw [hmod]; omega), dif_neg hb2]
          have hqeq : ((srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1) / (w + 1) % K_chk * w_chk +
              (((srcEquiv ((i, d), c)).1 * (w + 1) + 1 + b.1) % (w + 1) - 1 - B_e - B_c) =
              c.1 * w_chk + (b.1 - B_e - B_c) := by rw [hdiv, hc, hmod]; congr 1; omega
          by_cases hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg
          · rw [dif_pos (hqeq.symm ▸ hq), dif_pos hq]
            dsimp only [Sum.elim, msgOut]; congr 1; exact Fin.ext (by dsimp only; rw [hqeq, hdiv, hp])
          · rw [dif_neg (hqeq.symm ▸ hq), dif_neg hq]; rfl
    have hPayI : ∀ (j : Fin H_dst) (d : Fin D_in) (c : Fin K_chk) (b : Fin w),
        y ⟨(N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1, by
          have : (N_src_chk + (dstEquiv ((j, d), c)).1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩ =
        if hb1 : b.1 < B_e then
          x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + b.1, by
            have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
              have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2); rw [Nat.succ_mul] at this; omega
            have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
        else if _hb2 : b.1 < B_e + B_c then Nat.testBit c.1 (b.1 - B_e)
        else if hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg then
          msgIn j d ⟨c.1 * w_chk + (b.1 - B_e - B_c), hq⟩
        else false := fun j d c b => by
      dsimp only [y, wire]
      have hrew : (N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1 =
          (1 + b.1) + (N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) := by omega
      have hdiv : ((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) / (w + 1) =
          N_src_chk + (dstEquiv ((j, d), c)).1 := by
        rw [hrew, Nat.add_mul_div_right _ _ (Nat.succ_pos w), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) % (w + 1) = 1 + b.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hp : (N_src_chk + (dstEquiv ((j, d), c)).1 - N_src_chk) / K_chk = j.1 * D_in + d.1 := by
        rw [Nat.add_sub_cancel_left, hDstVal, mul_comm _ K_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
      have hc : (N_src_chk + (dstEquiv ((j, d), c)).1 - N_src_chk) % K_chk = c.1 := by
        rw [Nat.add_sub_cancel_left, hDstVal, mul_comm _ K_chk, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      rw [dif_neg (by rw [hdiv]; omega), dif_neg (by rw [hmod]; omega)]
      by_cases hb1 : b.1 < B_e
      · rw [dif_pos (by rw [hmod]; omega), dif_pos hb1]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hdiv, hp, hmod]; omega)
      · rw [dif_neg (by rw [hmod]; omega), dif_neg hb1]
        by_cases hb2 : b.1 < B_e + B_c
        · rw [dif_pos (by rw [hmod]; omega), dif_pos hb2]
          dsimp only [Sum.elim, good, id]; rw [hdiv, hc, hmod]; congr 1; omega
        · rw [dif_neg (by rw [hmod]; omega), dif_neg hb2]
          have hqeq : (((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) / (w + 1) - N_src_chk) % K_chk * w_chk +
              (((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) % (w + 1) - 1 - B_e - B_c) =
              c.1 * w_chk + (b.1 - B_e - B_c) := by rw [hdiv, hc, hmod]; congr 1; omega
          by_cases hq : c.1 * w_chk + (b.1 - B_e - B_c) < L_msg
          · rw [dif_pos (hqeq.symm ▸ hq), dif_pos hq]
            dsimp only [Sum.elim, msgIn]; congr 1
            have hfin : totSrc + (((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) / (w + 1) - N_src_chk) / K_chk * recW + 1 + B_e +
                ((((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) / (w + 1) - N_src_chk) % K_chk * w_chk +
                (((N_src_chk + (dstEquiv ((j, d), c)).1) * (w + 1) + 1 + b.1) % (w + 1) - 1 - B_e - B_c)) =
                totSrc + (j.1 * D_in + d.1) * recW + 1 + B_e + (c.1 * w_chk + (b.1 - B_e - B_c)) := by
              rw [hqeq, hdiv, hp]
            exact Fin.ext hfin
          · rw [dif_neg (hqeq.symm ▸ hq), dif_neg hq]; rfl
    have hIff := fixedEdgeRoute_iff H_src H_dst D_out D_in L_msg w_chk B_e B_c K_chk
      hw hKpos hKmul hBc actOut
      (fun i d b => x ⟨(i.1 * D_out + d.1) * recW + 1 + b.1, by
        have h0 : i.1 * D_out + d.1 < H_src * D_out := by
          have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2); rw [Nat.succ_mul] at this; omega
        have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩)
      msgOut actIn
      (fun j d b => x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + b.1, by
        have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
          have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2); rw [Nat.succ_mul] at this; omega
        have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩)
      msgIn hOutInj hInInj y srcEquiv dstEquiv
      (fun i d c _ => hActO i d c) (fun j d c _ => hActI j d c)
      (fun i d c b _ => hPayO i d c b) (fun j d c b _ => hPayI j d c b)
    dsimp only [y] at hIff
    dsimp only
    by_cases hC : (∀ i d, actOut i d = true →
          ∃ j d', actIn j d' = true ∧ eidIn j d' = eidOut i d ∧ msgIn j d' = msgOut i d) ∧
        (∀ j d', actIn j d' = true →
          ∃ i d, actOut i d = true ∧ eidOut i d = eidIn j d' ∧ msgOut i d = msgIn j d')
    · rw [if_pos (hIff.mpr hC), if_pos hC]; simp
    · rw [if_neg (fun h => hC (hIff.mp h)), if_neg hC]; simp
  · -- Size bound
    have hModSum : (∑ m : Unit ⊕ Bool, 3 * (net m).size) = 3 * N_bij.size + 12 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool]
      dsimp only [net, arity]; rw [singleVertNet_size, singleVertNet_size]
    have hN_nat : N.size ≤ 3 * N_bij.size + 14 + totIn := by
      rw [hModSum, Fintype.card_bool] at hNS; omega
    have hN_R : (N.size : ℝ) ≤ 3 * (N_bij.size : ℝ) + ((14 + totIn : ℕ) : ℝ) := by
      have h1 : (N.size : ℝ) ≤ ((3 * N_bij.size + (14 + totIn) : ℕ) : ℝ) := by exact_mod_cast (by omega : N.size ≤ 3 * N_bij.size + (14 + totIn))
      push_cast at h1 ⊢; exact h1
    have hTot : 14 + totIn ≤ 60 * ((H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) + 1) := by
      have h1 : totIn = (H_src * D_out + H_dst * D_in) * recW := by dsimp only [totIn, totSrc, totDst]; ring
      have h2 : (H_src * D_out + H_dst * D_in) * recW ≤
          (H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    have hTotR : ((14 + totIn : ℕ) : ℝ) ≤
        (60 : ℝ) * (((H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hTot
    have hRtR : 3 * (N_bij.size : ℝ) ≤
        (60 : ℝ) * (C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
      have h1 : 3 * (N_bij.size : ℝ) ≤ 3 * (C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) :=
        mul_le_mul_of_nonneg_left hBijS (by norm_num)
      have hnon : (0 : ℝ) ≤ C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCrt) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    linarith

end SimpleOmega94.BatchedVerify

open SimpleOmega94

theorem solution :
    ∃ C_bv : ℕ, 1 ≤ C_bv ∧
      -- =======================================================================
      -- PART 1: Universal batched table compiler (`batchTableNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (M u : ℕ) (f : (Fin u → Bool) → K),
              (∃ z₀ : Fin u → Bool, f z₀ = 1) →
              ∃ N : TensorNet K (M * u),
                (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                (∀ x : Fin (M * u) → Bool,
                  N.eval x =
                    ∏ i : Fin M,
                      f fun b : Fin u =>
                        x ⟨i.1 * u + b.1, by
                          have h1 : (i.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt i.2)
                          rw [Nat.add_mul, one_mul] at h1; omega⟩) ∧
                (N.size : ℝ) ≤
                  (C_bv : ℝ) * C_lk * ((M + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) +
                  (C_bv : ℝ) * ((M * u + 2 ^ u * u + 1 : ℕ) : ℝ)) ∧
      -- =======================================================================
      -- PART 2: Dynamic `μ`-stage XOR-shift butterfly (`xorButterflyNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (μ W : ℕ),
        let totIn : ℕ := μ + 2 ^ μ * W + 2 ^ μ * W
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
          (∀ x : Fin totIn → Bool,
            let τ : Fin μ → Bool := fun j => x ⟨j.1, by dsimp only [totIn]; omega⟩
            let arrIn (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
              x ⟨μ + i.1 * W + b.1, by
                have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
            let arrOut (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
              x ⟨μ + 2 ^ μ * W + i.1 * W + b.1, by
                have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
            let xorIdx (i : Fin (2 ^ μ)) : Fin (2 ^ μ) :=
              ⟨i.1 ^^^ (bitsToNat τ % 2 ^ μ),
                Nat.xor_lt_two_pow i.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
            N.eval x =
              if ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
              then 1 else 0) ∧
          N.size ≤ C_bv * (2 ^ μ * (μ + 1) * W + μ + 1)) ∧
      -- =======================================================================
      -- PART 3: Fixed-length dynamic inter-position router (`fixedEdgeRouteNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (H_src H_dst D_out D_in L_msg w_chk B_e B_c : ℕ),
          1 ≤ w_chk →
          let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
          K_chk ≤ 2 ^ B_c →
          let N_src_chk : ℕ := H_src * D_out * K_chk
          let N_dst_chk : ℕ := H_dst * D_in * K_chk
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + B_c + w_chk + 1 →
          let recW : ℕ := 1 + B_e + L_msg
          let totSrc : ℕ := H_src * D_out * recW
          let totDst : ℕ := H_dst * D_in * recW
          let totIn : ℕ := totSrc + totDst
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let actOut (i : Fin H_src) (d : Fin D_out) : Bool :=
                x ⟨(i.1 * D_out + d.1) * recW, by
                  have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                    have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let eidOut (i : Fin H_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨(i.1 * D_out + d.1) * recW + 1 + b.1, by
                    have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                      have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                      rw [Nat.succ_mul] at this; omega
                    have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                      Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let msgOut (i : Fin H_src) (d : Fin D_out) (q : Fin L_msg) : Bool :=
                x ⟨(i.1 * D_out + d.1) * recW + 1 + B_e + q.1, by
                  have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                    have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let actIn (j : Fin H_dst) (d : Fin D_in) : Bool :=
                x ⟨totSrc + (j.1 * D_in + d.1) * recW, by
                  have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                    have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              let eidIn (j : Fin H_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + b.1, by
                    have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                      have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                      rw [Nat.succ_mul] at this; omega
                    have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                      Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              let msgIn (j : Fin H_dst) (d : Fin D_in) (q : Fin L_msg) : Bool :=
                x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + B_e + q.1, by
                  have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                    have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              (∀ i₁ d₁ i₂ d₂, actOut i₁ d₁ = true → actOut i₂ d₂ = true →
                eidOut i₁ d₁ = eidOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
              (∀ j₁ d₁ j₂ d₂, actIn j₁ d₁ = true → actIn j₂ d₂ = true →
                eidIn j₁ d₁ = eidIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) →
              N.eval x =
                if (∀ i d, actOut i d = true →
                      ∃ j d', actIn j d' = true ∧ eidIn j d' = eidOut i d ∧ msgIn j d' = msgOut i d) ∧
                   (∀ j d', actIn j d' = true →
                      ∃ i d, actOut i d = true ∧ eidOut i d = eidIn j d' ∧ msgOut i d = msgIn j d')
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_bv : ℝ) *
                ((((H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) +
                  C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) := by
  refine ⟨60, by omega, ?_, ?_, ?_⟩
  · intro k _ hWide
    exact BatchedVerify.batchTable_exists k hWide
  · intro K _ μ W
    exact BatchedVerify.xorButterfly_exists μ W
  · intro K _ a C_rt ζ ha hCrt hζ hBij H_src H_dst D_out D_in L_msg w_chk B_e B_c hw K_chk hBc N_src_chk N_dst_chk M_st h_st hWide
    exact BatchedVerify.fixedEdgeRoute_exists a C_rt ζ ha hCrt hζ hBij
      H_src H_dst D_out D_in L_msg w_chk B_e B_c hw hBc hWide
