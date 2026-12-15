-- Prove2me | solution 1 for SimpleOmega94.compression_step2_slot_assemble
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:11:49.146126+00:00
-- url     : https://prove2.me/submissions/0ca0abda-8eeb-4627-8be5-881c9c5d4cd0

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_48.hex_db.Thm_SimpleOmega94_compression_batcher
import Theorems.hex_9e.hex_9b.Thm_SimpleOmega94_compression_stream_pack
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.Step2SlotAssemble

/-! ## Section 1: Basic Helpers (Bits, Prefix Sums, Sorted Unique Arrays, Modular Compilers) -/

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type*} [Fintype ι]
    (f : ι → K) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
    have h0 : f i = 0 := (hf i).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

private lemma sum_ite_eq_val {K : Type} [Field K] {ι : Type*} {inst : Fintype ι}
    (a : ι) {dec : ∀ x : ι, Decidable (x = a)} (c : K) :
    (@Finset.sum ι K _ (@Finset.univ ι inst) (fun x : ι => @ite K (x = a) (dec x) c 0)) = c := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _ : Fin 1, Fin d =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hvp ⊢
      exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq hvp)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ y => f y

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  have : (∑ _assign : Fin 0 → Bool, ∏ _v : Fin 1, f x) = f x := by simp
  exact this

private lemma singleVertNet_triv {K : Type} [Field K] (d : ℕ) (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent :=
  fun _ => hd

private lemma exists_trivalent_ctrl {K : Type} [Field K] :
    ∀ (m : ℕ) (g : (Fin m → Bool) → K),
      ∃ N : TensorNet K (m + 1), N.isTrivalent ∧
        ∀ (x : Fin (m + 1) → Bool), N.eval x = if x 0 = true then g (fun i => x i.succ) else 1 := by
  intro m
  induction m with
  | zero =>
    intro g
    refine ⟨singleVertNet 1 (fun z => if z 0 = true then g Fin.elim0 else 1),
      singleVertNet_triv 1 (by omega) _, fun x => ?_⟩
    rw [singleVertNet_eval]
    split_ifs <;> congr 1; funext i; exact i.elim0
  | succ m ih =>
    intro g
    obtain ⟨N0, hT0, hE0⟩ := ih (fun y => g (Fin.cons false y))
    obtain ⟨N1, hT1, hE1⟩ := ih (fun y => g (Fin.cons true y))
    let gate0 : TensorNet K 3 :=
      singleVertNet 3 (fun z => if z 2 = (z 0 && !z 1) then 1 else 0)
    let gate1 : TensorNet K 3 :=
      singleVertNet 3 (fun z => if z 2 = (z 0 && z 1) then 1 else 0)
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
      | ⟨0, _⟩ => fun p => if hp : p.1 = 0 then Sum.inl false else Sum.inr ⟨p.1 + 1, by have hp2 := p.2; dsimp only [arity] at hp2; omega⟩
      | ⟨1, _⟩ => fun p => if hp : p.1 = 0 then Sum.inl true else Sum.inr ⟨p.1 + 1, by have hp2 := p.2; dsimp only [arity] at hp2; omega⟩
      | ⟨2, _⟩ => fun p => match p with
          | ⟨0, _⟩ => Sum.inr 0
          | ⟨1, _⟩ => Sum.inr 1
          | ⟨2, _⟩ => Sum.inl false
      | ⟨3, _⟩ => fun p => match p with
          | ⟨0, _⟩ => Sum.inr 0
          | ⟨1, _⟩ => Sum.inr 1
          | ⟨2, _⟩ => Sum.inl true
    obtain ⟨N, hDeg, hEval, _⟩ := SimpleOmega94.compression_prep.2.2.1 K (m + 2) 0 Fin.elim0 (fun r => r.elim0)
      Bool (Fin 4) (fun _ => none) arity nets hTrivs wire
    refine ⟨N, fun v => (hDeg v).resolve_right (fun ⟨r, _⟩ => r.elim0), fun x => ?_⟩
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
    rw [Finset.sum_congr rfl fun assign _ => by exact hterm assign]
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
    obtain ⟨N, hDeg, hEval, _⟩ := SimpleOmega94.compression_prep.2.2.1 K n 0 Fin.elim0 (fun r => r.elim0)
      Unit (Fin 2) (fun _ => none) arity nets
      (fun i => match i with | ⟨0, _⟩ => hT0 | ⟨1, _⟩ => singleVertNet_triv 1 (by omega) _) wire
    refine ⟨N, fun v => (hDeg v).resolve_right (fun ⟨r, _⟩ => r.elim0), funext fun x => ?_⟩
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
    rw [Finset.sum_congr rfl fun assign _ => by exact hterm assign]
    exact sum_ite_eq_val good (f x)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (show { k : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧
      N.eval = f ∧ N.size = k }.Nonempty from by
    obtain ⟨N, hT, hE⟩ := hne; exact ⟨N.size, N, hT, hE, rfl⟩)
  exact ⟨N, hN.1, fun x => congrFun hN.2.1 x, by rw [hN.2.2]; exact h⟩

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


private lemma bitsToNat_lt {B : ℕ} (b : Fin B → Bool) : bitsToNat b < 2 ^ B := by
  induction B with
  | zero => unfold bitsToNat; simp
  | succ B ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have h1 : bitsToNat (fun i : Fin B => b i.castSucc) < 2 ^ B := ih _
    unfold bitsToNat at h1
    have h2 : (if b (Fin.last B) = true then 2 ^ (Fin.last B).1 else 0) ≤ 2 ^ B := by
      split_ifs <;> simp
    dsimp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
    rw [pow_succ]; omega

private def natToBits (B n : ℕ) : Fin B → Bool := fun i => Nat.testBit n i.1

private lemma bitsToNat_natToBits (B n : ℕ) (hn : n < 2 ^ B) :
    bitsToNat (natToBits B n) = n := by
  induction B generalizing n with
  | zero => unfold bitsToNat; simp at hn ⊢; omega
  | succ B ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ x : Fin B, if Nat.testBit n x.castSucc.1 = true then 2 ^ x.castSucc.1 else 0) =
        n % 2 ^ B := by
      have h1 := ih (n % 2 ^ B) (Nat.mod_lt _ (Nat.two_pow_pos B))
      unfold bitsToNat natToBits at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Nat.testBit_mod_two_pow, x.2]
    have hhi : Nat.testBit n B = decide (2 ^ B ≤ n) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hq : n / 2 ^ B < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]; rw [pow_succ] at hn; omega
      by_cases hge : 2 ^ B ≤ n
      · have hq1 : n / 2 ^ B = 1 := by
          have : 1 ≤ n / 2 ^ B := (Nat.le_div_iff_mul_le (Nat.two_pow_pos B)).mpr (by omega)
          omega
        simp [hge, hq1]
      · have hq0 : n / 2 ^ B = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, hq0]
    dsimp only [Fin.val_castSucc, Fin.val_last] at hlow ⊢
    rw [hlow]; simp only [hhi]
    by_cases hge : 2 ^ B ≤ n
    · rw [if_pos (by simp [hge])]
      have hmod : n % 2 ^ B = n - 2 ^ B := by
        have hq1 : n / 2 ^ B = 1 := by
          have hq : n / 2 ^ B < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]; rw [pow_succ] at hn; omega
          have : 1 ≤ n / 2 ^ B := (Nat.le_div_iff_mul_le (Nat.two_pow_pos B)).mpr (by omega)
          omega
        have := Nat.div_add_mod n (2 ^ B); rw [hq1] at this; omega
      omega
    · rw [if_neg (by simp [hge]), Nat.mod_eq_of_lt (by omega)]; omega

private lemma natToBits_bitsToNat (B : ℕ) (b : Fin B → Bool) :
    natToBits B (bitsToNat b) = b := by
  induction B with
  | zero => funext i; exact i.elim0
  | succ B ih =>
    have hval : bitsToNat b =
        bitsToNat (fun i : Fin B => b i.castSucc) + if b (Fin.last B) then 2 ^ B else 0 := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlow_lt : bitsToNat (fun i : Fin B => b i.castSucc) < 2 ^ B := bitsToNat_lt _
    funext ⟨i, hi⟩
    unfold natToBits
    by_cases hlt : i < B
    · have hmod : (bitsToNat b) % 2 ^ B = bitsToNat (fun j : Fin B => b j.castSucc) := by
        rw [hval]; split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlow_lt]
        · rw [Nat.add_zero, Nat.mod_eq_of_lt hlow_lt]
      have htb : Nat.testBit (bitsToNat b) i = Nat.testBit ((bitsToNat b) % 2 ^ B) i := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt]
      rw [htb, hmod]
      have := congrFun (ih (fun j : Fin B => b j.castSucc)) ⟨i, hlt⟩
      simpa [natToBits] using this
    · have heq : i = B := by omega
      have hbi : b ⟨i, hi⟩ = b (Fin.last B) := congrArg b (Fin.ext heq)
      dsimp only
      rw [hbi, heq, Nat.testBit, Nat.shiftRight_eq_div_pow, hval]
      cases hb : b (Fin.last B)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlow_lt]; rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hlow_lt]; rfl

private lemma bitsToNat_inj {B : ℕ} {a b : Fin B → Bool} (h : bitsToNat a = bitsToNat b) :
    a = b := by
  have h1 := congrArg (natToBits B) h
  rwa [natToBits_bitsToNat, natToBits_bitsToNat] at h1

private lemma bitsToNat_zero {B : ℕ} : bitsToNat (fun _ : Fin B => false) = 0 := by
  unfold bitsToNat; simp

private lemma bitsToNat_ext_zero {B B' : ℕ} (hBB' : B ≤ B') (b : Fin B → Bool) :
    bitsToNat (fun q : Fin B' => if hq : q.1 < B then b ⟨q.1, hq⟩ else false) =
      bitsToNat b := by
  unfold bitsToNat
  have hsplit : (∑ q : Fin B', if (if hq : q.1 < B then b ⟨q.1, hq⟩ else false) = true then 2 ^ q.1 else 0) =
      (∑ q ∈ Finset.univ.filter (fun q : Fin B' => q.1 < B),
        if (if hq : q.1 < B then b ⟨q.1, hq⟩ else false) = true then 2 ^ q.1 else 0) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin B' => ¬ (q.1 < B)),
        if (if hq : q.1 < B then b ⟨q.1, hq⟩ else false) = true then 2 ^ q.1 else 0) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhi : (∑ q ∈ Finset.univ.filter (fun q : Fin B' => ¬ (q.1 < B)),
      if (if hq : q.1 < B then b ⟨q.1, hq⟩ else false) = true then 2 ^ q.1 else 0) = 0 :=
    Finset.sum_eq_zero fun q hq => by
      have hnot : ¬ (q.1 < B) := (Finset.mem_filter.mp hq).2
      simp [hnot]
  rw [hhi, add_zero]
  refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r _; exact ⟨⟨r.1, lt_of_lt_of_le r.2 hBB'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩
  · intro q hq; have hlt : q.1 < B := (Finset.mem_filter.mp hq).2; simp [hlt]

private lemma bitsToNat_append {A B : ℕ} (a : Fin A → Bool) (b : Fin B → Bool) :
    bitsToNat (fun q : Fin (A + B) => if hq : q.1 < A then a ⟨q.1, hq⟩ else b ⟨q.1 - A, by omega⟩) =
      bitsToNat a + 2 ^ A * bitsToNat b := by
  unfold bitsToNat
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (A + B)))
    (fun q => q.1 < A)
    (fun q => if (if hq : q.1 < A then a ⟨q.1, hq⟩ else b ⟨q.1 - A, by omega⟩) = true then 2 ^ q.1 else 0)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r _; exact ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩
    · intro q hq; have hlt : q.1 < A := (Finset.mem_filter.mp hq).2; simp [hlt]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun q hq => ⟨q.1 - A, by have := (Finset.mem_filter.mp hq).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro q₁ hq₁ q₂ hq₂ h
      have h1 := (Finset.mem_filter.mp hq₁).2; have h2 := (Finset.mem_filter.mp hq₂).2
      have hv := congrArg Fin.val h; exact Fin.ext (by dsimp only at hv; omega)
    · intro r _
      exact ⟨⟨A + r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro q hq
      have hnot : ¬ (q.1 < A) := (Finset.mem_filter.mp hq).2
      simp only [hnot, ↓reduceDIte]
      split_ifs
      · rw [← pow_add]; congr 1; omega
      · simp

private lemma le_pow_clog (n : ℕ) : n ≤ 2 ^ max 1 (Nat.clog 2 n) :=
  le_trans (Nat.le_pow_clog (by omega) n)
    (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))

private lemma clog_mono {a b : ℕ} (h : a ≤ b) : max 1 (Nat.clog 2 a) ≤ max 1 (Nat.clog 2 b) :=
  max_le_max_left 1 (Nat.clog_mono_right 2 h)

private lemma prefSum_add_le {R : ℕ} (len : Fin R → ℕ) (r : Fin R) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r ≤
      ∑ r' : Fin R, len r' := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin R))
    (fun r' => r'.1 < r.1) len).symm
  have hge : len r ≤ ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => ¬ (r'.1 < r.1)), len r' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.lt_irrefl _⟩)
  omega

private lemma prefSum_lt_of_lt {R : ℕ} (len : Fin R → ℕ) {r₁ r₂ : Fin R} (hlt : r₁.1 < r₂.1) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') + len r₁ ≤
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r' := by
  let S₁ := Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1)
  let S₂ := Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1)
  have hsub : insert r₁ S₁ ⊆ S₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hx ⊢
    rcases hx with rfl | hx <;> omega
  have hnotmem : r₁ ∉ S₁ := by simp [S₁]
  calc (∑ r' ∈ S₁, len r') + len r₁
      = ∑ r' ∈ insert r₁ S₁, len r' := by rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ ∑ r' ∈ S₂, len r' := Finset.sum_le_sum_of_subset hsub

private lemma prefSum_run_unique {R : ℕ} (len : Fin R → ℕ) {pos : ℕ}
    {r₁ r₂ : Fin R}
    (h1a : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') ≤ pos)
    (h1b : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') + len r₁)
    (h2a : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r') ≤ pos)
    (h2b : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r') + len r₂) :
    r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have := prefSum_lt_of_lt len hlt; omega
  · have := prefSum_lt_of_lt len hgt; omega

private lemma prefSum_exists_run {R : ℕ} (len : Fin R → ℕ) {pos : ℕ}
    (hpos : pos < ∑ r : Fin R, len r) :
    ∃ r : Fin R,
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') ≤ pos ∧
      pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r := by
  have hne : (Finset.univ.filter fun r : Fin R =>
      pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k : ℕ, k ≤ R →
        (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k), len r') ≤ pos := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        let rk : Fin R := ⟨k, by omega⟩
        have hstep : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k + 1), len r') =
            (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k), len r') + len rk := by
          have heq : Finset.univ.filter (fun r' : Fin R => r'.1 < k + 1) =
              insert rk (Finset.univ.filter (fun r' : Fin R => r'.1 < k)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, rk]; omega
          rw [heq, Finset.sum_insert (by simp [rk]), add_comm]
        rw [hstep]
        have hnot : rk ∉ Finset.univ.filter (fun r : Fin R =>
            pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r) := by
          rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, rk] at hnot
        exact hnot
    have hR := hall R le_rfl
    have hfull : Finset.univ.filter (fun r' : Fin R => r'.1 < R) = Finset.univ := by ext x; simp
    rw [hfull] at hR; omega
  let S := Finset.univ.filter fun r : Fin R =>
    pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r
  let r₀ := S.min' hne
  have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hne
  have hr₀_lt : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1), len r') + len r₀ :=
    (Finset.mem_filter.mp hr₀_mem).2
  refine ⟨r₀, ?_, hr₀_lt⟩
  by_cases hz : r₀.1 = 0
  · have hem : Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1) = ∅ := by ext x; simp [hz]
    rw [hem]; simp
  · let rPrev : Fin R := ⟨r₀.1 - 1, by omega⟩
    have hnot : rPrev ∉ S := fun hm => by
      have hle := Finset.min'_le S rPrev hm
      exact absurd hle (not_le.mpr (show rPrev.1 < r₀.1 from by dsimp only [rPrev]; omega))
    have hle : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < rPrev.1), len r') + len rPrev ≤ pos := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have heq : Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1) =
        insert rPrev (Finset.univ.filter (fun r' : Fin R => r'.1 < rPrev.1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rPrev]; omega
    rw [heq, Finset.sum_insert (by simp [rPrev]), add_comm]; exact hle

/-- Given any finite set `A ⊆ α` with an injective key `key : α → ℕ` and payload `val : α → Bool`
of cardinality `|A| ≤ cap`, there is a UNIQUE prefix-active, strictly key-increasing,
inactive-zero-pinned representation `(actRec, keyRec, bitRec)` on `Fin cap`. -/
private lemma sorted_prefix_unique {α : Type*} [Fintype α] (cap : ℕ)
    (srcAct : α → Bool) (srcKey : α → ℕ) (srcBit : α → Bool)
    (hCard : (Finset.univ.filter fun s : α => srcAct s = true).card ≤ cap)
    (hInj : ∀ s₁ s₂ : α, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) :
    ∃! out : (Fin cap → Bool) × (Fin cap → ℕ) × (Fin cap → Bool),
      (∀ i : Fin cap, out.1 i = false → out.2.1 i = 0 ∧ out.2.2 i = false) ∧
      (∀ (i : Fin cap) (hi : i.1 + 1 < cap), out.1 ⟨i.1 + 1, hi⟩ = true →
        out.1 i = true ∧ out.2.1 i < out.2.1 ⟨i.1 + 1, hi⟩) ∧
      (∀ s : α, srcAct s = true →
        ∃ i : Fin cap, out.1 i = true ∧ out.2.1 i = srcKey s ∧ out.2.2 i = srcBit s) ∧
      (∀ i : Fin cap, out.1 i = true →
        ∃ s : α, srcAct s = true ∧ srcKey s = out.2.1 i ∧ srcBit s = out.2.2 i) := by
  let S : Finset α := Finset.univ.filter fun s : α => srcAct s = true
  let Kset : Finset ℕ := S.image srcKey
  have hKcard : Kset.card = S.card :=
    Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hk =>
      hInj s₁ s₂ (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2 hk
  let ord : Fin Kset.card ≃o Kset := Kset.orderIsoOfFin rfl
  let act0 (i : Fin cap) : Bool := decide (i.1 < Kset.card)
  let key0 (i : Fin cap) : ℕ := if h : i.1 < Kset.card then (ord ⟨i.1, h⟩).1 else 0
  let bit0 (i : Fin cap) : Bool :=
    if h : i.1 < Kset.card then
      let hm : (ord ⟨i.1, h⟩).1 ∈ Kset := (ord ⟨i.1, h⟩).2
      srcBit (Classical.choose (Finset.mem_image.mp hm))
    else false
  have hValid0 :
      (∀ i : Fin cap, act0 i = false → key0 i = 0 ∧ bit0 i = false) ∧
      (∀ (i : Fin cap) (hi : i.1 + 1 < cap), act0 ⟨i.1 + 1, hi⟩ = true →
        act0 i = true ∧ key0 i < key0 ⟨i.1 + 1, hi⟩) ∧
      (∀ s : α, srcAct s = true →
        ∃ i : Fin cap, act0 i = true ∧ key0 i = srcKey s ∧ bit0 i = srcBit s) ∧
      (∀ i : Fin cap, act0 i = true →
        ∃ s : α, srcAct s = true ∧ srcKey s = key0 i ∧ srcBit s = bit0 i) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hf
      have hnot : ¬ (i.1 < Kset.card) := by
        dsimp only [act0] at hf; exact of_decide_eq_false hf
      dsimp only [key0, bit0]; rw [dif_neg hnot, dif_neg hnot]; exact ⟨rfl, rfl⟩
    · intro i hi ht
      have hlt2 : i.1 + 1 < Kset.card := by
        dsimp only [act0] at ht; exact of_decide_eq_true ht
      have hlt1 : i.1 < Kset.card := by omega
      refine ⟨by dsimp only [act0]; simp [hlt1], ?_⟩
      dsimp only [key0]; rw [dif_pos hlt1, dif_pos hlt2]
      exact ord.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · intro s hs
      have hms : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      have hmk : srcKey s ∈ Kset := Finset.mem_image_of_mem srcKey hms
      let idx := ord.symm ⟨srcKey s, hmk⟩
      have hidx_lt : idx.1 < cap := by have := idx.2; dsimp only [S] at hKcard; omega
      refine ⟨⟨idx.1, hidx_lt⟩, by dsimp only [act0]; simp [idx.2], ?_, ?_⟩
      · dsimp only [key0]; rw [dif_pos idx.2]
        have heq : (⟨idx.1, idx.2⟩ : Fin Kset.card) = idx := Fin.ext rfl
        rw [heq]; exact congrArg Subtype.val (ord.apply_symm_apply ⟨srcKey s, hmk⟩)
      · dsimp only [bit0]; rw [dif_pos idx.2]
        have hsp := Classical.choose_spec (Finset.mem_image.mp (ord ⟨idx.1, idx.2⟩).2)
        have hkeyEq : (ord ⟨idx.1, idx.2⟩).1 = srcKey s := by
          have heq : (⟨idx.1, idx.2⟩ : Fin Kset.card) = idx := Fin.ext rfl
          rw [heq]; exact congrArg Subtype.val (ord.apply_symm_apply ⟨srcKey s, hmk⟩)
        have hseq : Classical.choose (Finset.mem_image.mp (ord ⟨idx.1, idx.2⟩).2) = s :=
          hInj _ s (Finset.mem_filter.mp hsp.1).2 hs (hsp.2.trans hkeyEq)
        rw [hseq]
    · intro i hi
      have hlt : i.1 < Kset.card := by dsimp only [act0] at hi; exact of_decide_eq_true hi
      have hsp := Classical.choose_spec (Finset.mem_image.mp (ord ⟨i.1, hlt⟩).2)
      refine ⟨Classical.choose (Finset.mem_image.mp (ord ⟨i.1, hlt⟩).2),
        (Finset.mem_filter.mp hsp.1).2, ?_, ?_⟩
      · dsimp only [key0]; rw [dif_pos hlt]; exact hsp.2
      · dsimp only [bit0]; rw [dif_pos hlt]
  refine ⟨(act0, key0, bit0), hValid0, ?_⟩
  rintro ⟨act, key, bit⟩ ⟨hPin, hMono, hAB, hBA⟩
  -- First show `act` is prefix-active and strictly increasing on active indices
  have hPrefix : ∀ i j : Fin cap, i.1 ≤ j.1 → act j = true → act i = true := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero => have : i = j := Fin.ext (by omega); rwa [this]
    | succ d ih =>
      have hlt : i.1 + d + 1 < cap := by omega
      have hjEq : j = ⟨i.1 + d + 1, hlt⟩ := Fin.ext (by omega)
      rw [hjEq] at hj
      exact ih ⟨i.1 + d, by omega⟩ (by dsimp only; omega) (hMono ⟨i.1 + d, by omega⟩ hlt hj).1 rfl
  have hStrict : ∀ i j : Fin cap, i.1 < j.1 → act j = true → key i < key j := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    induction d generalizing j with
    | zero =>
      have hlt : i.1 + 1 < cap := by omega
      have hjEq : j = ⟨i.1 + 1, hlt⟩ := Fin.ext (by omega)
      rw [hjEq] at hj ⊢
      exact (hMono i hlt hj).2
    | succ d ih =>
      have hlt : i.1 + 1 + d + 1 < cap := by omega
      have hjEq : j = ⟨i.1 + 1 + d + 1, hlt⟩ := Fin.ext (by omega)
      rw [hjEq] at hj ⊢
      have hstep := hMono ⟨i.1 + 1 + d, by omega⟩ hlt hj
      have hprev := ih ⟨i.1 + 1 + d, by omega⟩ (by dsimp only; omega) hstep.1 rfl
      exact lt_trans hprev hstep.2
  have hActImg : (Finset.univ.filter fun i : Fin cap => act i = true).image key = Kset := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Kset, S]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨s, hs, hsk, _⟩ := hBA i hi
      exact ⟨s, hs, hsk⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, hi, hki, _⟩ := hAB s hs
      exact ⟨i, hi, hki⟩
  have hKeyInj : ∀ i₁ i₂ : Fin cap, act i₁ = true → act i₂ = true → key i₁ = key i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 hkeq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact absurd hkeq (ne_of_lt (hStrict i₁ i₂ hlt h2))
    · exact absurd hkeq (ne_of_gt (hStrict i₂ i₁ hgt h1))
  have hActCard : (Finset.univ.filter fun i : Fin cap => act i = true).card = Kset.card := by
    rw [← hActImg]
    exact (Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hk =>
      hKeyInj i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 hk).symm
  have hActEq : act = act0 := by
    funext i
    dsimp only [act0]
    by_cases ha : act i = true
    · rw [ha]; symm; rw [decide_eq_true_iff]
      have hsub : Finset.univ.filter (fun j : Fin cap => j.1 ≤ i.1) ⊆
          Finset.univ.filter (fun j : Fin cap => act j = true) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPrefix j i (Finset.mem_filter.mp hj).2 ha⟩
      have hle := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter fun j : Fin cap => j.1 ≤ i.1).card = i.1 + 1 := by
        have heq : (Finset.univ.filter fun j : Fin cap => j.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j.1, by omega, Fin.ext rfl⟩
          · rintro ⟨x, hx, rfl⟩; dsimp only; omega
        rw [heq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
    · have hf : act i = false := Bool.eq_false_iff.mpr ha
      rw [hf]; symm; rw [decide_eq_false_iff_not]; intro hlt
      have hsub : Finset.univ.filter (fun j : Fin cap => act j = true) ⊆
          Finset.univ.filter (fun j : Fin cap => j.1 < i.1) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hge
        exact ha (hPrefix i j (by omega) (Finset.mem_filter.mp hj).2)
      have hle := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun j : Fin cap => j.1 < i.1).card = i.1 := by
        have heq : (Finset.univ.filter fun j : Fin cap => j.1 < i.1) =
            (Finset.range i.1).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j.1, hj, Fin.ext rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact hx
        rw [heq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
  have hKeyEq : key = key0 := by
    have hKcLe : Kset.card ≤ cap := by dsimp only [S] at hKcard; omega
    let f : Fin Kset.card → Kset := fun idx =>
      ⟨key ⟨idx.1, by have := idx.2; omega⟩, by
        have hmem : key ⟨idx.1, by have := idx.2; omega⟩ ∈ Finset.image key (Finset.univ.filter fun i => act i = true) :=
          Finset.mem_image.mpr ⟨⟨idx.1, by have := idx.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have ha := congrFun hActEq ⟨idx.1, by have := idx.2; omega⟩
              rw [ha]; dsimp only [act0]; simp [idx.2]⟩, rfl⟩
        rwa [hActImg] at hmem⟩
    have hfStrict : StrictMono f := fun idx₁ idx₂ hlt =>
      hStrict ⟨idx₁.1, by have := idx₁.2; omega⟩ ⟨idx₂.1, by have := idx₂.2; omega⟩ hlt
        (by have ha : act ⟨idx₂.1, by have := idx₂.2; omega⟩ = act0 ⟨idx₂.1, by have := idx₂.2; omega⟩ :=
              congrFun hActEq _
            rw [ha]; dsimp only [act0]; simp [idx₂.2])
    have hfBij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfStrict.injective, by simp⟩
    let iso : Fin Kset.card ≃o Kset := StrictMono.orderIsoOfSurjective f hfStrict hfBij.2
    have hiso : iso = ord := Subsingleton.elim iso ord
    funext i
    by_cases hlt : i.1 < Kset.card
    · dsimp only [key0]; rw [dif_pos hlt]
      have h1 : f ⟨i.1, hlt⟩ = ord ⟨i.1, hlt⟩ := by
        rw [← hiso]; rfl
      exact congrArg Subtype.val h1
    · have hf : act i = false := by rw [hActEq]; dsimp only [act0]; simp [hlt]
      dsimp only [key0]; rw [dif_neg hlt]; exact (hPin i hf).1
  have hBitEq : bit = bit0 := by
    funext i
    by_cases hlt : i.1 < Kset.card
    · have ha : act i = true := by rw [hActEq]; dsimp only [act0]; simp [hlt]
      have ha0 : act0 i = true := by dsimp only [act0]; simp [hlt]
      obtain ⟨s1, hs1, hk1, hb1⟩ := hBA i ha
      obtain ⟨s2, hs2, hk2, hb2⟩ := hValid0.2.2.2 i ha0
      dsimp only at hk1 hb1
      have hseq : s1 = s2 := hInj s1 s2 hs1 hs2 (by rw [hk1, hk2, hKeyEq])
      rw [← hb1, hseq, hb2]
    · have hf : act i = false := by rw [hActEq]; dsimp only [act0]; simp [hlt]
      dsimp only [bit0]; rw [dif_neg hlt]; exact (hPin i hf).2
  exact Prod.ext hActEq (Prod.ext hKeyEq hBitEq)

/-! ## Section 2: Part 1 — Single-Slot Port-Record Assembly (`slotPortAssembleFun`) -/

private lemma slotPortAssemble_unique (T_cells W_hdr R_out R_in cap B_v _B_p : ℕ)
    (actC : Fin T_cells → Bool) (hdrBit : Fin T_cells → Fin W_hdr → Bool)
    (extLen : Fin T_cells → ℕ) (valExt : Fin cap → Bool)
    (outLen outCell outBase : Fin R_out → ℕ) (valOut : Fin cap → Bool)
    (inLen inCell inBase : Fin R_in → ℕ) (valIn : Fin cap → Bool)
    (hExtCap : (∑ c : Fin T_cells, extLen c) ≤ cap)
    (hOutCap : (∑ r : Fin R_out, outLen r) ≤ cap)
    (hInCap : (∑ r : Fin R_in, inLen r) ≤ cap)
    (hTotCap : (Finset.univ.filter fun c : Fin T_cells => actC c = true).card * W_hdr +
      (∑ c : Fin T_cells, extLen c) + (∑ r : Fin R_out, outLen r) + (∑ r : Fin R_in, inLen r) ≤ cap) :
    let prefExt (c : Fin T_cells) : ℕ :=
      ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
    let totExt : ℕ := ∑ c : Fin T_cells, extLen c
    let prefOut (r : Fin R_out) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
    let totOut : ℕ := ∑ r : Fin R_out, outLen r
    let prefIn (r : Fin R_in) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
    let totInW : ℕ := ∑ r : Fin R_in, inLen r
    let srcKey : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
      match s with
      | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
      | Sum.inr (Sum.inl pos) =>
          if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
            let c := Classical.choose h
            c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
          else 0
      | Sum.inr (Sum.inr (Sum.inl pos)) =>
          if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
            let r := Classical.choose h
            outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
          else 0
      | Sum.inr (Sum.inr (Sum.inr pos)) =>
          if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
            let r := Classical.choose h
            inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
          else 0
    let srcAct : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, _) => actC c
      | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
      | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
      | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
    let srcBit : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, j) => hdrBit c j
      | Sum.inr (Sum.inl pos) => valExt pos
      | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
      | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
    (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) →
    ∃! out : (Fin cap → Bool) × (Fin cap → ℕ) × (Fin cap → Bool),
      (∀ i : Fin cap, out.1 i = false → out.2.1 i = 0 ∧ out.2.2 i = false) ∧
      (∀ (i : Fin cap) (hi : i.1 + 1 < cap), out.1 ⟨i.1 + 1, hi⟩ = true →
        out.1 i = true ∧ out.2.1 i < out.2.1 ⟨i.1 + 1, hi⟩) ∧
      (∀ s, srcAct s = true →
        ∃ i : Fin cap, out.1 i = true ∧ out.2.1 i = srcKey s ∧ out.2.2 i = srcBit s) ∧
      (∀ i : Fin cap, out.1 i = true →
        ∃ s, srcAct s = true ∧ srcKey s = out.2.1 i ∧ srcBit s = out.2.2 i) := by
  intro prefExt totExt prefOut totOut prefIn totInW srcKey srcAct srcBit hInj
  have hCardFin : ∀ k : ℕ, k ≤ cap → (Finset.univ.filter fun pos : Fin cap => decide (pos.1 < k) = true).card = k := by
    intro k hk
    have heq : (Finset.univ.filter fun pos : Fin cap => decide (pos.1 < k) = true) =
        (Finset.range k).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext pos; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro h; exact ⟨pos.1, h, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [heq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hCardHdr : (Finset.univ.filter fun p : Fin T_cells × Fin W_hdr => actC p.1 = true).card =
      (Finset.univ.filter fun c : Fin T_cells => actC c = true).card * W_hdr := by
    have heq : (Finset.univ.filter fun p : Fin T_cells × Fin W_hdr => actC p.1 = true) =
        (Finset.univ.filter fun c : Fin T_cells => actC c = true) ×ˢ (Finset.univ : Finset (Fin W_hdr)) := by
      ext ⟨c, j⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hCardAll : (Finset.univ.filter fun s => srcAct s = true).card ≤ cap := by
    have hsum : ∀ {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) [DecidablePred p],
        (Finset.univ.filter p).card =
        (Finset.univ.filter (fun a => p (Sum.inl a))).card +
        (Finset.univ.filter (fun b => p (Sum.inr b))).card := by
      intro α β _ _ p _
      have h1 := Finset.card_filter (s := (Finset.univ : Finset (α ⊕ β))) p
      rw [h1, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
    rw [hsum (fun s : (Fin T_cells × Fin W_hdr) ⊕ (Fin cap ⊕ Fin cap ⊕ Fin cap) => srcAct s = true),
        hsum (fun s : Fin cap ⊕ (Fin cap ⊕ Fin cap) => srcAct (Sum.inr s) = true),
        hsum (fun s : Fin cap ⊕ Fin cap => srcAct (Sum.inr (Sum.inr s)) = true)]
    dsimp only [srcAct]
    rw [hCardHdr, hCardFin totExt hExtCap, hCardFin totOut hOutCap, hCardFin totInW hInCap]
    dsimp only [totExt, totOut, totInW]; omega
  exact sorted_prefix_unique cap srcAct srcKey srcBit hCardAll hInj

private inductive AsmVar (cap B_v B_p B_pos : ℕ) : Type
  | vZero
  | vOne
  | vExtCell (pos : Fin cap) (b : Fin B_v)
  | vExtOff (pos : Fin cap) (b : Fin B_pos)
  | vExtPort (pos : Fin cap) (b : Fin B_p)
  | vOutCell (pos : Fin cap) (b : Fin B_v)
  | vOutBase (pos : Fin cap) (b : Fin B_p)
  | vOutOff (pos : Fin cap) (b : Fin B_pos)
  | vOutPort (pos : Fin cap) (b : Fin B_p)
  | vInCell (pos : Fin cap) (b : Fin B_v)
  | vInBase (pos : Fin cap) (b : Fin B_p)
  | vInOff (pos : Fin cap) (b : Fin B_pos)
  | vInPort (pos : Fin cap) (b : Fin B_p)
  | vAdjLe (i : Fin (cap - 1))
  deriving DecidableEq

private def asmVarEquiv (cap B_v B_p B_pos : ℕ) :
    (Unit ⊕ Unit ⊕
      (Fin cap × Fin B_v) ⊕ (Fin cap × Fin B_pos) ⊕ (Fin cap × Fin B_p) ⊕
      (Fin cap × Fin B_v) ⊕ (Fin cap × Fin B_p) ⊕ (Fin cap × Fin B_pos) ⊕ (Fin cap × Fin B_p) ⊕
      (Fin cap × Fin B_v) ⊕ (Fin cap × Fin B_p) ⊕ (Fin cap × Fin B_pos) ⊕ (Fin cap × Fin B_p) ⊕
      Fin (cap - 1)) ≃ AsmVar cap B_v B_p B_pos where
  toFun := fun
    | Sum.inl () => .vZero
    | Sum.inr (Sum.inl ()) => .vOne
    | Sum.inr (Sum.inr (Sum.inl (p, b))) => .vExtCell p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))) => .vExtOff p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))) => .vExtPort p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))) => .vOutCell p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))) => .vOutBase p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))) => .vOutOff p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))) => .vOutPort p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))))) => .vInCell p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))))) => .vInBase p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))))))) => .vInOff p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))))))) => .vInPort p b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))))))) => .vAdjLe i
  invFun := fun
    | .vZero => Sum.inl ()
    | .vOne => Sum.inr (Sum.inl ())
    | .vExtCell p b => Sum.inr (Sum.inr (Sum.inl (p, b)))
    | .vExtOff p b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))
    | .vExtPort p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))
    | .vOutCell p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))
    | .vOutBase p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))
    | .vOutOff p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))
    | .vOutPort p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))))
    | .vInCell p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))))
    | .vInBase p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))))))
    | .vInOff p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b))))))))))))
    | .vInPort p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))))))))))))
    | .vAdjLe i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))))))
  left_inv := fun x => by
    rcases x with ⟨⟩ | ⟨⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | i <;> rfl
  right_inv := fun x => by cases x <;> rfl

private instance instFintypeAsmVar (cap B_v B_p B_pos : ℕ) : Fintype (AsmVar cap B_v B_p B_pos) :=
  Fintype.ofEquiv _ (asmVarEquiv cap B_v B_p B_pos)

private lemma card_asmVar (cap B_v B_p B_pos : ℕ) :
    Fintype.card (AsmVar cap B_v B_p B_pos) ≤
      2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1) := by
  have h : Fintype.card (AsmVar cap B_v B_p B_pos) =
      1 + 1 +
      (cap * B_v + cap * B_pos + cap * B_p) +
      (cap * B_v + cap * B_p + cap * B_pos + cap * B_p) +
      (cap * B_v + cap * B_p + cap * B_pos + cap * B_p) + (cap - 1) := by
    rw [← Fintype.card_congr (asmVarEquiv cap B_v B_p B_pos)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [h]
  have h1 : cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1) =
      3 * (cap * B_v) + 5 * (cap * B_p) + 3 * (cap * B_pos) + cap := by ring
  omega

private inductive AsmMod (cap B_v B_p : ℕ) : Type
  | mZero
  | mOne
  | mExpExt
  | mExpOut
  | mExpIn
  | mAddExt (pos : Fin cap)
  | mAddOut (pos : Fin cap)
  | mAddIn (pos : Fin cap)
  | mKeyPin (i : Fin cap) (b : Fin (B_v + B_p))
  | mBitPin (i : Fin cap)
  | mAdjLe (i : Fin (cap - 1))
  | mAdjChk (i : Fin (cap - 1))
  | mMatch
  deriving DecidableEq

private instance instFintypeAsmMod (cap B_v B_p : ℕ) : Fintype (AsmMod cap B_v B_p) :=
  Fintype.ofEquiv
    (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕
      Fin cap ⊕ Fin cap ⊕ Fin cap ⊕
      (Fin cap × Fin (B_v + B_p)) ⊕ Fin cap ⊕
      Fin (cap - 1) ⊕ Fin (cap - 1) ⊕ Unit)
    { toFun := fun
        | Sum.inl () => .mZero
        | Sum.inr (Sum.inl ()) => .mOne
        | Sum.inr (Sum.inr (Sum.inl ())) => .mExpExt
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .mExpOut
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .mExpIn
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .mAddExt p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) => .mAddOut p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .mAddIn p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b))))))))) => .mKeyPin i b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))) => .mBitPin i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))) => .mAdjLe i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))) => .mAdjChk i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) => .mMatch
      invFun := fun
        | .mZero => Sum.inl ()
        | .mOne => Sum.inr (Sum.inl ())
        | .mExpExt => Sum.inr (Sum.inr (Sum.inl ()))
        | .mExpOut => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
        | .mExpIn => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        | .mAddExt p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
        | .mAddOut p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
        | .mAddIn p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
        | .mKeyPin i b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b)))))))))
        | .mBitPin i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))
        | .mAdjLe i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))
        | .mAdjChk i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))
        | .mMatch => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))))
      left_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | p | p | p | ⟨i, b⟩ | i | i | i | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private lemma asm_size_arith (C_arith C_sp C_bs T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ) :
    let k_asm : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap))
    let k_eE : ℕ := max 1 (Nat.clog 2 (T_cells + cap))
    let k_eO : ℕ := max 1 (Nat.clog 2 (R_out + cap))
    let k_eI : ℕ := max 1 (Nat.clog 2 (R_in + cap))
    let k_m : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap))
    let B_add : ℕ := max B_p B_pos + 1
    let totW : ℕ :=
      T_cells * (1 + W_hdr) + (T_cells * B_pos + 2 * cap) +
      (R_out * (B_pos + B_v + B_p) + 2 * cap) + (R_in * (B_pos + B_v + B_p) + 2 * cap) +
      cap * (1 + (B_v + B_p) + 1)
    3 * (4 +
      C_sp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2) +
      C_sp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2) +
      C_sp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2) +
      3 * (cap * (C_arith * (B_add + 1))) +
      cap * (B_v + B_p) * 3 +
      cap * 3 +
      (cap - 1) * (C_arith * (B_v + B_p + 1)) +
      (cap - 1) * 4 +
      C_bs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2)) +
      (2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1)) + totW ≤
    (9 * C_sp + 6 * C_bs + 12 * C_arith + 60) * 2 ^ k_asm * (k_asm + 1) ^ 2 *
      (B_v + B_p + B_pos + k_asm + 2) := by
  intro k_asm k_eE k_eO k_eI k_m B_add totW
  have hkE : k_eE ≤ k_asm := clog_mono (by omega)
  have hkO : k_eO ≤ k_asm := clog_mono (by omega)
  have hkI : k_eI ≤ k_asm := clog_mono (by omega)
  have hkM : k_m ≤ k_asm := clog_mono (by omega)
  have hpow : T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap ≤ 2 ^ k_asm := le_pow_clog _
  have hpow2 : 2 ≤ 2 ^ k_asm := by
    have : 1 ≤ k_asm := le_max_left 1 _
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k_asm := Nat.pow_le_pow_right (by omega) this
  have hsq : 4 ≤ (k_asm + 1) ^ 2 := by
    have : 1 ≤ k_asm := le_max_left 1 _; nlinarith
  let U := 2 ^ k_asm * (k_asm + 1) ^ 2 * (B_v + B_p + B_pos + k_asm + 2)
  have hW := B_v + B_p + B_pos + k_asm + 2
  have hSE : 2 ^ k_eE * (k_eE + 1) ^ 2 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkE) (Nat.pow_le_pow_left (by omega) 2)
  have hSO : 2 ^ k_eO * (k_eO + 1) ^ 2 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkO) (Nat.pow_le_pow_left (by omega) 2)
  have hSI : 2 ^ k_eI * (k_eI + 1) ^ 2 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkI) (Nat.pow_le_pow_left (by omega) 2)
  have hSM : 2 ^ k_m * (k_m + 1) ^ 2 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkM) (Nat.pow_le_pow_left (by omega) 2)
  have h1E : C_sp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2) ≤ C_sp * U := by
    calc C_sp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2)
        = C_sp * (2 ^ k_eE * (k_eE + 1) ^ 2) * (B_pos + B_v + k_eE + 2) := by ring
      _ ≤ C_sp * (2 ^ k_asm * (k_asm + 1) ^ 2) * (B_v + B_p + B_pos + k_asm + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_sp hSE) (by omega)
      _ = C_sp * U := by dsimp only [U]; ring
  have h1O : C_sp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2) ≤ C_sp * U := by
    calc C_sp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2)
        = C_sp * (2 ^ k_eO * (k_eO + 1) ^ 2) * (B_pos + (B_v + B_p) + k_eO + 2) := by ring
      _ ≤ C_sp * (2 ^ k_asm * (k_asm + 1) ^ 2) * (B_v + B_p + B_pos + k_asm + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_sp hSO) (by omega)
      _ = C_sp * U := by dsimp only [U]; ring
  have h1I : C_sp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2) ≤ C_sp * U := by
    calc C_sp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2)
        = C_sp * (2 ^ k_eI * (k_eI + 1) ^ 2) * (B_pos + (B_v + B_p) + k_eI + 2) := by ring
      _ ≤ C_sp * (2 ^ k_asm * (k_asm + 1) ^ 2) * (B_v + B_p + B_pos + k_asm + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_sp hSI) (by omega)
      _ = C_sp * U := by dsimp only [U]; ring
  have h2M : C_bs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2) ≤ 2 * C_bs * U := by
    have hWle : (B_v + B_p) + 1 + k_m + 2 ≤ 2 * (B_v + B_p + B_pos + k_asm + 2) := by omega
    calc C_bs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2)
        = C_bs * (2 ^ k_m * (k_m + 1) ^ 2) * ((B_v + B_p) + 1 + k_m + 2) := by ring
      _ ≤ C_bs * (2 ^ k_asm * (k_asm + 1) ^ 2) * (2 * (B_v + B_p + B_pos + k_asm + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_bs hSM) hWle
      _ = 2 * C_bs * U := by dsimp only [U]; ring
  have hCapU : cap ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 := by
    have h1 : cap ≤ 2 ^ k_asm := by omega
    nlinarith
  have h3A : 3 * (cap * (C_arith * (B_add + 1))) ≤ 3 * C_arith * U := by
    have hB : B_add + 1 ≤ B_v + B_p + B_pos + k_asm + 2 := by dsimp only [B_add]; omega
    calc 3 * (cap * (C_arith * (B_add + 1)))
        = 3 * C_arith * (cap * (B_add + 1)) := by ring
      _ ≤ 3 * C_arith * ((2 ^ k_asm * (k_asm + 1) ^ 2) * (B_v + B_p + B_pos + k_asm + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hCapU hB)
      _ = 3 * C_arith * U := rfl
  have h3L : (cap - 1) * (C_arith * (B_v + B_p + 1)) ≤ C_arith * U := by
    have hC1 : cap - 1 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 := by omega
    calc (cap - 1) * (C_arith * (B_v + B_p + 1))
        = C_arith * ((cap - 1) * (B_v + B_p + 1)) := by ring
      _ ≤ C_arith * ((2 ^ k_asm * (k_asm + 1) ^ 2) * (B_v + B_p + B_pos + k_asm + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hC1 (by omega))
      _ = C_arith * U := rfl
  let B := 2 ^ k_asm * (B_v + B_p + B_pos + k_asm + 2)
  have hBU : B ≤ U := by
    dsimp only [B, U]
    have h1 : 2 ^ k_asm * 1 ≤ 2 ^ k_asm * (k_asm + 1) ^ 2 := Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.mul_le_mul_right (B_v + B_p + B_pos + k_asm + 2) h1
    simpa [mul_one] using h2
  have h1B : 1 ≤ B := by
    dsimp only [B]
    have h1 : 1 ≤ 2 ^ k_asm := Nat.one_le_two_pow
    have h2 : 1 ≤ B_v + B_p + B_pos + k_asm + 2 := by omega
    exact Nat.mul_pos h1 h2
  have hTotW : totW ≤ 4 * B := by
    have hA : T_cells * (1 + W_hdr) + T_cells * B_pos + R_out * (B_pos + B_v + B_p) +
        R_in * (B_pos + B_v + B_p) + cap * (8 + B_v + B_p) ≤
        (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap) * (B_v + B_p + B_pos + 2) := by
      have hT : T_cells * (1 + W_hdr) + T_cells * B_pos ≤
          (T_cells * W_hdr + T_cells) * (B_v + B_p + B_pos + 2) := by
        have h1 : T_cells * W_hdr ≤ T_cells * W_hdr * (B_v + B_p + B_pos + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have h2 : T_cells * (1 + B_pos) ≤ T_cells * (B_v + B_p + B_pos + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (T_cells * W_hdr + T_cells) * (B_v + B_p + B_pos + 2) =
            T_cells * W_hdr * (B_v + B_p + B_pos + 2) + T_cells * (B_v + B_p + B_pos + 2) := by ring
        have h4 : T_cells * (1 + W_hdr) + T_cells * B_pos = T_cells * W_hdr + T_cells * (1 + B_pos) := by ring
        omega
      have hRO : R_out * (B_pos + B_v + B_p) ≤ R_out * (B_v + B_p + B_pos + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hRI : R_in * (B_pos + B_v + B_p) ≤ R_in * (B_v + B_p + B_pos + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hCap : cap * (8 + B_v + B_p) ≤ (4 * cap) * (B_v + B_p + B_pos + 2) := by
        have : (4 * cap) * (B_v + B_p + B_pos + 2) = cap * (4 * B_v + 4 * B_p + 4 * B_pos + 8) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have hD : (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap) * (B_v + B_p + B_pos + 2) =
          (T_cells * W_hdr + T_cells) * (B_v + B_p + B_pos + 2) +
          R_out * (B_v + B_p + B_pos + 2) + R_in * (B_v + B_p + B_pos + 2) +
          (4 * cap) * (B_v + B_p + B_pos + 2) := by ring
      omega
    have hB2 : (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap) * (B_v + B_p + B_pos + 2) ≤ B :=
      Nat.mul_le_mul hpow (by omega)
    have hEq : totW = T_cells * (1 + W_hdr) + T_cells * B_pos + R_out * (B_pos + B_v + B_p) +
        R_in * (B_pos + B_v + B_p) + cap * (8 + B_v + B_p) := by dsimp only [totW]; ring
    omega
  have hRem : 3 * (4 + cap * (B_v + B_p) * 3 + cap * 3 + (cap - 1) * 4) +
      (2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1)) + totW ≤ 60 * U := by
    have hcapB : cap ≤ 2 ^ k_asm := by omega
    have h1 : cap * (B_v + B_p) ≤ B := Nat.mul_le_mul hcapB (by omega)
    have h2 : cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1) ≤ 5 * B := by
      have : cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1) ≤ 2 ^ k_asm * (5 * (B_v + B_p + B_pos + k_asm + 2)) :=
        Nat.mul_le_mul hcapB (by omega)
      have h5 : 2 ^ k_asm * (5 * (B_v + B_p + B_pos + k_asm + 2)) = 5 * B := by dsimp only [B]; ring
      omega
    have h3 : cap ≤ B := by
      calc cap ≤ 2 ^ k_asm := hcapB
        _ ≤ B := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : cap - 1 ≤ B := by omega
    have hLin : 3 * (4 + cap * (B_v + B_p) * 3 + cap * 3 + (cap - 1) * 4) +
        (2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1)) + totW =
        14 + 9 * (cap * (B_v + B_p)) + 9 * cap + 12 * (cap - 1) +
        cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1) + totW := by ring
    rw [hLin]; omega
  have hFinal : (9 * C_sp + 6 * C_bs + 12 * C_arith + 60) * 2 ^ k_asm * (k_asm + 1) ^ 2 *
      (B_v + B_p + B_pos + k_asm + 2) =
      3 * (C_sp * U) + 3 * (C_sp * U) + 3 * (C_sp * U) +
      3 * (2 * C_bs * U) + 3 * (3 * C_arith * U) + 3 * (C_arith * U) + 60 * U := by
    dsimp only [U]; ring
  rw [hFinal]
  have hSplit :
      3 * (4 +
        C_sp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2) +
        C_sp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2) +
        C_sp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2) +
        3 * (cap * (C_arith * (B_add + 1))) +
        cap * (B_v + B_p) * 3 +
        cap * 3 +
        (cap - 1) * (C_arith * (B_v + B_p + 1)) +
        (cap - 1) * 4 +
        C_bs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2)) +
      (2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1)) + totW =
      3 * (C_sp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2)) +
      3 * (C_sp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2)) +
      3 * (C_sp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2)) +
      3 * (C_bs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2)) +
      3 * (3 * (cap * (C_arith * (B_add + 1)))) +
      3 * ((cap - 1) * (C_arith * (B_v + B_p + 1))) +
      (3 * (4 + cap * (B_v + B_p) * 3 + cap * 3 + (cap - 1) * 4) +
        (2 + cap * (3 * B_v + 5 * B_p + 3 * B_pos + 1)) + totW) := by ring
  rw [hSplit]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left 3 h1E) (Nat.mul_le_mul_left 3 h1O))
            (Nat.mul_le_mul_left 3 h1I))
          (Nat.mul_le_mul_left 3 h2M))
        (Nat.mul_le_mul_left 3 h3A))
      (Nat.mul_le_mul_left 3 h3L))
    hRem

private def sideAEquiv (T_cells W_hdr cap : ℕ) :
    Fin (T_cells * W_hdr + 3 * cap) ≃
      (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap where
  toFun p :=
    if h1 : p.1 < T_cells * W_hdr then
      have hWpos : 0 < W_hdr := by
        by_contra h; push Not at h
        have h0 : W_hdr = 0 := by omega
        subst h0; simp at h1
      Sum.inl (⟨p.1 / W_hdr, Nat.div_lt_of_lt_mul (mul_comm T_cells W_hdr ▸ h1)⟩,
               ⟨p.1 % W_hdr, Nat.mod_lt _ hWpos⟩)
    else if h2 : p.1 < T_cells * W_hdr + cap then
      Sum.inr (Sum.inl ⟨p.1 - T_cells * W_hdr, by omega⟩)
    else if h3 : p.1 < T_cells * W_hdr + 2 * cap then
      Sum.inr (Sum.inr (Sum.inl ⟨p.1 - (T_cells * W_hdr + cap), by omega⟩))
    else
      Sum.inr (Sum.inr (Sum.inr ⟨p.1 - (T_cells * W_hdr + 2 * cap), by omega⟩))
  invFun s :=
    match s with
    | Sum.inl (c, j) => ⟨c.1 * W_hdr + j.1, by
        have h1 : (c.1 + 1) * W_hdr ≤ T_cells * W_hdr := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    | Sum.inr (Sum.inl pos) => ⟨T_cells * W_hdr + pos.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl pos)) => ⟨T_cells * W_hdr + cap + pos.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr pos)) => ⟨T_cells * W_hdr + 2 * cap + pos.1, by omega⟩
  left_inv p := by
    by_cases h1 : p.1 < T_cells * W_hdr
    · simp only [dif_pos h1]; refine Fin.ext ?_; dsimp only
      have hWpos : 0 < W_hdr := by
        by_contra h; push Not at h
        have h0 : W_hdr = 0 := by omega
        subst h0; simp at h1
      have := Nat.div_add_mod p.1 W_hdr; rw [mul_comm] at this; omega
    · by_cases h2 : p.1 < T_cells * W_hdr + cap
      · simp only [dif_neg h1, dif_pos h2]; exact Fin.ext (by dsimp only; omega)
      · by_cases h3 : p.1 < T_cells * W_hdr + 2 * cap
        · simp only [dif_neg h1, dif_neg h2, dif_pos h3]; exact Fin.ext (by dsimp only; omega)
        · simp only [dif_neg h1, dif_neg h2, dif_neg h3]; exact Fin.ext (by dsimp only; omega)
  right_inv s := by
    rcases s with ⟨c, j⟩ | pos | pos | pos
    · have h1 : c.1 * W_hdr + j.1 < T_cells * W_hdr := by
        have h := Nat.mul_le_mul_right W_hdr (by omega : c.1 + 1 ≤ T_cells)
        rw [Nat.add_mul, one_mul] at h; omega
      simp only [dif_pos h1]
      have hWpos : 0 < W_hdr := by omega
      have hrew : c.1 * W_hdr + j.1 = j.1 + c.1 * W_hdr := by omega
      have hdiv : (c.1 * W_hdr + j.1) / W_hdr = c.1 := by
        rw [hrew, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (c.1 * W_hdr + j.1) % W_hdr = j.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
    · simp only [dif_neg (by omega : ¬ (T_cells * W_hdr + pos.1 < T_cells * W_hdr)),
        dif_pos (by omega : T_cells * W_hdr + pos.1 < T_cells * W_hdr + cap)]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · simp only [dif_neg (by omega : ¬ (T_cells * W_hdr + cap + pos.1 < T_cells * W_hdr)),
        dif_neg (by omega : ¬ (T_cells * W_hdr + cap + pos.1 < T_cells * W_hdr + cap)),
        dif_pos (by omega : T_cells * W_hdr + cap + pos.1 < T_cells * W_hdr + 2 * cap)]
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · simp only [dif_neg (by omega : ¬ (T_cells * W_hdr + 2 * cap + pos.1 < T_cells * W_hdr)),
        dif_neg (by omega : ¬ (T_cells * W_hdr + 2 * cap + pos.1 < T_cells * W_hdr + cap)),
        dif_neg (by omega : ¬ (T_cells * W_hdr + 2 * cap + pos.1 < T_cells * W_hdr + 2 * cap))]
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega))

private lemma asm_eval_collapse {K : Type} [Field K]
    (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ)
    (hTv : T_cells ≤ 2 ^ B_v) (_hWp : W_hdr ≤ 2 ^ B_p) (hCap : cap < 2 ^ B_pos)
    (actC : Fin T_cells → Bool) (hdrBit : Fin T_cells → Fin W_hdr → Bool)
    (extLen : Fin T_cells → ℕ) (actExt valExt : Fin cap → Bool)
    (outLen outCell outBase : Fin R_out → ℕ) (actOut valOut : Fin cap → Bool)
    (inLen inCell inBase : Fin R_in → ℕ) (actIn valIn : Fin cap → Bool)
    (actRec : Fin cap → Bool) (keyRecBit : Fin cap → Fin (B_v + B_p) → Bool) (bitRec : Fin cap → Bool)
    (hOutCellLt : ∀ r, outCell r < 2 ^ B_v) (hOutBaseLt : ∀ r, outBase r < 2 ^ B_p)
    (hInCellLt : ∀ r, inCell r < 2 ^ B_v) (hInBaseLt : ∀ r, inBase r < 2 ^ B_p)
    (evalM : (AsmVar cap B_v B_p B_pos → Bool) → AsmMod cap B_v B_p → K) :
    let keyRec (i : Fin cap) : ℕ := bitsToNat (keyRecBit i)
    let prefExt (c : Fin T_cells) : ℕ :=
      ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
    let totExt : ℕ := ∑ c : Fin T_cells, extLen c
    let prefOut (r : Fin R_out) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
    let totOut : ℕ := ∑ r : Fin R_out, outLen r
    let prefIn (r : Fin R_in) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
    let totInW : ℕ := ∑ r : Fin R_in, inLen r
    let srcKey : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
      match s with
      | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
      | Sum.inr (Sum.inl pos) =>
          if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
            let c := Classical.choose h; c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
          else 0
      | Sum.inr (Sum.inr (Sum.inl pos)) =>
          if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
            let r := Classical.choose h; outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
          else 0
      | Sum.inr (Sum.inr (Sum.inr pos)) =>
          if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
            let r := Classical.choose h; inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
          else 0
    let srcAct : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, _) => actC c
      | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
      | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
      | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
    let srcBit : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, j) => hdrBit c j
      | Sum.inr (Sum.inl pos) => valExt pos
      | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
      | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
    let actA_w : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, _) => actC c
      | Sum.inr (Sum.inl pos) => actExt pos
      | Sum.inr (Sum.inr (Sum.inl pos)) => actOut pos
      | Sum.inr (Sum.inr (Sum.inr pos)) => actIn pos
    let keyA_w (assign : AsmVar cap B_v B_p B_pos → Bool) :
        (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
      match s with
      | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
      | Sum.inr (Sum.inl pos) =>
          bitsToNat (fun b => assign (.vExtCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vExtPort pos b))
      | Sum.inr (Sum.inr (Sum.inl pos)) =>
          bitsToNat (fun b => assign (.vOutCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vOutPort pos b))
      | Sum.inr (Sum.inr (Sum.inr pos)) =>
          bitsToNat (fun b => assign (.vInCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vInPort pos b))
    (∀ assign m, evalM assign m = 0 ∨ evalM assign m = 1) →
    (∀ assign, evalM assign .mZero = if assign .vZero = false then 1 else 0) →
    (∀ assign, evalM assign .mOne = if assign .vOne = true then 1 else 0) →
    (∀ assign (i : Fin cap) (b : Fin (B_v + B_p)),
      evalM assign (.mKeyPin i b) = if actRec i = false → keyRecBit i b = false then 1 else 0) →
    (∀ assign (i : Fin cap),
      evalM assign (.mBitPin i) = if actRec i = false → bitRec i = false then 1 else 0) →
    (∀ assign (i : Fin (cap - 1)),
      evalM assign (.mAdjChk i) =
        if actRec ⟨i.1 + 1, by omega⟩ = true →
          actRec ⟨i.1, by omega⟩ = true ∧ assign (.vAdjLe i) = false
        then 1 else 0) →
    (∀ assign (i : Fin (cap - 1)),
      evalM assign (.mAdjLe i) =
        if assign (.vAdjLe i) = decide (keyRec ⟨i.1 + 1, by omega⟩ ≤ keyRec ⟨i.1, by omega⟩)
        then 1 else 0) →
    (∀ assign, assign .vZero = false → assign .vOne = true →
      evalM assign .mExpExt =
        if totExt ≤ cap ∧
           ∀ pos : Fin cap,
             if pos.1 < totExt then
               actExt pos = true ∧
               ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c ∧
                 (fun b => assign (.vExtCell pos b)) = natToBits B_v c.1 ∧
                 bitsToNat (fun b => assign (.vExtOff pos b)) = pos.1 - prefExt c
             else
               actExt pos = false ∧
               (∀ b : Fin B_v, assign (.vExtCell pos b) = false) ∧
               bitsToNat (fun b => assign (.vExtOff pos b)) = 0
        then 1 else 0) →
    (∀ assign, evalM assign .mExpOut =
      if totOut ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < totOut then
             actOut pos = true ∧
             ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r ∧
               (fun b => assign (.vOutCell pos b)) = natToBits B_v (outCell r) ∧
               (fun b => assign (.vOutBase pos b)) = natToBits B_p (outBase r) ∧
               bitsToNat (fun b => assign (.vOutOff pos b)) = pos.1 - prefOut r
           else
             actOut pos = false ∧
             (∀ b : Fin B_v, assign (.vOutCell pos b) = false) ∧
             (∀ b : Fin B_p, assign (.vOutBase pos b) = false) ∧
             bitsToNat (fun b => assign (.vOutOff pos b)) = 0
      then 1 else 0) →
    (∀ assign, evalM assign .mExpIn =
      if totInW ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < totInW then
             actIn pos = true ∧
             ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r ∧
               (fun b => assign (.vInCell pos b)) = natToBits B_v (inCell r) ∧
               (fun b => assign (.vInBase pos b)) = natToBits B_p (inBase r) ∧
               bitsToNat (fun b => assign (.vInOff pos b)) = pos.1 - prefIn r
           else
             actIn pos = false ∧
             (∀ b : Fin B_v, assign (.vInCell pos b) = false) ∧
             (∀ b : Fin B_p, assign (.vInBase pos b) = false) ∧
             bitsToNat (fun b => assign (.vInOff pos b)) = 0
      then 1 else 0) →
    (∀ assign (pos : Fin cap), assign .vZero = false →
      evalM assign (.mAddExt pos) =
        if (if actExt pos = true then W_hdr else 0) + bitsToNat (fun b => assign (.vExtOff pos b)) =
           bitsToNat (fun b => assign (.vExtPort pos b))
        then 1 else 0) →
    (∀ assign (pos : Fin cap), assign .vZero = false →
      evalM assign (.mAddOut pos) =
        if bitsToNat (fun b => assign (.vOutBase pos b)) + bitsToNat (fun b => assign (.vOutOff pos b)) =
           bitsToNat (fun b => assign (.vOutPort pos b))
        then 1 else 0) →
    (∀ assign (pos : Fin cap), assign .vZero = false →
      evalM assign (.mAddIn pos) =
        if bitsToNat (fun b => assign (.vInBase pos b)) + bitsToNat (fun b => assign (.vInOff pos b)) =
           bitsToNat (fun b => assign (.vInPort pos b))
        then 1 else 0) →
    (∀ assign, assign .vZero = false → assign .vOne = true →
      evalM assign .mMatch =
        if (∀ s₁ s₂, actA_w s₁ = true → actA_w s₂ = true → keyA_w assign s₁ = keyA_w assign s₂ → s₁ = s₂) ∧
           (∀ i₁ i₂ : Fin cap, actRec i₁ = true → actRec i₂ = true → keyRec i₁ = keyRec i₂ → i₁ = i₂) ∧
           (∀ s, actA_w s = true → ∃ i : Fin cap, actRec i = true ∧ keyRec i = keyA_w assign s ∧ bitRec i = srcBit s) ∧
           (∀ i : Fin cap, actRec i = true → ∃ s, actA_w s = true ∧ keyA_w assign s = keyRec i ∧ srcBit s = bitRec i)
        then 1 else 0) →
    (∑ assign : AsmVar cap B_v B_p B_pos → Bool, ∏ m : AsmMod cap B_v B_p, evalM assign m) =
      if totExt ≤ cap ∧ totOut ≤ cap ∧ totInW ≤ cap ∧
         (∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt)) ∧
         (∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut)) ∧
         (∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW)) ∧
         (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) ∧
         (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p) ∧
         (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p) ∧
         (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) ∧
         (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
         (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
           actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
         (∀ s, srcAct s = true →
           ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
         (∀ i : Fin cap, actRec i = true →
           ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)
      then 1 else 0 := by
  intro keyRec prefExt totExt prefOut totOut prefIn totInW srcKey srcAct srcBit actA_w keyA_w
    h01 heZero heOne heKeyPin heBitPin heAdjChk heAdjLe heExpE heExpO heExpI heAddExt heAddOut heAddIn heMatch
  let good : AsmVar cap B_v B_p B_pos → Bool
    | .vZero => false
    | .vOne => true
    | .vExtCell pos b =>
        if h : pos.1 < totExt then natToBits B_v (Classical.choose (prefSum_exists_run extLen h)).1 b else false
    | .vExtOff pos b =>
        if h : pos.1 < totExt then
          natToBits B_pos (pos.1 - prefExt (Classical.choose (prefSum_exists_run extLen h))) b
        else false
    | .vExtPort pos b =>
        if h : pos.1 < totExt then
          natToBits B_p (W_hdr + (pos.1 - prefExt (Classical.choose (prefSum_exists_run extLen h)))) b
        else false
    | .vOutCell pos b =>
        if h : pos.1 < totOut then
          natToBits B_v (outCell (Classical.choose (prefSum_exists_run outLen h))) b
        else false
    | .vOutBase pos b =>
        if h : pos.1 < totOut then
          natToBits B_p (outBase (Classical.choose (prefSum_exists_run outLen h))) b
        else false
    | .vOutOff pos b =>
        if h : pos.1 < totOut then
          natToBits B_pos (pos.1 - prefOut (Classical.choose (prefSum_exists_run outLen h))) b
        else false
    | .vOutPort pos b =>
        if h : pos.1 < totOut then
          let r := Classical.choose (prefSum_exists_run outLen h)
          natToBits B_p (outBase r + (pos.1 - prefOut r)) b
        else false
    | .vInCell pos b =>
        if h : pos.1 < totInW then
          natToBits B_v (inCell (Classical.choose (prefSum_exists_run inLen h))) b
        else false
    | .vInBase pos b =>
        if h : pos.1 < totInW then
          natToBits B_p (inBase (Classical.choose (prefSum_exists_run inLen h))) b
        else false
    | .vInOff pos b =>
        if h : pos.1 < totInW then
          natToBits B_pos (pos.1 - prefIn (Classical.choose (prefSum_exists_run inLen h))) b
        else false
    | .vInPort pos b =>
        if h : pos.1 < totInW then
          let r := Classical.choose (prefSum_exists_run inLen h)
          natToBits B_p (inBase r + (pos.1 - prefIn r)) b
        else false
    | .vAdjLe i => decide (keyRec ⟨i.1 + 1, by omega⟩ ≤ keyRec ⟨i.1, by omega⟩)
  let targetProp : Prop :=
    totExt ≤ cap ∧ totOut ≤ cap ∧ totInW ≤ cap ∧
    (∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt)) ∧
    (∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut)) ∧
    (∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW)) ∧
    (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) ∧
    (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p) ∧
    (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p) ∧
    (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) ∧
    (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
    (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
      actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
    (∀ s, srcAct s = true →
      ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
    (∀ i : Fin cap, actRec i = true →
      ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)
  have hModTerm : ∀ assign : AsmVar cap B_v B_p B_pos → Bool,
      (∏ m : AsmMod cap B_v B_p, evalM assign m) =
      if targetProp ∧ assign = good then 1 else 0 := by
    intro assign
    rw [prod_eq_ite_of_zero_or_one _ (h01 assign)]
    congr 1; apply propext
    have hIte1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      split_ifs with h <;> simp [h]
    constructor
    · intro hall
      have hz : assign .vZero = false := (hIte1 _).mp (heZero assign ▸ hall .mZero)
      have ho : assign .vOne = true := (hIte1 _).mp (heOne assign ▸ hall .mOne)
      have hEE := (hIte1 _).mp (heExpE assign hz ho ▸ hall .mExpExt)
      have hEO := (hIte1 _).mp (heExpO assign ▸ hall .mExpOut)
      have hEI := (hIte1 _).mp (heExpI assign ▸ hall .mExpIn)
      have hAE : ∀ pos : Fin cap, (if actExt pos = true then W_hdr else 0) +
          bitsToNat (fun b => assign (.vExtOff pos b)) = bitsToNat (fun b => assign (.vExtPort pos b)) :=
        fun pos => (hIte1 _).mp (heAddExt assign pos hz ▸ hall (.mAddExt pos))
      have hAO : ∀ pos : Fin cap, bitsToNat (fun b => assign (.vOutBase pos b)) +
          bitsToNat (fun b => assign (.vOutOff pos b)) = bitsToNat (fun b => assign (.vOutPort pos b)) :=
        fun pos => (hIte1 _).mp (heAddOut assign pos hz ▸ hall (.mAddOut pos))
      have hAI : ∀ pos : Fin cap, bitsToNat (fun b => assign (.vInBase pos b)) +
          bitsToNat (fun b => assign (.vInOff pos b)) = bitsToNat (fun b => assign (.vInPort pos b)) :=
        fun pos => (hIte1 _).mp (heAddIn assign pos hz ▸ hall (.mAddIn pos))
      have hKP : ∀ (i : Fin cap) (b : Fin (B_v + B_p)), actRec i = false → keyRecBit i b = false :=
        fun i b => (hIte1 _).mp (heKeyPin assign i b ▸ hall (.mKeyPin i b))
      have hBP : ∀ i : Fin cap, actRec i = false → bitRec i = false :=
        fun i => (hIte1 _).mp (heBitPin assign i ▸ hall (.mBitPin i))
      have hAL : ∀ i : Fin (cap - 1), assign (.vAdjLe i) = decide (keyRec ⟨i.1 + 1, by omega⟩ ≤ keyRec ⟨i.1, by omega⟩) :=
        fun i => (hIte1 _).mp (heAdjLe assign i ▸ hall (.mAdjLe i))
      have hAC : ∀ i : Fin (cap - 1), actRec ⟨i.1 + 1, by omega⟩ = true →
          actRec ⟨i.1, by omega⟩ = true ∧ assign (.vAdjLe i) = false :=
        fun i => (hIte1 _).mp (heAdjChk assign i ▸ hall (.mAdjChk i))
      have hMat := (hIte1 _).mp (heMatch assign hz ho ▸ hall .mMatch)
      have hActE : ∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt) := fun pos => by
        have hp := hEE.2 pos; by_cases hlt : pos.1 < totExt
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
      have hActO : ∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut) := fun pos => by
        have hp := hEO.2 pos; by_cases hlt : pos.1 < totOut
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
      have hActI : ∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW) := fun pos => by
        have hp := hEI.2 pos; by_cases hlt : pos.1 < totInW
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
        · simp only [hlt, ↓reduceIte] at hp; simp [hlt, hp.1]
      have hActAW : actA_w = srcAct := by
        funext s; rcases s with ⟨c, j⟩ | pos | pos | pos
        · rfl
        · exact hActE pos
        · exact hActO pos
        · exact hActI pos
      have hExtEq : ∀ pos : Fin cap, (h : pos.1 < totExt) →
          let c := Classical.choose (prefSum_exists_run extLen h)
          (fun b => assign (.vExtCell pos b)) = natToBits B_v c.1 ∧
          (fun b => assign (.vExtOff pos b)) = natToBits B_pos (pos.1 - prefExt c) ∧
          (fun b => assign (.vExtPort pos b)) = natToBits B_p (W_hdr + (pos.1 - prefExt c)) ∧
          W_hdr + (pos.1 - prefExt c) < 2 ^ B_p := by
        intro pos hlt c
        have hp := hEE.2 pos; simp only [hlt, ↓reduceIte] at hp
        obtain ⟨c', h1, h2, hc', ho'⟩ := hp.2
        have hsp := Classical.choose_spec (prefSum_exists_run extLen hlt)
        have hceq : c' = c := prefSum_run_unique extLen h1 h2 hsp.1 hsp.2
        subst hceq
        have hOffBits : (fun b => assign (.vExtOff pos b)) = natToBits B_pos (pos.1 - prefExt c) := by
          apply bitsToNat_inj; rw [ho', bitsToNat_natToBits _ _ (by omega)]
        have hAdd := hAE pos; rw [if_pos hp.1, ho'] at hAdd
        have hPtLt : W_hdr + (pos.1 - prefExt c) < 2 ^ B_p := by
          rw [hAdd]; exact bitsToNat_lt _
        have hPtBits : (fun b => assign (.vExtPort pos b)) = natToBits B_p (W_hdr + (pos.1 - prefExt c)) := by
          apply bitsToNat_inj; rw [← hAdd, bitsToNat_natToBits _ _ hPtLt]
        exact ⟨hc', hOffBits, hPtBits, hPtLt⟩
      have hOutEq : ∀ pos : Fin cap, (h : pos.1 < totOut) →
          let r := Classical.choose (prefSum_exists_run outLen h)
          (fun b => assign (.vOutCell pos b)) = natToBits B_v (outCell r) ∧
          (fun b => assign (.vOutBase pos b)) = natToBits B_p (outBase r) ∧
          (fun b => assign (.vOutOff pos b)) = natToBits B_pos (pos.1 - prefOut r) ∧
          (fun b => assign (.vOutPort pos b)) = natToBits B_p (outBase r + (pos.1 - prefOut r)) ∧
          outBase r + (pos.1 - prefOut r) < 2 ^ B_p := by
        intro pos hlt r
        have hp := hEO.2 pos; simp only [hlt, ↓reduceIte] at hp
        obtain ⟨r', h1, h2, hc', hb', ho'⟩ := hp.2
        have hsp := Classical.choose_spec (prefSum_exists_run outLen hlt)
        have hreq : r' = r := prefSum_run_unique outLen h1 h2 hsp.1 hsp.2
        subst hreq
        have hOffBits : (fun b => assign (.vOutOff pos b)) = natToBits B_pos (pos.1 - prefOut r) := by
          apply bitsToNat_inj; rw [ho', bitsToNat_natToBits _ _ (by omega)]
        have hAdd := hAO pos
        rw [hb', bitsToNat_natToBits B_p (outBase r) (hOutBaseLt r), ho'] at hAdd
        have hPtLt : outBase r + (pos.1 - prefOut r) < 2 ^ B_p := by
          rw [hAdd]; exact bitsToNat_lt _
        have hPtBits : (fun b => assign (.vOutPort pos b)) = natToBits B_p (outBase r + (pos.1 - prefOut r)) := by
          apply bitsToNat_inj; rw [← hAdd, bitsToNat_natToBits _ _ hPtLt]
        exact ⟨hc', hb', hOffBits, hPtBits, hPtLt⟩
      have hInEq : ∀ pos : Fin cap, (h : pos.1 < totInW) →
          let r := Classical.choose (prefSum_exists_run inLen h)
          (fun b => assign (.vInCell pos b)) = natToBits B_v (inCell r) ∧
          (fun b => assign (.vInBase pos b)) = natToBits B_p (inBase r) ∧
          (fun b => assign (.vInOff pos b)) = natToBits B_pos (pos.1 - prefIn r) ∧
          (fun b => assign (.vInPort pos b)) = natToBits B_p (inBase r + (pos.1 - prefIn r)) ∧
          inBase r + (pos.1 - prefIn r) < 2 ^ B_p := by
        intro pos hlt r
        have hp := hEI.2 pos; simp only [hlt, ↓reduceIte] at hp
        obtain ⟨r', h1, h2, hc', hb', ho'⟩ := hp.2
        have hsp := Classical.choose_spec (prefSum_exists_run inLen hlt)
        have hreq : r' = r := prefSum_run_unique inLen h1 h2 hsp.1 hsp.2
        subst hreq
        have hOffBits : (fun b => assign (.vInOff pos b)) = natToBits B_pos (pos.1 - prefIn r) := by
          apply bitsToNat_inj; rw [ho', bitsToNat_natToBits _ _ (by omega)]
        have hAdd := hAI pos
        rw [hb', bitsToNat_natToBits B_p (inBase r) (hInBaseLt r), ho'] at hAdd
        have hPtLt : inBase r + (pos.1 - prefIn r) < 2 ^ B_p := by
          rw [hAdd]; exact bitsToNat_lt _
        have hPtBits : (fun b => assign (.vInPort pos b)) = natToBits B_p (inBase r + (pos.1 - prefIn r)) := by
          apply bitsToNat_inj; rw [← hAdd, bitsToNat_natToBits _ _ hPtLt]
        exact ⟨hc', hb', hOffBits, hPtBits, hPtLt⟩
      have hKeyEq : ∀ s, srcAct s = true → keyA_w assign s = srcKey s := by
        intro s hs; rcases s with ⟨c, j⟩ | pos | pos | pos
        · rfl
        · have hlt : pos.1 < totExt := of_decide_eq_true hs
          have hex := prefSum_exists_run extLen hlt
          obtain ⟨hc, _, hpt, hptlt⟩ := hExtEq pos hlt
          dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
          rw [hc, hpt, bitsToNat_natToBits B_v _ (lt_of_lt_of_le (Classical.choose hex).2 hTv),
              bitsToNat_natToBits B_p _ hptlt]
        · have hlt : pos.1 < totOut := of_decide_eq_true hs
          have hex := prefSum_exists_run outLen hlt
          obtain ⟨hc, _, _, hpt, hptlt⟩ := hOutEq pos hlt
          dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
          rw [hc, hpt, bitsToNat_natToBits B_v _ (hOutCellLt _), bitsToNat_natToBits B_p _ hptlt]
        · have hlt : pos.1 < totInW := of_decide_eq_true hs
          have hex := prefSum_exists_run inLen hlt
          obtain ⟨hc, _, _, hpt, hptlt⟩ := hInEq pos hlt
          dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
          rw [hc, hpt, bitsToNat_natToBits B_v _ (hInCellLt _), bitsToNat_natToBits B_p _ hptlt]
      have hBoundE : ∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p := by
        intro c q hq
        have hlt : prefExt c + q < totExt := by have := prefSum_add_le extLen c; dsimp only [prefExt, totExt]; omega
        have hcap' : prefExt c + q < cap := lt_of_lt_of_le hlt hEE.1
        obtain ⟨_, _, _, hptlt⟩ := hExtEq ⟨prefExt c + q, hcap'⟩ hlt
        have hsp := Classical.choose_spec (prefSum_exists_run extLen hlt)
        have hceq : Classical.choose (prefSum_exists_run extLen hlt) = c :=
          prefSum_run_unique extLen hsp.1 hsp.2 (Nat.le_add_right _ _) (by dsimp only [prefExt] at hsp ⊢; omega)
        rw [hceq] at hptlt; simpa using hptlt
      have hBoundO : ∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p := by
        intro r q hq
        have hlt : prefOut r + q < totOut := by have := prefSum_add_le outLen r; dsimp only [prefOut, totOut]; omega
        have hcap' : prefOut r + q < cap := lt_of_lt_of_le hlt hEO.1
        obtain ⟨_, _, _, _, hptlt⟩ := hOutEq ⟨prefOut r + q, hcap'⟩ hlt
        have hsp := Classical.choose_spec (prefSum_exists_run outLen hlt)
        have hreq : Classical.choose (prefSum_exists_run outLen hlt) = r :=
          prefSum_run_unique outLen hsp.1 hsp.2 (Nat.le_add_right _ _) (by dsimp only [prefOut] at hsp ⊢; omega)
        rw [hreq] at hptlt; simpa using hptlt
      have hBoundI : ∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p := by
        intro r q hq
        have hlt : prefIn r + q < totInW := by have := prefSum_add_le inLen r; dsimp only [prefIn, totInW]; omega
        have hcap' : prefIn r + q < cap := lt_of_lt_of_le hlt hEI.1
        obtain ⟨_, _, _, _, hptlt⟩ := hInEq ⟨prefIn r + q, hcap'⟩ hlt
        have hsp := Classical.choose_spec (prefSum_exists_run inLen hlt)
        have hreq : Classical.choose (prefSum_exists_run inLen hlt) = r :=
          prefSum_run_unique inLen hsp.1 hsp.2 (Nat.le_add_right _ _) (by dsimp only [prefIn] at hsp ⊢; omega)
        rw [hreq] at hptlt; simpa using hptlt
      refine ⟨⟨hEE.1, hEO.1, hEI.1, hActE, hActO, hActI, hBoundE, hBoundO, hBoundI, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro s₁ s₂ hs₁ hs₂ hk
        exact hMat.1 s₁ s₂ (by rw [hActAW]; exact hs₁) (by rw [hActAW]; exact hs₂)
          (by rw [hKeyEq s₁ hs₁, hKeyEq s₂ hs₂, hk])
      · intro i hf
        refine ⟨?_, hBP i hf⟩
        dsimp only [keyRec]
        rw [show keyRecBit i = fun _ => false from funext fun b => hKP i b hf, bitsToNat_zero]
      · intro i hi ht
        have h1 := hAC ⟨i.1, by omega⟩ ht
        have h2 := hAL ⟨i.1, by omega⟩
        rw [h1.2] at h2
        have hlt : keyRec i < keyRec ⟨i.1 + 1, hi⟩ := by
          have hnot : ¬ (keyRec ⟨i.1 + 1, hi⟩ ≤ keyRec i) := of_decide_eq_false h2.symm
          omega
        exact ⟨h1.1, hlt⟩
      · intro s hs
        obtain ⟨i, hi, hk, hb⟩ := hMat.2.2.1 s (by rw [hActAW]; exact hs)
        exact ⟨i, hi, by rw [hk, hKeyEq s hs], hb⟩
      · intro i hi
        obtain ⟨s, hs, hk, hb⟩ := hMat.2.2.2 i hi
        rw [hActAW] at hs
        exact ⟨s, hs, by rw [← hKeyEq s hs, hk], hb⟩
      · funext v; cases v with
        | vZero => exact hz
        | vOne => exact ho
        | vExtCell pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totExt
          · rw [dif_pos hlt]; exact congrFun (hExtEq pos hlt).1 b
          · rw [dif_neg hlt]; have hp := hEE.2 pos; simp only [hlt, ↓reduceIte] at hp; exact hp.2.1 b
        | vExtOff pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totExt
          · rw [dif_pos hlt]; exact congrFun (hExtEq pos hlt).2.1 b
          · rw [dif_neg hlt]; have hp := hEE.2 pos; simp only [hlt, ↓reduceIte] at hp
            exact congrFun (bitsToNat_inj (hp.2.2.trans bitsToNat_zero.symm)) b
        | vExtPort pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totExt
          · rw [dif_pos hlt]; exact congrFun (hExtEq pos hlt).2.2.1 b
          · rw [dif_neg hlt]; have hp := hEE.2 pos; simp only [hlt, ↓reduceIte] at hp
            have hAdd := hAE pos; rw [if_neg (by rw [hp.1]; decide), hp.2.2, zero_add] at hAdd
            exact congrFun (bitsToNat_inj (hAdd.symm.trans bitsToNat_zero.symm)) b
        | vOutCell pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totOut
          · rw [dif_pos hlt]; exact congrFun (hOutEq pos hlt).1 b
          · rw [dif_neg hlt]; have hp := hEO.2 pos; simp only [hlt, ↓reduceIte] at hp; exact hp.2.1 b
        | vOutBase pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totOut
          · rw [dif_pos hlt]; exact congrFun (hOutEq pos hlt).2.1 b
          · rw [dif_neg hlt]; have hp := hEO.2 pos; simp only [hlt, ↓reduceIte] at hp; exact hp.2.2.1 b
        | vOutOff pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totOut
          · rw [dif_pos hlt]; exact congrFun (hOutEq pos hlt).2.2.1 b
          · rw [dif_neg hlt]; have hp := hEO.2 pos; simp only [hlt, ↓reduceIte] at hp
            exact congrFun (bitsToNat_inj (hp.2.2.2.trans bitsToNat_zero.symm)) b
        | vOutPort pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totOut
          · rw [dif_pos hlt]; exact congrFun (hOutEq pos hlt).2.2.2.1 b
          · rw [dif_neg hlt]; have hp := hEO.2 pos; simp only [hlt, ↓reduceIte] at hp
            have hBase0 : bitsToNat (fun q => assign (.vOutBase pos q)) = 0 := by
              rw [show (fun q => assign (.vOutBase pos q)) = fun _ => false from funext hp.2.2.1, bitsToNat_zero]
            have hAdd := hAO pos; rw [hBase0, hp.2.2.2, zero_add] at hAdd
            exact congrFun (bitsToNat_inj (hAdd.symm.trans bitsToNat_zero.symm)) b
        | vInCell pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totInW
          · rw [dif_pos hlt]; exact congrFun (hInEq pos hlt).1 b
          · rw [dif_neg hlt]; have hp := hEI.2 pos; simp only [hlt, ↓reduceIte] at hp; exact hp.2.1 b
        | vInBase pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totInW
          · rw [dif_pos hlt]; exact congrFun (hInEq pos hlt).2.1 b
          · rw [dif_neg hlt]; have hp := hEI.2 pos; simp only [hlt, ↓reduceIte] at hp; exact hp.2.2.1 b
        | vInOff pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totInW
          · rw [dif_pos hlt]; exact congrFun (hInEq pos hlt).2.2.1 b
          · rw [dif_neg hlt]; have hp := hEI.2 pos; simp only [hlt, ↓reduceIte] at hp
            exact congrFun (bitsToNat_inj (hp.2.2.2.trans bitsToNat_zero.symm)) b
        | vInPort pos b =>
          dsimp only [good]; by_cases hlt : pos.1 < totInW
          · rw [dif_pos hlt]; exact congrFun (hInEq pos hlt).2.2.2.1 b
          · rw [dif_neg hlt]; have hp := hEI.2 pos; simp only [hlt, ↓reduceIte] at hp
            have hBase0 : bitsToNat (fun q => assign (.vInBase pos q)) = 0 := by
              rw [show (fun q => assign (.vInBase pos q)) = fun _ => false from funext hp.2.2.1, bitsToNat_zero]
            have hAdd := hAI pos; rw [hBase0, hp.2.2.2, zero_add] at hAdd
            exact congrFun (bitsToNat_inj (hAdd.symm.trans bitsToNat_zero.symm)) b
        | vAdjLe i => exact hAL i
    · rintro ⟨⟨hELe, hOLe, hILe, hActE, hActO, hActI, hBdE, hBdO, hBdI, hInj, hPin, hMono, hAB, hBA⟩, rfl⟩ m
      cases m with
      | mZero => rw [heZero good, if_pos rfl]
      | mOne => rw [heOne good, if_pos rfl]
      | mKeyPin i b =>
        rw [heKeyPin good i b]; refine if_pos ?_
        intro hf
        have h0 : keyRec i = 0 := (hPin i hf).1
        exact congrFun (bitsToNat_inj (h0.trans bitsToNat_zero.symm)) b
      | mBitPin i => rw [heBitPin good i, if_pos (fun hf => (hPin i hf).2)]
      | mAdjLe i => rw [heAdjLe good i, if_pos rfl]
      | mAdjChk i =>
        rw [heAdjChk good i]; refine if_pos ?_; intro ht
        have hm := hMono ⟨i.1, by have := i.2; omega⟩ (by dsimp only; have := i.2; omega) ht
        refine ⟨hm.1, ?_⟩
        have hm2 := hm.2; dsimp only at hm2
        dsimp only [good]; exact decide_eq_false (by omega)
      | mExpExt =>
        rw [heExpE good rfl rfl]; refine if_pos ⟨hELe, fun pos => ?_⟩
        by_cases hlt : pos.1 < totExt
        · rw [if_pos hlt]
          have hsp := Classical.choose_spec (prefSum_exists_run extLen hlt)
          refine ⟨by rw [hActE pos]; simp [hlt], Classical.choose (prefSum_exists_run extLen hlt), hsp.1, hsp.2,
            funext fun b => by dsimp only [good]; rw [dif_pos hlt], ?_⟩
          have hf : (fun b => good (.vExtOff pos b)) =
              natToBits B_pos (pos.1 - prefExt (Classical.choose (prefSum_exists_run extLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hf, bitsToNat_natToBits B_pos _ (by omega)]
        · rw [if_neg hlt]
          refine ⟨by rw [hActE pos]; simp [hlt], fun b => by dsimp only [good]; rw [dif_neg hlt], ?_⟩
          have hf : (fun b => good (.vExtOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hf, bitsToNat_zero]
      | mExpOut =>
        rw [heExpO good]; refine if_pos ⟨hOLe, fun pos => ?_⟩
        by_cases hlt : pos.1 < totOut
        · rw [if_pos hlt]
          have hsp := Classical.choose_spec (prefSum_exists_run outLen hlt)
          refine ⟨by rw [hActO pos]; simp [hlt], Classical.choose (prefSum_exists_run outLen hlt), hsp.1, hsp.2,
            funext fun b => by dsimp only [good]; rw [dif_pos hlt],
            funext fun b => by dsimp only [good]; rw [dif_pos hlt], ?_⟩
          have hf : (fun b => good (.vOutOff pos b)) =
              natToBits B_pos (pos.1 - prefOut (Classical.choose (prefSum_exists_run outLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hf, bitsToNat_natToBits B_pos _ (by omega)]
        · rw [if_neg hlt]
          refine ⟨by rw [hActO pos]; simp [hlt],
            fun b => by dsimp only [good]; rw [dif_neg hlt],
            fun b => by dsimp only [good]; rw [dif_neg hlt], ?_⟩
          have hf : (fun b => good (.vOutOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hf, bitsToNat_zero]
      | mExpIn =>
        rw [heExpI good]; refine if_pos ⟨hILe, fun pos => ?_⟩
        by_cases hlt : pos.1 < totInW
        · rw [if_pos hlt]
          have hsp := Classical.choose_spec (prefSum_exists_run inLen hlt)
          refine ⟨by rw [hActI pos]; simp [hlt], Classical.choose (prefSum_exists_run inLen hlt), hsp.1, hsp.2,
            funext fun b => by dsimp only [good]; rw [dif_pos hlt],
            funext fun b => by dsimp only [good]; rw [dif_pos hlt], ?_⟩
          have hf : (fun b => good (.vInOff pos b)) =
              natToBits B_pos (pos.1 - prefIn (Classical.choose (prefSum_exists_run inLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hf, bitsToNat_natToBits B_pos _ (by omega)]
        · rw [if_neg hlt]
          refine ⟨by rw [hActI pos]; simp [hlt],
            fun b => by dsimp only [good]; rw [dif_neg hlt],
            fun b => by dsimp only [good]; rw [dif_neg hlt], ?_⟩
          have hf : (fun b => good (.vInOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hf, bitsToNat_zero]
      | mAddExt pos =>
        rw [heAddExt good pos rfl]; refine if_pos ?_
        by_cases hlt : pos.1 < totExt
        · rw [if_pos (by rw [hActE pos]; simp [hlt])]
          have hsp := Classical.choose_spec (prefSum_exists_run extLen hlt)
          have hfo : (fun b => good (.vExtOff pos b)) =
              natToBits B_pos (pos.1 - prefExt (Classical.choose (prefSum_exists_run extLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          have hfp : (fun b => good (.vExtPort pos b)) =
              natToBits B_p (W_hdr + (pos.1 - prefExt (Classical.choose (prefSum_exists_run extLen hlt)))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hfo, hfp, bitsToNat_natToBits B_pos _ (by omega),
              bitsToNat_natToBits B_p _ (hBdE (Classical.choose (prefSum_exists_run extLen hlt)) _ (by
                rcases hsp with ⟨h1, h2⟩; dsimp only [prefExt] at h1 h2 ⊢; omega))]
        · rw [if_neg (by rw [hActE pos]; simp [hlt])]
          have hfo : (fun b => good (.vExtOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          have hfp : (fun b => good (.vExtPort pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hfo, hfp, bitsToNat_zero, bitsToNat_zero, zero_add]
      | mAddOut pos =>
        rw [heAddOut good pos rfl]; refine if_pos ?_
        by_cases hlt : pos.1 < totOut
        · have hsp := Classical.choose_spec (prefSum_exists_run outLen hlt)
          have hfb : (fun b => good (.vOutBase pos b)) =
              natToBits B_p (outBase (Classical.choose (prefSum_exists_run outLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          have hfo : (fun b => good (.vOutOff pos b)) =
              natToBits B_pos (pos.1 - prefOut (Classical.choose (prefSum_exists_run outLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          have hfp : (fun b => good (.vOutPort pos b)) =
              natToBits B_p (outBase (Classical.choose (prefSum_exists_run outLen hlt)) +
                (pos.1 - prefOut (Classical.choose (prefSum_exists_run outLen hlt)))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hfb, hfo, hfp, bitsToNat_natToBits B_p _ (hOutBaseLt _),
              bitsToNat_natToBits B_pos _ (by omega),
              bitsToNat_natToBits B_p _ (hBdO _ _ (by dsimp only [prefOut] at hsp ⊢; omega))]
        · have hfb : (fun b => good (.vOutBase pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          have hfo : (fun b => good (.vOutOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          have hfp : (fun b => good (.vOutPort pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hfb, hfo, hfp, bitsToNat_zero, bitsToNat_zero, zero_add]
      | mAddIn pos =>
        rw [heAddIn good pos rfl]; refine if_pos ?_
        by_cases hlt : pos.1 < totInW
        · have hsp := Classical.choose_spec (prefSum_exists_run inLen hlt)
          have hfb : (fun b => good (.vInBase pos b)) =
              natToBits B_p (inBase (Classical.choose (prefSum_exists_run inLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          have hfo : (fun b => good (.vInOff pos b)) =
              natToBits B_pos (pos.1 - prefIn (Classical.choose (prefSum_exists_run inLen hlt))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          have hfp : (fun b => good (.vInPort pos b)) =
              natToBits B_p (inBase (Classical.choose (prefSum_exists_run inLen hlt)) +
                (pos.1 - prefIn (Classical.choose (prefSum_exists_run inLen hlt)))) :=
            funext fun b => by dsimp only [good]; rw [dif_pos hlt]
          rw [hfb, hfo, hfp, bitsToNat_natToBits B_p _ (hInBaseLt _),
              bitsToNat_natToBits B_pos _ (by omega),
              bitsToNat_natToBits B_p _ (hBdI _ _ (by dsimp only [prefIn] at hsp ⊢; omega))]
        · have hfb : (fun b => good (.vInBase pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          have hfo : (fun b => good (.vInOff pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          have hfp : (fun b => good (.vInPort pos b)) = fun _ => false :=
            funext fun b => by dsimp only [good]; rw [dif_neg hlt]
          rw [hfb, hfo, hfp, bitsToNat_zero, bitsToNat_zero, zero_add]
      | mMatch =>
        rw [heMatch good rfl rfl]; refine if_pos ?_
        have hActAW : actA_w = srcAct := by
          funext s; rcases s with ⟨c, j⟩ | pos | pos | pos
          · rfl
          · exact hActE pos
          · exact hActO pos
          · exact hActI pos
        have hKeyAW : ∀ s, srcAct s = true → keyA_w good s = srcKey s := by
          intro s hs; rcases s with ⟨c, j⟩ | pos | pos | pos
          · rfl
          · have hlt : pos.1 < totExt := of_decide_eq_true hs
            have hex := prefSum_exists_run extLen hlt
            have hsp := Classical.choose_spec hex
            dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
            have hfc : (fun b => good (.vExtCell pos b)) = natToBits B_v (Classical.choose hex).1 :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            have hfp : (fun b => good (.vExtPort pos b)) =
                natToBits B_p (W_hdr + (pos.1 - prefExt (Classical.choose hex))) :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            rw [hfc, hfp, bitsToNat_natToBits B_v _ (lt_of_lt_of_le (Classical.choose hex).2 hTv),
                bitsToNat_natToBits B_p _ (hBdE (Classical.choose hex) _ (by
                  rcases hsp with ⟨h1, h2⟩; dsimp only [prefExt] at h1 h2 ⊢; omega))]
          · have hlt : pos.1 < totOut := of_decide_eq_true hs
            have hex := prefSum_exists_run outLen hlt
            have hsp := Classical.choose_spec hex
            dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
            have hfc : (fun b => good (.vOutCell pos b)) = natToBits B_v (outCell (Classical.choose hex)) :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            have hfp : (fun b => good (.vOutPort pos b)) =
                natToBits B_p (outBase (Classical.choose hex) + (pos.1 - prefOut (Classical.choose hex))) :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            rw [hfc, hfp, bitsToNat_natToBits B_v _ (hOutCellLt _),
                bitsToNat_natToBits B_p _ (hBdO _ _ (by dsimp only [prefOut] at hsp ⊢; omega))]
          · have hlt : pos.1 < totInW := of_decide_eq_true hs
            have hex := prefSum_exists_run inLen hlt
            have hsp := Classical.choose_spec hex
            dsimp only [keyA_w, srcKey]; rw [dif_pos hex]
            have hfc : (fun b => good (.vInCell pos b)) = natToBits B_v (inCell (Classical.choose hex)) :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            have hfp : (fun b => good (.vInPort pos b)) =
                natToBits B_p (inBase (Classical.choose hex) + (pos.1 - prefIn (Classical.choose hex))) :=
              funext fun b => by dsimp only [good]; rw [dif_pos hlt]
            rw [hfc, hfp, bitsToNat_natToBits B_v _ (hInCellLt _),
                bitsToNat_natToBits B_p _ (hBdI _ _ (by dsimp only [prefIn] at hsp ⊢; omega))]
        have hStrictB : ∀ i j : Fin cap, i.1 < j.1 → actRec j = true → keyRec i < keyRec j := by
          intro i j hij hj
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
          induction d generalizing j with
          | zero =>
            have hlt : i.1 + 1 < cap := by omega
            have hjEq : j = ⟨i.1 + 1, hlt⟩ := Fin.ext (by omega)
            rw [hjEq] at hj ⊢; exact (hMono i hlt hj).2
          | succ d ih =>
            have hlt : i.1 + 1 + d + 1 < cap := by omega
            have hjEq : j = ⟨i.1 + 1 + d + 1, hlt⟩ := Fin.ext (by omega)
            rw [hjEq] at hj ⊢
            have hst := hMono ⟨i.1 + 1 + d, by omega⟩ hlt hj
            exact lt_trans (ih ⟨i.1 + 1 + d, by omega⟩ (by dsimp only; omega) hst.1 rfl) hst.2
        refine ⟨fun s₁ s₂ hs₁ hs₂ hk => ?_, fun i₁ i₂ hi₁ hi₂ hk => ?_, fun s hs => ?_, fun i hi => ?_⟩
        · rw [hActAW] at hs₁ hs₂; exact hInj s₁ s₂ hs₁ hs₂ (by rw [← hKeyAW s₁ hs₁, ← hKeyAW s₂ hs₂, hk])
        · by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have := hStrictB i₁ i₂ hlt hi₂; omega
          · have := hStrictB i₂ i₁ hgt hi₁; omega
        · rw [hActAW] at hs
          obtain ⟨i, hi, hk, hb⟩ := hAB s hs
          exact ⟨i, hi, by rw [hk, ← hKeyAW s hs], hb⟩
        · obtain ⟨s, hs, hk, hb⟩ := hBA i hi
          exact ⟨s, by rw [hActAW]; exact hs, by rw [hKeyAW s hs, hk], hb⟩
  rw [Finset.sum_congr rfl fun assign _ => hModTerm assign]
  by_cases hT : targetProp
  · rw [if_pos hT]
    have hterm : ∀ assign, (if targetProp ∧ assign = good then (1 : K) else 0) =
        if assign = good then 1 else 0 := fun assign => by
      by_cases h : assign = good
      · rw [if_pos ⟨hT, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    exact sum_ite_eq_val good (1 : K)
  · rw [if_neg hT]
    exact Finset.sum_eq_zero fun assign _ => if_neg (fun h => hT h.1)

private lemma decode_exp_eval_single {K : Type} [Field K] (R cap B_pos B_v : ℕ)
    (N_exp : TensorNet K (R * (B_pos + B_v) + cap * (1 + B_v + B_pos)))
    (hExpE : ∀ y : Fin (R * (B_pos + B_v) + cap * (1 + B_v + B_pos)) → Bool,
      let len (r : Fin R) : ℕ :=
        bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + B_v) + b.1, by
          have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let tag (r : Fin R) (b : Fin B_v) : Bool :=
        y ⟨r.1 * (B_pos + B_v) + B_pos + b.1, by
          have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let actO (pos : Fin cap) : Bool :=
        y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos), by
          have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let tagO (pos : Fin cap) (b : Fin B_v) : Bool :=
        y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1, by
          have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let offO (pos : Fin cap) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1, by
            have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pref (r : Fin R) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r'
      let tot : ℕ := ∑ r : Fin R, len r
      N_exp.eval y =
        if tot ≤ cap ∧
           ∀ pos : Fin cap,
             if pos.1 < tot then
               actO pos = true ∧
               ∃ r : Fin R, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧
                 tagO pos = tag r ∧ offO pos = pos.1 - pref r
             else actO pos = false ∧ (∀ b : Fin B_v, tagO pos b = false) ∧ offO pos = 0
        then 1 else 0)
    (len : Fin R → ℕ) (tag : Fin R → Fin B_v → Bool)
    (actO : Fin cap → Bool) (tagO : Fin cap → Fin B_v → Bool) (offOBits : Fin cap → Fin B_pos → Bool)
    (y : Fin (R * (B_pos + B_v) + cap * (1 + B_v + B_pos)) → Bool)
    (h1 : ∀ r : Fin R, (bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + B_v) + b.1, by
      have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩) = len r)
    (h2 : ∀ (r : Fin R) (b : Fin B_v), y ⟨r.1 * (B_pos + B_v) + B_pos + b.1, by
      have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = tag r b)
    (h3 : ∀ pos : Fin cap, y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos), by
      have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = actO pos)
    (h4 : ∀ (pos : Fin cap) (b : Fin B_v), y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1, by
      have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = tagO pos b)
    (h5 : ∀ (pos : Fin cap) (b : Fin B_pos), y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1, by
      have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = offOBits pos b) :
    let pref (r : Fin R) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r'
    let tot : ℕ := ∑ r : Fin R, len r
    N_exp.eval y =
      if tot ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < tot then
             actO pos = true ∧
             ∃ r : Fin R, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧
               tagO pos = tag r ∧ bitsToNat (offOBits pos) = pos.1 - pref r
           else actO pos = false ∧ (∀ b : Fin B_v, tagO pos b = false) ∧ bitsToNat (offOBits pos) = 0
      then 1 else 0 := by
  let P (l : Fin R → ℕ) (tg : Fin R → Fin B_v → Bool)
      (ac : Fin cap → Bool) (tgO : Fin cap → Fin B_v → Bool) (ofO : Fin cap → ℕ) : K :=
    let pf (r : Fin R) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), l r'
    let tl : ℕ := ∑ r : Fin R, l r
    if tl ≤ cap ∧
       ∀ pos : Fin cap,
         if pos.1 < tl then
           ac pos = true ∧
           ∃ r : Fin R, pf r ≤ pos.1 ∧ pos.1 < pf r + l r ∧
             tgO pos = tg r ∧ ofO pos = pos.1 - pf r
         else ac pos = false ∧ (∀ b : Fin B_v, tgO pos b = false) ∧ ofO pos = 0
    then 1 else 0
  have hE : N_exp.eval y = P
      (fun r => bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + B_v) + b.1, by
        have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
      (fun r b => y ⟨r.1 * (B_pos + B_v) + B_pos + b.1, by
        have h1 : (r.1 + 1) * (B_pos + B_v) ≤ R * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
      (fun pos => y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos), by
        have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
      (fun pos b => y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1, by
        have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩)
      (fun pos => bitsToNat fun b : Fin B_pos =>
        y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1, by
          have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩) :=
    hExpE y
  have h5' : (fun pos : Fin cap => bitsToNat fun b : Fin B_pos =>
        y ⟨R * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1, by
          have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩) =
      (fun pos => bitsToNat (offOBits pos)) :=
    funext fun pos => congrArg bitsToNat (funext fun b => h5 pos b)
  rw [hE, funext h1, funext₂ h2, funext h3, funext₂ h4, h5']

private lemma decode_exp_eval_pair {K : Type} [Field K] (R cap B_pos B_v B_p : ℕ)
    (N_exp : TensorNet K (R * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)))
    (hExpE : ∀ y : Fin (R * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)) → Bool,
      let len (r : Fin R) : ℕ :=
        bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + (B_v + B_p)) + b.1, by
          have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let tag (r : Fin R) (b : Fin (B_v + B_p)) : Bool :=
        y ⟨r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1, by
          have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let actO (pos : Fin cap) : Bool :=
        y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos), by
          have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let tagO (pos : Fin cap) (b : Fin (B_v + B_p)) : Bool :=
        y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1, by
          have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let offO (pos : Fin cap) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1, by
            have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pref (r : Fin R) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r'
      let tot : ℕ := ∑ r : Fin R, len r
      N_exp.eval y =
        if tot ≤ cap ∧
           ∀ pos : Fin cap,
             if pos.1 < tot then
               actO pos = true ∧
               ∃ r : Fin R, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧
                 tagO pos = tag r ∧ offO pos = pos.1 - pref r
             else actO pos = false ∧ (∀ b : Fin (B_v + B_p), tagO pos b = false) ∧ offO pos = 0
        then 1 else 0)
    (len : Fin R → ℕ) (cell : Fin R → ℕ) (base : Fin R → ℕ)
    (actO : Fin cap → Bool) (cellO : Fin cap → Fin B_v → Bool) (baseO : Fin cap → Fin B_p → Bool)
    (offOBits : Fin cap → Fin B_pos → Bool)
    (y : Fin (R * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)) → Bool)
    (h1 : ∀ r : Fin R, (bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + (B_v + B_p)) + b.1, by
      have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩) = len r)
    (h2 : ∀ (r : Fin R) (b : Fin (B_v + B_p)), y ⟨r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1, by
      have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ =
      if hb : b.1 < B_v then natToBits B_v (cell r) ⟨b.1, hb⟩ else natToBits B_p (base r) ⟨b.1 - B_v, by omega⟩)
    (h3 : ∀ pos : Fin cap, y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos), by
      have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = actO pos)
    (h4 : ∀ (pos : Fin cap) (b : Fin (B_v + B_p)), y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1, by
      have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ =
      if hb : b.1 < B_v then cellO pos ⟨b.1, hb⟩ else baseO pos ⟨b.1 - B_v, by omega⟩)
    (h5 : ∀ (pos : Fin cap) (b : Fin B_pos), y ⟨R * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1, by
      have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = offOBits pos b) :
    let pref (r : Fin R) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r'
    let tot : ℕ := ∑ r : Fin R, len r
    N_exp.eval y =
      if tot ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < tot then
             actO pos = true ∧
             ∃ r : Fin R, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧
               cellO pos = natToBits B_v (cell r) ∧
               baseO pos = natToBits B_p (base r) ∧
               bitsToNat (offOBits pos) = pos.1 - pref r
           else
             actO pos = false ∧
             (∀ b : Fin B_v, cellO pos b = false) ∧
             (∀ b : Fin B_p, baseO pos b = false) ∧
             bitsToNat (offOBits pos) = 0
      then 1 else 0 := by
  have hS := decode_exp_eval_single R cap B_pos (B_v + B_p) N_exp hExpE len
    (fun r b => if hb : b.1 < B_v then natToBits B_v (cell r) ⟨b.1, hb⟩ else natToBits B_p (base r) ⟨b.1 - B_v, by omega⟩)
    actO
    (fun pos b => if hb : b.1 < B_v then cellO pos ⟨b.1, hb⟩ else baseO pos ⟨b.1 - B_v, by omega⟩)
    offOBits y h1 h2 h3 h4 h5
  rw [hS]
  congr 1; apply propext
  refine and_congr_right fun _ => forall_congr' fun pos => ?_
  split_ifs
  · refine and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hfeq, hoff⟩
      refine ⟨funext fun b => ?_, funext fun b => ?_, hoff⟩
      · have := congrFun hfeq ⟨b.1, by omega⟩; simpa [b.2] using this
      · have := congrFun hfeq ⟨B_v + b.1, by omega⟩
        have hnot : ¬ (B_v + b.1 < B_v) := by omega
        have hsub : B_v + b.1 - B_v = b.1 := by omega
        simpa [hnot, hsub] using this
    · rintro ⟨hc, hb, hoff⟩
      refine ⟨funext fun b => ?_, hoff⟩
      by_cases hlt : b.1 < B_v
      · simp only [hlt, ↓reduceDIte]; exact congrFun hc ⟨b.1, hlt⟩
      · simp only [hlt, ↓reduceDIte]; exact congrFun hb ⟨b.1 - B_v, by omega⟩
  · refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h, hoff⟩
      refine ⟨fun b => by simpa [b.2] using h ⟨b.1, by omega⟩,
              fun b => by
                have hnot : ¬ (B_v + b.1 < B_v) := by omega
                have hsub : B_v + b.1 - B_v = b.1 := by omega
                simpa [hnot, hsub] using h ⟨B_v + b.1, by omega⟩, hoff⟩
    · rintro ⟨hc, hb, hoff⟩
      refine ⟨fun b => ?_, hoff⟩
      by_cases hlt : b.1 < B_v
      · simp only [hlt, ↓reduceDIte]; exact hc ⟨b.1, hlt⟩
      · simp only [hlt, ↓reduceDIte]; exact hb ⟨b.1 - B_v, by omega⟩

private lemma decode_match_eval {K : Type} [Field K] (T_cells W_hdr cap B_v B_p : ℕ)
    (N_mat : TensorNet K (((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1)))
    (hMatE : ∀ y : Fin (((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1)) → Bool,
      let N_A := T_cells * W_hdr + 3 * cap
      let aA (a : Fin N_A) : Bool := y ⟨a.1 * (1 + (B_v + B_p) + 1), by
        have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      let kA (a : Fin N_A) : ℕ := bitsToNat fun b : Fin (B_v + B_p) =>
        y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1, by
          have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      let vA (a : Fin N_A) (b : Fin 1) : Bool :=
        y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
          have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      let aB (i : Fin cap) : Bool := y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1), by
        have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      let kB (i : Fin cap) : ℕ := bitsToNat fun b : Fin (B_v + B_p) =>
        y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1, by
          have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      let vB (i : Fin cap) (b : Fin 1) : Bool :=
        y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
          have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩
      N_mat.eval y =
        if (∀ a₁ a₂ : Fin N_A, aA a₁ = true → aA a₂ = true → kA a₁ = kA a₂ → a₁ = a₂) ∧
           (∀ i₁ i₂ : Fin cap, aB i₁ = true → aB i₂ = true → kB i₁ = kB i₂ → i₁ = i₂) ∧
           (∀ a : Fin N_A, aA a = true → ∃ i : Fin cap, aB i = true ∧ kB i = kA a ∧ vB i = vA a) ∧
           (∀ i : Fin cap, aB i = true → ∃ a : Fin N_A, aA a = true ∧ kA a = kB i ∧ vA a = vB i)
        then 1 else 0)
    (actA_w : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool)
    (keyA_w : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ)
    (srcBit : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool)
    (actRec : Fin cap → Bool) (keyRec : Fin cap → ℕ) (bitRec : Fin cap → Bool)
    (y : Fin (((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1)) → Bool)
    (h1 : ∀ a : Fin (T_cells * W_hdr + 3 * cap), y ⟨a.1 * (1 + (B_v + B_p) + 1), by
      have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = actA_w (sideAEquiv T_cells W_hdr cap a))
    (h2 : ∀ a : Fin (T_cells * W_hdr + 3 * cap), (bitsToNat fun b : Fin (B_v + B_p) => y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1, by
      have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩) = keyA_w (sideAEquiv T_cells W_hdr cap a))
    (h3 : ∀ (a : Fin (T_cells * W_hdr + 3 * cap)) (b : Fin 1), y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
      have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = srcBit (sideAEquiv T_cells W_hdr cap a))
    (h4 : ∀ i : Fin cap, y ⟨((T_cells * W_hdr + 3 * cap) + i.1) * (1 + (B_v + B_p) + 1), by
      have h1 : ((T_cells * W_hdr + 3 * cap) + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = actRec i)
    (h5 : ∀ i : Fin cap, (bitsToNat fun b : Fin (B_v + B_p) => y ⟨((T_cells * W_hdr + 3 * cap) + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1, by
      have h1 : ((T_cells * W_hdr + 3 * cap) + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩) = keyRec i)
    (h6 : ∀ (i : Fin cap) (b : Fin 1), y ⟨((T_cells * W_hdr + 3 * cap) + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
      have h1 : ((T_cells * W_hdr + 3 * cap) + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ ((T_cells * W_hdr + 3 * cap) + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; omega⟩ = bitRec i) :
    N_mat.eval y =
      if (∀ s₁ s₂, actA_w s₁ = true → actA_w s₂ = true → keyA_w s₁ = keyA_w s₂ → s₁ = s₂) ∧
         (∀ i₁ i₂ : Fin cap, actRec i₁ = true → actRec i₂ = true → keyRec i₁ = keyRec i₂ → i₁ = i₂) ∧
         (∀ s, actA_w s = true → ∃ i : Fin cap, actRec i = true ∧ keyRec i = keyA_w s ∧ bitRec i = srcBit s) ∧
         (∀ i : Fin cap, actRec i = true → ∃ s, actA_w s = true ∧ keyA_w s = keyRec i ∧ srcBit s = bitRec i)
      then 1 else 0 := by
  let N_A := T_cells * W_hdr + 3 * cap
  let P (aA : Fin N_A → Bool) (kA : Fin N_A → ℕ) (vA : Fin N_A → Fin 1 → Bool)
      (aB : Fin cap → Bool) (kB : Fin cap → ℕ) (vB : Fin cap → Fin 1 → Bool) : K :=
    if (∀ a₁ a₂ : Fin N_A, aA a₁ = true → aA a₂ = true → kA a₁ = kA a₂ → a₁ = a₂) ∧
       (∀ i₁ i₂ : Fin cap, aB i₁ = true → aB i₂ = true → kB i₁ = kB i₂ → i₁ = i₂) ∧
       (∀ a : Fin N_A, aA a = true → ∃ i : Fin cap, aB i = true ∧ kB i = kA a ∧ vB i = vA a) ∧
       (∀ i : Fin cap, aB i = true → ∃ a : Fin N_A, aA a = true ∧ kA a = kB i ∧ vA a = vB i)
    then 1 else 0
  have hE : N_mat.eval y = P
      (fun a => y ⟨a.1 * (1 + (B_v + B_p) + 1), by
        have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩)
      (fun a => bitsToNat fun b : Fin (B_v + B_p) => y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1, by
        have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩)
      (fun a b => y ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
        have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩)
      (fun i => y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1), by
        have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩)
      (fun i => bitsToNat fun b : Fin (B_v + B_p) => y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1, by
        have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩)
      (fun i b => y ⟨(N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1, by
        have h1 : (N_A + i.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [N_A] at h1 ⊢; omega⟩) :=
    hMatE y
  rw [hE, funext h1, funext h2, funext₂ h3, funext h4, funext h5, funext₂ h6]
  dsimp only [P]; congr 1; apply propext
  let eqv := sideAEquiv T_cells W_hdr cap
  constructor
  · rintro ⟨haI, hbI, hAB, hBA⟩
    refine ⟨fun s₁ s₂ hs₁ hs₂ hk => ?_, hbI, fun s hs => ?_, fun i hi => ?_⟩
    · have h1 := haI (eqv.symm s₁) (eqv.symm s₂) (by simpa [eqv] using hs₁) (by simpa [eqv] using hs₂)
        (by simpa [eqv] using hk)
      exact eqv.symm.injective h1
    · obtain ⟨i, hi, hk, hv⟩ := hAB (eqv.symm s) (by simpa [eqv] using hs)
      exact ⟨i, hi, by simpa [eqv] using hk, by simpa [eqv] using congrFun hv 0⟩
    · obtain ⟨a, ha, hk, hv⟩ := hBA i hi
      exact ⟨eqv a, ha, hk, congrFun hv 0⟩
  · rintro ⟨hsI, hbI, hAB, hBA⟩
    refine ⟨fun a₁ a₂ ha₁ ha₂ hk => eqv.injective (hsI (eqv a₁) (eqv a₂) ha₁ ha₂ hk),
            hbI, fun a ha => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, hk, hv⟩ := hAB (eqv a) ha
      exact ⟨i, hi, hk, funext fun _ => hv⟩
    · obtain ⟨s, hs, hk, hv⟩ := hBA i hi
      exact ⟨eqv.symm s, by simpa [eqv] using hs, by simpa [eqv] using hk,
        funext fun _ => by simpa [eqv] using hv⟩

private lemma decode_add_eval {K : Type} [Field K] (B_add : ℕ) (N_add : TensorNet K (3 * B_add))
    (xA : Fin (3 * B_add) → Bool) (a b c : ℕ)
    (hE : N_add.eval xA =
      if bitsToNat (fun i : Fin B_add => xA ⟨i.1, by omega⟩) +
         bitsToNat (fun i : Fin B_add => xA ⟨B_add + i.1, by omega⟩) =
         bitsToNat (fun i : Fin B_add => xA ⟨2 * B_add + i.1, by omega⟩)
      then 1 else 0)
    (ha : bitsToNat (fun i : Fin B_add => xA ⟨i.1, by omega⟩) = a)
    (hb : bitsToNat (fun i : Fin B_add => xA ⟨B_add + i.1, by omega⟩) = b)
    (hc : bitsToNat (fun i : Fin B_add => xA ⟨2 * B_add + i.1, by omega⟩) = c) :
    N_add.eval xA = if a + b = c then 1 else 0 := by
  rw [hE, ha, hb, hc]

private def asmArity (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ) :
    AsmMod cap B_v B_p → ℕ
  | .mZero => 1
  | .mOne => 1
  | .mExpExt => T_cells * (B_pos + B_v) + cap * (1 + B_v + B_pos)
  | .mExpOut => R_out * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)
  | .mExpIn => R_in * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)
  | .mAddExt _ => 3 * (max B_p B_pos + 1)
  | .mAddOut _ => 3 * (max B_p B_pos + 1)
  | .mAddIn _ => 3 * (max B_p B_pos + 1)
  | .mKeyPin _ _ => 2
  | .mBitPin _ => 2
  | .mAdjLe _ => 2 * (B_v + B_p) + 1
  | .mAdjChk _ => 3
  | .mMatch => (T_cells * W_hdr + 3 * cap + cap) * (1 + (B_v + B_p) + 1)

private noncomputable def asmWire (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ) :
    ∀ m : AsmMod cap B_v B_p,
      Fin (asmArity T_cells W_hdr R_out R_in cap B_v B_p B_pos m) →
        AsmVar cap B_v B_p B_pos ⊕
          Fin (T_cells * (1 + W_hdr) + (T_cells * B_pos + 2 * cap) +
               (R_out * (B_pos + B_v + B_p) + 2 * cap) +
               (R_in * (B_pos + B_v + B_p) + 2 * cap) +
               cap * (1 + (B_v + B_p) + 1)) := fun m =>
  let hdrSecW : ℕ := T_cells * (1 + W_hdr)
  let extSecW : ℕ := T_cells * B_pos + 2 * cap
  let outRunW : ℕ := B_pos + B_v + B_p
  let outSecW : ℕ := R_out * outRunW + 2 * cap
  let inRunW : ℕ := B_pos + B_v + B_p
  let inSecW : ℕ := R_in * inRunW + 2 * cap
  let recW : ℕ := 1 + (B_v + B_p) + 1
  let B_add : ℕ := max B_p B_pos + 1
  let expERunW : ℕ := B_pos + B_v
  let expEBufW : ℕ := 1 + B_v + B_pos
  let expORunW : ℕ := B_pos + (B_v + B_p)
  let expOBufW : ℕ := 1 + (B_v + B_p) + B_pos
  let mRecW : ℕ := 1 + (B_v + B_p) + 1
  match m with
  | .mZero => fun _ => Sum.inl .vZero
  | .mOne => fun _ => Sum.inl .vOne
  | .mExpExt => fun p =>
      if h1 : p.1 < T_cells * expERunW then
        have hpos : 0 < expERunW := by
          by_contra h; push Not at h
          have : expERunW = 0 := by omega
          rw [this, mul_zero] at h1; omega
        let c : Fin T_cells := ⟨p.1 / expERunW, Nat.div_lt_of_lt_mul (mul_comm T_cells expERunW ▸ h1)⟩
        let off := p.1 % expERunW
        if h2 : off < B_pos then
          Sum.inr ⟨hdrSecW + c.1 * B_pos + off, by
            have hm : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW] at hm ⊢; omega⟩
        else
          if Nat.testBit (p.1 / expERunW) (off - B_pos) then Sum.inl .vOne else Sum.inl .vZero
      else
        let rem := p.1 - T_cells * expERunW
        let pos : Fin cap := ⟨rem / expEBufW, by
          have hlt : rem < cap * expEBufW := by have := p.2; dsimp only [asmArity] at this; dsimp only [rem, expERunW, expEBufW] at h1 ⊢; omega
          exact Nat.div_lt_of_lt_mul (mul_comm cap expEBufW ▸ hlt)⟩
        let off := rem % expEBufW
        if h2 : off = 0 then Sum.inr ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [hdrSecW, extSecW]; omega⟩
        else if h3 : off < 1 + B_v then Sum.inl (.vExtCell pos ⟨off - 1, by omega⟩)
        else Sum.inl (.vExtOff pos ⟨off - 1 - B_v, by
          have hlt : off < expEBufW := Nat.mod_lt _ (by dsimp only [expEBufW]; omega)
          dsimp only [expEBufW] at hlt; omega⟩)
  | .mExpOut => fun p =>
      if h1 : p.1 < R_out * expORunW then
        Sum.inr ⟨hdrSecW + extSecW + p.1, by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, expORunW] at h1 ⊢
          have hrw : R_out * (B_pos + (B_v + B_p)) = R_out * (B_pos + B_v + B_p) := by ring
          omega⟩
      else
        let rem := p.1 - R_out * expORunW
        let pos : Fin cap := ⟨rem / expOBufW, by
          have hlt : rem < cap * expOBufW := by have := p.2; dsimp only [asmArity] at this; dsimp only [rem, expORunW, expOBufW] at h1 ⊢; omega
          exact Nat.div_lt_of_lt_mul (mul_comm cap expOBufW ▸ hlt)⟩
        let off := rem % expOBufW
        if h2 : off = 0 then
          Sum.inr ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW]; omega⟩
        else if h3 : off < 1 + B_v then Sum.inl (.vOutCell pos ⟨off - 1, by omega⟩)
        else if h4 : off < 1 + B_v + B_p then Sum.inl (.vOutBase pos ⟨off - 1 - B_v, by omega⟩)
        else Sum.inl (.vOutOff pos ⟨off - 1 - B_v - B_p, by
          have hlt : off < expOBufW := Nat.mod_lt _ (by dsimp only [expOBufW]; omega)
          dsimp only [expOBufW] at hlt; omega⟩)
  | .mExpIn => fun p =>
      if h1 : p.1 < R_in * expORunW then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + p.1, by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, expORunW] at h1 ⊢
          have hrw : R_in * (B_pos + (B_v + B_p)) = R_in * (B_pos + B_v + B_p) := by ring
          omega⟩
      else
        let rem := p.1 - R_in * expORunW
        let pos : Fin cap := ⟨rem / expOBufW, by
          have hlt : rem < cap * expOBufW := by have := p.2; dsimp only [asmArity] at this; dsimp only [rem, expORunW, expOBufW] at h1 ⊢; omega
          exact Nat.div_lt_of_lt_mul (mul_comm cap expOBufW ▸ hlt)⟩
        let off := rem % expOBufW
        if h2 : off = 0 then
          Sum.inr ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW]; omega⟩
        else if h3 : off < 1 + B_v then Sum.inl (.vInCell pos ⟨off - 1, by omega⟩)
        else if h4 : off < 1 + B_v + B_p then Sum.inl (.vInBase pos ⟨off - 1 - B_v, by omega⟩)
        else Sum.inl (.vInOff pos ⟨off - 1 - B_v - B_p, by
          have hlt : off < expOBufW := Nat.mod_lt _ (by dsimp only [expOBufW]; omega)
          dsimp only [expOBufW] at hlt; omega⟩)
  | .mAddExt pos => fun p =>
      if h1 : p.1 < B_add then
        if Nat.testBit W_hdr p.1 then
          Sum.inr ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [hdrSecW, extSecW]; omega⟩
        else Sum.inl .vZero
      else if h2 : p.1 < 2 * B_add then
        let idx := p.1 - B_add
        if hi : idx < B_pos then Sum.inl (.vExtOff pos ⟨idx, hi⟩) else Sum.inl .vZero
      else
        let idx := p.1 - 2 * B_add
        if hi : idx < B_p then Sum.inl (.vExtPort pos ⟨idx, hi⟩) else Sum.inl .vZero
  | .mAddOut pos => fun p =>
      if h1 : p.1 < B_add then
        if hi : p.1 < B_p then Sum.inl (.vOutBase pos ⟨p.1, hi⟩) else Sum.inl .vZero
      else if h2 : p.1 < 2 * B_add then
        let idx := p.1 - B_add
        if hi : idx < B_pos then Sum.inl (.vOutOff pos ⟨idx, hi⟩) else Sum.inl .vZero
      else
        let idx := p.1 - 2 * B_add
        if hi : idx < B_p then Sum.inl (.vOutPort pos ⟨idx, hi⟩) else Sum.inl .vZero
  | .mAddIn pos => fun p =>
      if h1 : p.1 < B_add then
        if hi : p.1 < B_p then Sum.inl (.vInBase pos ⟨p.1, hi⟩) else Sum.inl .vZero
      else if h2 : p.1 < 2 * B_add then
        let idx := p.1 - B_add
        if hi : idx < B_pos then Sum.inl (.vInOff pos ⟨idx, hi⟩) else Sum.inl .vZero
      else
        let idx := p.1 - 2 * B_add
        if hi : idx < B_p then Sum.inl (.vInPort pos ⟨idx, hi⟩) else Sum.inl .vZero
  | .mKeyPin i b => fun p =>
      if p.1 = 0 then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + b.1, by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
  | .mBitPin i => fun p =>
      if p.1 = 0 then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (B_v + B_p), by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
  | .mAdjLe i => fun p =>
      if h1 : p.1 < B_v + B_p then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + (i.1 + 1) * recW + 1 + p.1, by
          have hm : ((i.1 + 1) + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else if h2 : p.1 < 2 * (B_v + B_p) then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (p.1 - (B_v + B_p)), by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else Sum.inl (.vAdjLe i)
  | .mAdjChk i => fun p =>
      if p.1 = 0 then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else if p.1 = 1 then
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + (i.1 + 1) * recW, by
          have hm : ((i.1 + 1) + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW] at hm ⊢; omega⟩
      else Sum.inl (.vAdjLe i)
  | .mMatch => fun p =>
      let idx := p.1 / mRecW
      let off := p.1 % mRecW
      if hA : idx < T_cells * W_hdr + 3 * cap then
        match sideAEquiv T_cells W_hdr cap ⟨idx, hA⟩ with
        | Sum.inl (c, j) =>
            if h2 : off = 0 then
              Sum.inr ⟨c.1 * (1 + W_hdr), by
                have hm : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at hm; omega⟩
            else if h3 : off < 1 + (B_v + B_p) then
              if Nat.testBit (c.1 + 2 ^ B_v * j.1) (off - 1) then Sum.inl .vOne else Sum.inl .vZero
            else
              Sum.inr ⟨c.1 * (1 + W_hdr) + 1 + j.1, by
                have hm : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at hm; omega⟩
        | Sum.inr (Sum.inl pos) =>
            if h2 : off = 0 then Sum.inr ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [hdrSecW, extSecW]; omega⟩
            else if h3 : off < 1 + B_v then Sum.inl (.vExtCell pos ⟨off - 1, by omega⟩)
            else if h4 : off < 1 + (B_v + B_p) then Sum.inl (.vExtPort pos ⟨off - 1 - B_v, by omega⟩)
            else Sum.inr ⟨hdrSecW + T_cells * B_pos + pos.1 * 2 + 1, by dsimp only [hdrSecW, extSecW]; omega⟩
        | Sum.inr (Sum.inr (Sum.inl pos)) =>
            if h2 : off = 0 then
              Sum.inr ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW]; omega⟩
            else if h3 : off < 1 + B_v then Sum.inl (.vOutCell pos ⟨off - 1, by omega⟩)
            else if h4 : off < 1 + (B_v + B_p) then Sum.inl (.vOutPort pos ⟨off - 1 - B_v, by omega⟩)
            else Sum.inr ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2 + 1, by dsimp only [hdrSecW, extSecW, outSecW, outRunW]; omega⟩
        | Sum.inr (Sum.inr (Sum.inr pos)) =>
            if h2 : off = 0 then
              Sum.inr ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW]; omega⟩
            else if h3 : off < 1 + B_v then Sum.inl (.vInCell pos ⟨off - 1, by omega⟩)
            else if h4 : off < 1 + (B_v + B_p) then Sum.inl (.vInPort pos ⟨off - 1 - B_v, by omega⟩)
            else Sum.inr ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2 + 1, by dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW]; omega⟩
      else
        let i : Fin cap := ⟨idx - (T_cells * W_hdr + 3 * cap), by
          have hlt : idx < T_cells * W_hdr + 3 * cap + cap :=
            Nat.div_lt_of_lt_mul (by
              have hp := p.2; dsimp only [asmArity] at hp; dsimp only [mRecW]; rw [mul_comm]; exact hp)
          omega⟩
        Sum.inr ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + off, by
          have hm : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm
          have hoff : off < mRecW := Nat.mod_lt _ (by dsimp only [mRecW]; omega)
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW, mRecW] at hm hoff ⊢; omega⟩

private lemma asmWire_eval_exp {K : Type} [Field K]
    (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ)
    (N_expE : TensorNet K (T_cells * (B_pos + B_v) + cap * (1 + B_v + B_pos)))
    (N_expO : TensorNet K (R_out * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)))
    (N_expI : TensorNet K (R_in * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)))
    (hExpEE : ∀ y, N_expE.eval y =
      let len (r : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + B_v) + b.1, by
        have h1 : (r.1 + 1) * (B_pos + B_v) ≤ T_cells * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pay (r : Fin T_cells) (b : Fin B_v) : Bool := y ⟨r.1 * (B_pos + B_v) + B_pos + b.1, by
        have h1 : (r.1 + 1) * (B_pos + B_v) ≤ T_cells * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let actB (pos : Fin cap) : Bool := y ⟨T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos), by
        have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let payB (pos : Fin cap) (b : Fin B_v) : Bool := y ⟨T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1, by
        have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let offB (pos : Fin cap) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1, by
        have h1 : (pos.1 + 1) * (1 + B_v + B_pos) ≤ cap * (1 + B_v + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pref (r : Fin T_cells) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin T_cells => r'.1 < r.1), len r'
      let totLen : ℕ := ∑ r : Fin T_cells, len r
      if totLen ≤ cap ∧ ∀ pos : Fin cap,
          if pos.1 < totLen then
            actB pos = true ∧ ∃ r : Fin T_cells, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧ payB pos = pay r ∧ offB pos = pos.1 - pref r
          else
            actB pos = false ∧ (∀ b : Fin B_v, payB pos b = false) ∧ offB pos = 0
      then 1 else 0)
    (hExpOE : ∀ y, N_expO.eval y =
      let len (r : Fin R_out) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + (B_v + B_p)) + b.1, by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_out * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pay (r : Fin R_out) (b : Fin (B_v + B_p)) : Bool := y ⟨r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1, by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_out * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let actB (pos : Fin cap) : Bool := y ⟨R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos), by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let payB (pos : Fin cap) (b : Fin (B_v + B_p)) : Bool := y ⟨R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1, by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let offB (pos : Fin cap) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1, by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pref (r : Fin R_out) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), len r'
      let totLen : ℕ := ∑ r : Fin R_out, len r
      if totLen ≤ cap ∧ ∀ pos : Fin cap,
          if pos.1 < totLen then
            actB pos = true ∧ ∃ r : Fin R_out, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧ payB pos = pay r ∧ offB pos = pos.1 - pref r
          else
            actB pos = false ∧ (∀ b : Fin (B_v + B_p), payB pos b = false) ∧ offB pos = 0
      then 1 else 0)
    (hExpIE : ∀ y, N_expI.eval y =
      let len (r : Fin R_in) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨r.1 * (B_pos + (B_v + B_p)) + b.1, by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_in * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pay (r : Fin R_in) (b : Fin (B_v + B_p)) : Bool := y ⟨r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1, by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_in * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let actB (pos : Fin cap) : Bool := y ⟨R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos), by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let payB (pos : Fin cap) (b : Fin (B_v + B_p)) : Bool := y ⟨R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1, by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let offB (pos : Fin cap) : ℕ := bitsToNat fun b : Fin B_pos => y ⟨R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1, by
        have h1 : (pos.1 + 1) * (1 + (B_v + B_p) + B_pos) ≤ cap * (1 + (B_v + B_p) + B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let pref (r : Fin R_in) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), len r'
      let totLen : ℕ := ∑ r : Fin R_in, len r
      if totLen ≤ cap ∧ ∀ pos : Fin cap,
          if pos.1 < totLen then
            actB pos = true ∧ ∃ r : Fin R_in, pref r ≤ pos.1 ∧ pos.1 < pref r + len r ∧ payB pos = pay r ∧ offB pos = pos.1 - pref r
          else
            actB pos = false ∧ (∀ b : Fin (B_v + B_p), payB pos b = false) ∧ offB pos = 0
      then 1 else 0)
    (x : Fin (T_cells * (1 + W_hdr) + (T_cells * B_pos + 2 * cap) +
              (R_out * (B_pos + B_v + B_p) + 2 * cap) +
              (R_in * (B_pos + B_v + B_p) + 2 * cap) +
              cap * (1 + (B_v + B_p) + 1)) → Bool) :
    let hdrSecW : ℕ := T_cells * (1 + W_hdr)
    let extSecW : ℕ := T_cells * B_pos + 2 * cap
    let outRunW : ℕ := B_pos + B_v + B_p
    let outSecW : ℕ := R_out * outRunW + 2 * cap
    let inRunW : ℕ := B_pos + B_v + B_p
    let inSecW : ℕ := R_in * inRunW + 2 * cap
    let recW : ℕ := 1 + (B_v + B_p) + 1
    let recSecW : ℕ := cap * recW
    let _totW : ℕ := hdrSecW + extSecW + outSecW + inSecW + recSecW
    let extLen (c : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_pos =>
      x ⟨hdrSecW + c.1 * B_pos + b.1, by
        have h1 : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW] at h1 ⊢; omega⟩
    let actExt (pos : Fin cap) : Bool := x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [hdrSecW, extSecW]; omega⟩
    let outLen (r : Fin R_out) : ℕ := bitsToNat fun b : Fin B_pos =>
      x ⟨hdrSecW + extSecW + r.1 * outRunW + b.1, by
        have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW] at h1 ⊢; omega⟩
    let outCell (r : Fin R_out) : ℕ := bitsToNat fun b : Fin B_v =>
      x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + b.1, by
        have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW] at h1 ⊢; omega⟩
    let outBase (r : Fin R_out) : ℕ := bitsToNat fun b : Fin B_p =>
      x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + b.1, by
        have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW] at h1 ⊢; omega⟩
    let actOut (pos : Fin cap) : Bool := x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW]; omega⟩
    let inLen (r : Fin R_in) : ℕ := bitsToNat fun b : Fin B_pos =>
      x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + b.1, by
        have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW] at h1 ⊢; omega⟩
    let inCell (r : Fin R_in) : ℕ := bitsToNat fun b : Fin B_v =>
      x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + b.1, by
        have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW] at h1 ⊢; omega⟩
    let inBase (r : Fin R_in) : ℕ := bitsToNat fun b : Fin B_p =>
      x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + b.1, by
        have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW] at h1 ⊢; omega⟩
    let actIn (pos : Fin cap) : Bool := x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW]; omega⟩
    let prefExt (c : Fin T_cells) : ℕ := ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
    let totExt : ℕ := ∑ c : Fin T_cells, extLen c
    let prefOut (r : Fin R_out) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
    let totOut : ℕ := ∑ r : Fin R_out, outLen r
    let prefIn (r : Fin R_in) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
    let totInW : ℕ := ∑ r : Fin R_in, inLen r
    (∀ assign, assign .vZero = false → assign .vOne = true →
      N_expE.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpExt p)) =
        if totExt ≤ cap ∧ ∀ pos : Fin cap,
            if pos.1 < totExt then
              actExt pos = true ∧ ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c ∧
                (fun b => assign (.vExtCell pos b)) = natToBits B_v c.1 ∧
                bitsToNat (fun b => assign (.vExtOff pos b)) = pos.1 - prefExt c
            else
              actExt pos = false ∧ (∀ b : Fin B_v, assign (.vExtCell pos b) = false) ∧
              bitsToNat (fun b => assign (.vExtOff pos b)) = 0
        then 1 else 0) ∧
    (∀ assign,
      N_expO.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpOut p)) =
        if totOut ≤ cap ∧ ∀ pos : Fin cap,
            if pos.1 < totOut then
              actOut pos = true ∧ ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r ∧
                (fun b => assign (.vOutCell pos b)) = natToBits B_v (outCell r) ∧
                (fun b => assign (.vOutBase pos b)) = natToBits B_p (outBase r) ∧
                bitsToNat (fun b => assign (.vOutOff pos b)) = pos.1 - prefOut r
            else
              actOut pos = false ∧ (∀ b : Fin B_v, assign (.vOutCell pos b) = false) ∧
              (∀ b : Fin B_p, assign (.vOutBase pos b) = false) ∧
              bitsToNat (fun b => assign (.vOutOff pos b)) = 0
        then 1 else 0) ∧
    (∀ assign,
      N_expI.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpIn p)) =
        if totInW ≤ cap ∧ ∀ pos : Fin cap,
            if pos.1 < totInW then
              actIn pos = true ∧ ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r ∧
                (fun b => assign (.vInCell pos b)) = natToBits B_v (inCell r) ∧
                (fun b => assign (.vInBase pos b)) = natToBits B_p (inBase r) ∧
                bitsToNat (fun b => assign (.vInOff pos b)) = pos.1 - prefIn r
            else
              actIn pos = false ∧ (∀ b : Fin B_v, assign (.vInCell pos b) = false) ∧
              (∀ b : Fin B_p, assign (.vInBase pos b) = false) ∧
              bitsToNat (fun b => assign (.vInOff pos b)) = 0
        then 1 else 0) := by
  intro hdrSecW extSecW outRunW outSecW inRunW inSecW recW recSecW totW
    extLen actExt outLen outCell outBase actOut inLen inCell inBase actIn
    prefExt totExt prefOut totOut prefIn totInW
  let expERunW : ℕ := B_pos + B_v
  let expEBufW : ℕ := 1 + B_v + B_pos
  let expORunW : ℕ := B_pos + (B_v + B_p)
  let expOBufW : ℕ := 1 + (B_v + B_p) + B_pos
  have heExpE : ∀ assign, assign .vZero = false → assign .vOne = true →
      N_expE.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpExt p)) =
        if totExt ≤ cap ∧
           ∀ pos : Fin cap,
             if pos.1 < totExt then
               actExt pos = true ∧
               ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c ∧
                 (fun b => assign (.vExtCell pos b)) = natToBits B_v c.1 ∧
                 bitsToNat (fun b => assign (.vExtOff pos b)) = pos.1 - prefExt c
             else
               actExt pos = false ∧
               (∀ b : Fin B_v, assign (.vExtCell pos b) = false) ∧
               bitsToNat (fun b => assign (.vExtOff pos b)) = 0
        then 1 else 0 := by
    intro assign hz ho;       refine decode_exp_eval_single T_cells cap B_pos B_v N_expE hExpEE extLen (fun c => natToBits B_v c.1)
      actExt (fun pos b => assign (.vExtCell pos b)) (fun pos b => assign (.vExtOff pos b))
      (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpExt p)) ?_ ?_ ?_ ?_ ?_
    · intro c; congr 1; funext b; dsimp only [asmWire]
      have hlt : c.1 * (B_pos + B_v) + b.1 < T_cells * expERunW := by
        have h1 : (c.1 + 1) * (B_pos + B_v) ≤ T_cells * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expERunW]; omega
      have hrew : c.1 * (B_pos + B_v) + b.1 = b.1 + c.1 * expERunW := by dsimp only [expERunW]; omega
      have hdiv : (c.1 * (B_pos + B_v) + b.1) / expERunW = c.1 := by
        rw [hrew, Nat.add_mul_div_right _ _ (by dsimp only [expERunW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expERunW]; omega), zero_add]
      have hmod : (c.1 * (B_pos + B_v) + b.1) % expERunW = b.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expERunW]; omega)]
      rw [dif_pos hlt, dif_pos (by rw [hmod]; exact b.2)]
      dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hdiv, hmod])
    · intro c b; dsimp only [asmWire]
      have hlt : c.1 * (B_pos + B_v) + B_pos + b.1 < T_cells * expERunW := by
        have h1 : (c.1 + 1) * (B_pos + B_v) ≤ T_cells * (B_pos + B_v) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expERunW]; omega
      have hrew : c.1 * (B_pos + B_v) + B_pos + b.1 = (B_pos + b.1) + c.1 * expERunW := by
        dsimp only [expERunW]; omega
      have hdiv : (c.1 * (B_pos + B_v) + B_pos + b.1) / expERunW = c.1 := by
        rw [hrew, Nat.add_mul_div_right _ _ (by dsimp only [expERunW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expERunW]; omega), zero_add]
      have hmod : (c.1 * (B_pos + B_v) + B_pos + b.1) % expERunW = B_pos + b.1 := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expERunW]; omega)]
      rw [dif_pos hlt, dif_neg (by rw [hmod]; omega)]
      have hsub : (c.1 * (B_pos + B_v) + B_pos + b.1) % expERunW - B_pos = b.1 := by rw [hmod]; omega
      dsimp only [natToBits]
      rw [hdiv, hsub]
      cases htb : Nat.testBit c.1 b.1
      · simp [hz]
      · simp [ho]
    · intro pos; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) - T_cells * expERunW = pos.1 * expEBufW := by
        dsimp only [expERunW, expEBufW]; omega
      have hdiv : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) - T_cells * expERunW) / expEBufW = pos.1 := by
        rw [hrem, Nat.mul_div_cancel _ (by dsimp only [expEBufW]; omega)]
      have hmod : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) - T_cells * expERunW) % expEBufW = 0 := by
        rw [hrem, Nat.mul_mod_left]
      rw [dif_pos hmod]; dsimp only [Sum.elim, actExt]; congr 1
      exact Fin.ext (by dsimp only; exact congrArg (fun k => hdrSecW + T_cells * B_pos + k * 2) hdiv)
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1 - T_cells * expERunW =
          (1 + b.1) + pos.1 * expEBufW := by dsimp only [expERunW, expEBufW]; omega
      have hdiv : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1 - T_cells * expERunW) / expEBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expEBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expEBufW]; omega), zero_add]
      have hmod : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + b.1 - T_cells * expERunW) % expEBufW = 1 + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expEBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
      dsimp only [Sum.elim]; congr 1
      exact congrArg₂ AsmVar.vExtCell (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]; omega))
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1 - T_cells * expERunW =
          (1 + B_v + b.1) + pos.1 * expEBufW := by dsimp only [expERunW, expEBufW]; omega
      have hdiv : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1 - T_cells * expERunW) / expEBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expEBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expEBufW]; omega), zero_add]
      have hmod : (T_cells * (B_pos + B_v) + pos.1 * (1 + B_v + B_pos) + 1 + B_v + b.1 - T_cells * expERunW) % expEBufW = 1 + B_v + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expEBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
      dsimp only [Sum.elim]; congr 1
      exact congrArg₂ AsmVar.vExtOff (Fin.ext hdiv)
        (Fin.ext (by dsimp only; rw [hmod]; omega))
  -- Helper for `mExpOut`
  have heExpO : ∀ assign, N_expO.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpOut p)) =
      if totOut ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < totOut then
             actOut pos = true ∧
             ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r ∧
               (fun b => assign (.vOutCell pos b)) = natToBits B_v (outCell r) ∧
               (fun b => assign (.vOutBase pos b)) = natToBits B_p (outBase r) ∧
               bitsToNat (fun b => assign (.vOutOff pos b)) = pos.1 - prefOut r
           else
             actOut pos = false ∧
             (∀ b : Fin B_v, assign (.vOutCell pos b) = false) ∧
             (∀ b : Fin B_p, assign (.vOutBase pos b) = false) ∧
             bitsToNat (fun b => assign (.vOutOff pos b)) = 0
      then 1 else 0 := by
    intro assign;       refine decode_exp_eval_pair R_out cap B_pos B_v B_p N_expO hExpOE outLen outCell outBase
      actOut (fun pos b => assign (.vOutCell pos b)) (fun pos b => assign (.vOutBase pos b))
      (fun pos b => assign (.vOutOff pos b))
      (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpOut p)) ?_ ?_ ?_ ?_ ?_
    · intro r; congr 1; funext b; dsimp only [asmWire]
      have hlt : r.1 * (B_pos + (B_v + B_p)) + b.1 < R_out * expORunW := by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_out * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expORunW]; omega
      rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1
      exact Fin.ext (by dsimp only [outRunW]; ring)
    · intro r b; dsimp only [asmWire]
      have hlt : r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1 < R_out * expORunW := by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_out * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expORunW]; omega
      rw [dif_pos hlt]; dsimp only [Sum.elim]
      by_cases hb : b.1 < B_v
      · rw [dif_pos hb]
        have hnb := congrFun (natToBits_bitsToNat B_v (fun q : Fin B_v =>
          x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + q.1, by
            have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩)) ⟨b.1, hb⟩
        dsimp only [outCell]; rw [hnb]; congr 1; exact Fin.ext (by dsimp only [outRunW]; ring)
      · rw [dif_neg hb]
        have hnb := congrFun (natToBits_bitsToNat B_p (fun q : Fin B_p =>
          x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + q.1, by
            have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩)) ⟨b.1 - B_v, by omega⟩
        dsimp only [outBase]; rw [hnb]; congr 1
        exact Fin.ext (by
          dsimp only [outRunW]
          have hrw : r.1 * (B_pos + (B_v + B_p)) = r.1 * (B_pos + B_v + B_p) := by ring
          omega)
    · intro pos; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_out * expORunW =
          pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_out * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.mul_div_cancel _ (by dsimp only [expOBufW]; omega)]
      have hmod : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_out * expORunW) % expOBufW = 0 := by
        rw [hrem, Nat.mul_mod_left]
      rw [dif_pos hmod]; dsimp only [Sum.elim, actOut]; congr 1
      exact Fin.ext (by dsimp only; exact congrArg (fun k => hdrSecW + extSecW + R_out * outRunW + k * 2) hdiv)
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_out * expORunW =
          (1 + b.1) + pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_out * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expOBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expOBufW]; omega), zero_add]
      have hmod : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_out * expORunW) % expOBufW = 1 + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expOBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega)]
      by_cases hb : b.1 < B_v
      · rw [dif_pos (by rw [hmod]; omega), dif_pos hb]; dsimp only [Sum.elim]; congr 1
        exact congrArg₂ AsmVar.vOutCell (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]; omega))
      · rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega), dif_neg hb]
        dsimp only [Sum.elim]; congr 1
        exact congrArg₂ AsmVar.vOutBase (Fin.ext hdiv)
          (Fin.ext (by dsimp only; rw [hmod]; omega))
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_out * expORunW =
          (1 + B_v + B_p + b.1) + pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_out * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expOBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expOBufW]; omega), zero_add]
      have hmod : (R_out * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_out * expORunW) % expOBufW =
          1 + B_v + B_p + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expOBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
      dsimp only [Sum.elim]; congr 1
      exact congrArg₂ AsmVar.vOutOff (Fin.ext hdiv)
        (Fin.ext (by dsimp only; rw [hmod]; omega))
  -- Helper for `mExpIn`
  have heExpI : ∀ assign, N_expI.eval (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpIn p)) =
      if totInW ≤ cap ∧
         ∀ pos : Fin cap,
           if pos.1 < totInW then
             actIn pos = true ∧
             ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r ∧
               (fun b => assign (.vInCell pos b)) = natToBits B_v (inCell r) ∧
               (fun b => assign (.vInBase pos b)) = natToBits B_p (inBase r) ∧
               bitsToNat (fun b => assign (.vInOff pos b)) = pos.1 - prefIn r
           else
             actIn pos = false ∧
             (∀ b : Fin B_v, assign (.vInCell pos b) = false) ∧
             (∀ b : Fin B_p, assign (.vInBase pos b) = false) ∧
             bitsToNat (fun b => assign (.vInOff pos b)) = 0
      then 1 else 0 := by
    intro assign;       refine decode_exp_eval_pair R_in cap B_pos B_v B_p N_expI hExpIE inLen inCell inBase
      actIn (fun pos b => assign (.vInCell pos b)) (fun pos b => assign (.vInBase pos b))
      (fun pos b => assign (.vInOff pos b))
      (fun p => Sum.elim assign x (asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos .mExpIn p)) ?_ ?_ ?_ ?_ ?_
    · intro r; congr 1; funext b; dsimp only [asmWire]
      have hlt : r.1 * (B_pos + (B_v + B_p)) + b.1 < R_in * expORunW := by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_in * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expORunW]; omega
      rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1
      exact Fin.ext (by dsimp only [inRunW]; ring)
    · intro r b; dsimp only [asmWire]
      have hlt : r.1 * (B_pos + (B_v + B_p)) + B_pos + b.1 < R_in * expORunW := by
        have h1 : (r.1 + 1) * (B_pos + (B_v + B_p)) ≤ R_in * (B_pos + (B_v + B_p)) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [expORunW]; omega
      rw [dif_pos hlt]; dsimp only [Sum.elim]
      by_cases hb : b.1 < B_v
      · rw [dif_pos hb]
        have hnb := congrFun (natToBits_bitsToNat B_v (fun q : Fin B_v =>
          x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + q.1, by
            have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW] at h1 ⊢; omega⟩)) ⟨b.1, hb⟩
        dsimp only [inCell]; rw [hnb]; congr 1; exact Fin.ext (by dsimp only [inRunW]; ring)
      · rw [dif_neg hb]
        have hnb := congrFun (natToBits_bitsToNat B_p (fun q : Fin B_p =>
          x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + q.1, by
            have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW] at h1 ⊢; omega⟩)) ⟨b.1 - B_v, by omega⟩
        dsimp only [inBase]; rw [hnb]; congr 1
        exact Fin.ext (by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inRunW]
          have hrw : r.1 * (B_pos + (B_v + B_p)) = r.1 * (B_pos + B_v + B_p) := by ring
          rw [hrw]; omega)
    · intro pos; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_in * expORunW =
          pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_in * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.mul_div_cancel _ (by dsimp only [expOBufW]; omega)]
      have hmod : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) - R_in * expORunW) % expOBufW = 0 := by
        rw [hrem, Nat.mul_mod_left]
      rw [dif_pos hmod]; dsimp only [Sum.elim, actIn]; congr 1
      exact Fin.ext (by dsimp only; exact congrArg (fun k => hdrSecW + extSecW + outSecW + R_in * inRunW + k * 2) hdiv)
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_in * expORunW =
          (1 + b.1) + pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_in * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expOBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expOBufW]; omega), zero_add]
      have hmod : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + b.1 - R_in * expORunW) % expOBufW = 1 + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expOBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega)]
      by_cases hb : b.1 < B_v
      · rw [dif_pos (by rw [hmod]; omega), dif_pos hb]; dsimp only [Sum.elim]; congr 1
        exact congrArg₂ AsmVar.vInCell (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]; omega))
      · rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega), dif_neg hb]
        dsimp only [Sum.elim]; congr 1
        exact congrArg₂ AsmVar.vInBase (Fin.ext hdiv)
          (Fin.ext (by dsimp only; rw [hmod]; omega))
    · intro pos b; dsimp only [asmWire]
      rw [dif_neg (by omega)]
      have hrem : R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_in * expORunW =
          (1 + B_v + B_p + b.1) + pos.1 * expOBufW := by dsimp only [expORunW, expOBufW]; omega
      have hdiv : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_in * expORunW) / expOBufW = pos.1 := by
        rw [hrem, Nat.add_mul_div_right _ _ (by dsimp only [expOBufW]; omega),
          Nat.div_eq_of_lt (by dsimp only [expOBufW]; omega), zero_add]
      have hmod : (R_in * (B_pos + (B_v + B_p)) + pos.1 * (1 + (B_v + B_p) + B_pos) + 1 + (B_v + B_p) + b.1 - R_in * expORunW) % expOBufW =
          1 + B_v + B_p + b.1 := by
        rw [hrem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [expOBufW]; omega)]
      rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]
      dsimp only [Sum.elim]; congr 1
      exact congrArg₂ AsmVar.vInOff (Fin.ext hdiv)
        (Fin.ext (by dsimp only; rw [hmod]; omega))
  exact ⟨heExpE, heExpO, heExpI⟩

private noncomputable def cSp : ℕ := Classical.choose SimpleOmega94.compression_stream_pack
private noncomputable def cBs : ℕ := Classical.choose SimpleOmega94.compression_batcher
private noncomputable def cArith : ℕ := Classical.choose SimpleOmega94.compression_prep.2.2.2.1
private noncomputable def cAsm : ℕ := 9 * cSp + 6 * cBs + 12 * cArith + 60

private lemma eq_ite_zero_or_one {K : Type} [Field K] {a : K} {P : Prop} [Decidable P]
    (h : a = if P then (1 : K) else 0) : a = 0 ∨ a = 1 := by
  rw [h]; split_ifs <;> simp

private lemma asm_compile_size_le {K : Type} [Field K]
    (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ)
    (N_expE : TensorNet K (T_cells * (B_pos + B_v) + cap * (1 + B_v + B_pos)))
    (N_expO : TensorNet K (R_out * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)))
    (N_expI : TensorNet K (R_in * (B_pos + (B_v + B_p)) + cap * (1 + (B_v + B_p) + B_pos)))
    (N_add : TensorNet K (3 * (max B_p B_pos + 1)))
    (N_le : TensorNet K (2 * (B_v + B_p) + 1))
    (N_mat : TensorNet K ((T_cells * W_hdr + 3 * cap + cap) * (1 + (B_v + B_p) + 1)))
    (hExpES : N_expE.size ≤ cSp * 2 ^ (max 1 (Nat.clog 2 (T_cells + cap))) *
      (max 1 (Nat.clog 2 (T_cells + cap)) + 1) ^ 2 * (B_pos + B_v + max 1 (Nat.clog 2 (T_cells + cap)) + 2))
    (hExpOS : N_expO.size ≤ cSp * 2 ^ (max 1 (Nat.clog 2 (R_out + cap))) *
      (max 1 (Nat.clog 2 (R_out + cap)) + 1) ^ 2 * (B_pos + (B_v + B_p) + max 1 (Nat.clog 2 (R_out + cap)) + 2))
    (hExpIS : N_expI.size ≤ cSp * 2 ^ (max 1 (Nat.clog 2 (R_in + cap))) *
      (max 1 (Nat.clog 2 (R_in + cap)) + 1) ^ 2 * (B_pos + (B_v + B_p) + max 1 (Nat.clog 2 (R_in + cap)) + 2))
    (hAddS : N_add.size ≤ cArith * ((max B_p B_pos + 1) + 1))
    (hLeS : N_le.size ≤ cArith * (B_v + B_p + 1))
    (hMatS : N_mat.size ≤ cBs * 2 ^ (max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap))) *
      (max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap)) + 1) ^ 2 *
      ((B_v + B_p) + 1 + max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap)) + 2))
    (net : ∀ m : AsmMod cap B_v B_p, TensorNet K (asmArity T_cells W_hdr R_out R_in cap B_v B_p B_pos m))
    (hZ : (net .mZero).size = 2) (hO : (net .mOne).size = 2)
    (hE' : (net .mExpExt).size = N_expE.size)
    (hO' : (net .mExpOut).size = N_expO.size)
    (hI' : (net .mExpIn).size = N_expI.size)
    (hAE' : ∀ p, (net (.mAddExt p)).size = N_add.size)
    (hAO' : ∀ p, (net (.mAddOut p)).size = N_add.size)
    (hAI' : ∀ p, (net (.mAddIn p)).size = N_add.size)
    (hKP' : ∀ i b, (net (.mKeyPin i b)).size = 3)
    (hBP' : ∀ i, (net (.mBitPin i)).size = 3)
    (hAL' : ∀ i, (net (.mAdjLe i)).size = N_le.size)
    (hAC' : ∀ i, (net (.mAdjChk i)).size = 4)
    (hM' : (net .mMatch).size = N_mat.size)
    (totW : ℕ)
    (hTotW : totW = T_cells * (1 + W_hdr) + (T_cells * B_pos + 2 * cap) +
      (R_out * (B_pos + B_v + B_p) + 2 * cap) + (R_in * (B_pos + B_v + B_p) + 2 * cap) +
      cap * (1 + (B_v + B_p) + 1)) :
    (∑ m : AsmMod cap B_v B_p, 3 * (net m).size) +
        Fintype.card (AsmVar cap B_v B_p B_pos) + totW ≤
      cAsm * 2 ^ (max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap))) *
        (max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap)) + 1) ^ 2 *
        (B_v + B_p + B_pos + max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap)) + 2) := by
  let B_add := max B_p B_pos + 1
  let k_eE := max 1 (Nat.clog 2 (T_cells + cap))
  let k_eO := max 1 (Nat.clog 2 (R_out + cap))
  let k_eI := max 1 (Nat.clog 2 (R_in + cap))
  let k_m := max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap))
  have hModSum : ∑ m : AsmMod cap B_v B_p, 3 * (net m).size ≤
      3 * (4 +
        cSp * 2 ^ k_eE * (k_eE + 1) ^ 2 * (B_pos + B_v + k_eE + 2) +
        cSp * 2 ^ k_eO * (k_eO + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eO + 2) +
        cSp * 2 ^ k_eI * (k_eI + 1) ^ 2 * (B_pos + (B_v + B_p) + k_eI + 2) +
        3 * (cap * (cArith * (B_add + 1))) +
        cap * (B_v + B_p) * 3 +
        cap * 3 +
        (cap - 1) * (cArith * (B_v + B_p + 1)) +
        (cap - 1) * 4 +
        cBs * 2 ^ k_m * (k_m + 1) ^ 2 * ((B_v + B_p) + 1 + k_m + 2)) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left 3 ?_
    have hEqv : ∑ m : AsmMod cap B_v B_p, (net m).size =
        (net .mZero).size + (net .mOne).size +
        (net .mExpExt).size + (net .mExpOut).size + (net .mExpIn).size +
        (∑ p : Fin cap, (net (.mAddExt p)).size) +
        (∑ p : Fin cap, (net (.mAddOut p)).size) +
        (∑ p : Fin cap, (net (.mAddIn p)).size) +
        (∑ ib : Fin cap × Fin (B_v + B_p), (net (.mKeyPin ib.1 ib.2)).size) +
        (∑ i : Fin cap, (net (.mBitPin i)).size) +
        (∑ i : Fin (cap - 1), (net (.mAdjLe i)).size) +
        (∑ i : Fin (cap - 1), (net (.mAdjChk i)).size) +
        (net .mMatch).size := by
      let e : (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕
          Fin cap ⊕ Fin cap ⊕ Fin cap ⊕ (Fin cap × Fin (B_v + B_p)) ⊕ Fin cap ⊕
          Fin (cap - 1) ⊕ Fin (cap - 1) ⊕ Unit) ≃ AsmMod cap B_v B_p :=
        { toFun := fun
            | Sum.inl () => .mZero
            | Sum.inr (Sum.inl ()) => .mOne
            | Sum.inr (Sum.inr (Sum.inl ())) => .mExpExt
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .mExpOut
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .mExpIn
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .mAddExt p
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) => .mAddOut p
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .mAddIn p
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b))))))))) => .mKeyPin i b
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))) => .mBitPin i
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))) => .mAdjLe i
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))) => .mAdjChk i
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) => .mMatch
          invFun := fun
            | .mZero => Sum.inl ()
            | .mOne => Sum.inr (Sum.inl ())
            | .mExpExt => Sum.inr (Sum.inr (Sum.inl ()))
            | .mExpOut => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
            | .mExpIn => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
            | .mAddExt p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
            | .mAddOut p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
            | .mAddIn p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
            | .mKeyPin i b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b)))))))))
            | .mBitPin i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))
            | .mAdjLe i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))
            | .mAdjChk i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))
            | .mMatch => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))))
          left_inv := fun x => by
            rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | p | p | p | ⟨i, b⟩ | i | i | i | ⟨⟩ <;> rfl
          right_inv := fun x => by cases x <;> rfl }
      rw [← Equiv.sum_comp e]; simp [Fintype.sum_sum_type, e]; ring
    rw [hEqv, hZ, hO, hE', hO', hI', hM']
    have hAE : ∑ p : Fin cap, (net (.mAddExt p)).size ≤ cap * (cArith * (B_add + 1)) := by
      rw [Finset.sum_congr rfl fun p _ => hAE' p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left _ hAddS
    have hAO : ∑ p : Fin cap, (net (.mAddOut p)).size ≤ cap * (cArith * (B_add + 1)) := by
      rw [Finset.sum_congr rfl fun p _ => hAO' p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left _ hAddS
    have hAI : ∑ p : Fin cap, (net (.mAddIn p)).size ≤ cap * (cArith * (B_add + 1)) := by
      rw [Finset.sum_congr rfl fun p _ => hAI' p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left _ hAddS
    have hKP : ∑ ib : Fin cap × Fin (B_v + B_p), (net (.mKeyPin ib.1 ib.2)).size = cap * (B_v + B_p) * 3 := by
      rw [Finset.sum_congr rfl fun ib _ => hKP' ib.1 ib.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have hBP : ∑ i : Fin cap, (net (.mBitPin i)).size = cap * 3 := by
      rw [Finset.sum_congr rfl fun i _ => hBP' i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hAL : ∑ i : Fin (cap - 1), (net (.mAdjLe i)).size ≤ (cap - 1) * (cArith * (B_v + B_p + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => hAL' i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left _ hLeS
    have hAC : ∑ i : Fin (cap - 1), (net (.mAdjChk i)).size = (cap - 1) * 4 := by
      rw [Finset.sum_congr rfl fun i _ => hAC' i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hKP, hBP, hAC]
    dsimp only [k_eE, k_eO, k_eI, k_m, B_add] at hAE hAO hAI ⊢
    omega
  have hCV := card_asmVar cap B_v B_p B_pos
  have hAr := asm_size_arith cArith cSp cBs T_cells W_hdr R_out R_in cap B_v B_p B_pos
  rw [show cAsm = 9 * cSp + 6 * cBs + 12 * cArith + 60 from rfl, hTotW]
  dsimp only [k_eE, k_eO, k_eI, k_m, B_add] at hModSum hAr ⊢
  omega

private lemma slotPortAssemble_bound {K : Type} [Field K]
    (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ)
    (hTv : T_cells ≤ 2 ^ B_v) (hWp : W_hdr ≤ 2 ^ B_p) (hCap : cap < 2 ^ B_pos) :
    let hdrSecW : ℕ := T_cells * (1 + W_hdr)
    let extSecW : ℕ := T_cells * B_pos + 2 * cap
    let outRunW : ℕ := B_pos + B_v + B_p
    let outSecW : ℕ := R_out * outRunW + 2 * cap
    let inRunW : ℕ := B_pos + B_v + B_p
    let inSecW : ℕ := R_in * inRunW + 2 * cap
    let recW : ℕ := 1 + (B_v + B_p) + 1
    let recSecW : ℕ := cap * recW
    let totW : ℕ := hdrSecW + extSecW + outSecW + inSecW + recSecW
    let k_asm : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap))
    let slotPortAssembleFun : (Fin totW → Bool) → K := fun x =>
      let actC (c : Fin T_cells) : Bool :=
        x ⟨c.1 * (1 + W_hdr), by
          have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
      let hdrBit (c : Fin T_cells) (j : Fin W_hdr) : Bool :=
        x ⟨c.1 * (1 + W_hdr) + 1 + j.1, by
          have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
      let extLen (c : Fin T_cells) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          x ⟨hdrSecW + c.1 * B_pos + b.1, by
            have h1 : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, extSecW] at h1 ⊢; omega⟩
      let actExt (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [totW, extSecW]; omega⟩
      let valExt (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2 + 1, by dsimp only [totW, extSecW]; omega⟩
      let outLen (r : Fin R_out) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          x ⟨hdrSecW + extSecW + r.1 * outRunW + b.1, by
            have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
      let outCell (r : Fin R_out) : ℕ :=
        bitsToNat fun b : Fin B_v =>
          x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + b.1, by
            have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
      let outBase (r : Fin R_out) : ℕ :=
        bitsToNat fun b : Fin B_p =>
          x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + b.1, by
            have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
      let actOut (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [totW, outSecW]; omega⟩
      let valOut (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2 + 1, by dsimp only [totW, outSecW]; omega⟩
      let inLen (r : Fin R_in) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + b.1, by
            have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
      let inCell (r : Fin R_in) : ℕ :=
        bitsToNat fun b : Fin B_v =>
          x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + b.1, by
            have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
      let inBase (r : Fin R_in) : ℕ :=
        bitsToNat fun b : Fin B_p =>
          x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + b.1, by
            have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
      let actIn (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [totW, inSecW]; omega⟩
      let valIn (pos : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2 + 1, by dsimp only [totW, inSecW]; omega⟩
      let actRec (i : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
          have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
      let keyRec (i : Fin cap) : ℕ :=
        bitsToNat fun b : Fin (B_v + B_p) =>
          x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + b.1, by
            have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
      let bitRec (i : Fin cap) : Bool :=
        x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (B_v + B_p), by
          have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
      let prefExt (c : Fin T_cells) : ℕ :=
        ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
      let totExt : ℕ := ∑ c : Fin T_cells, extLen c
      let prefOut (r : Fin R_out) : ℕ :=
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
      let totOut : ℕ := ∑ r : Fin R_out, outLen r
      let prefIn (r : Fin R_in) : ℕ :=
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
      let totInW : ℕ := ∑ r : Fin R_in, inLen r
      let srcKey :
          (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
        match s with
        | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
        | Sum.inr (Sum.inl pos) =>
            if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
              let c := Classical.choose h
              c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
            else 0
        | Sum.inr (Sum.inr (Sum.inl pos)) =>
            if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
              let r := Classical.choose h
              outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
            else 0
        | Sum.inr (Sum.inr (Sum.inr pos)) =>
            if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
              let r := Classical.choose h
              inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
            else 0
      let srcAct :
          (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
        match s with
        | Sum.inl (c, _) => actC c
        | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
        | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
        | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
      let srcBit :
          (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
        match s with
        | Sum.inl (c, j) => hdrBit c j
        | Sum.inr (Sum.inl pos) => valExt pos
        | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
        | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
      if totExt ≤ cap ∧ totOut ≤ cap ∧ totInW ≤ cap ∧
         (∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt)) ∧
         (∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut)) ∧
         (∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW)) ∧
         (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) ∧
         (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p) ∧
         (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p) ∧
         (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) ∧
         (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
         (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
           actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
         (∀ s, srcAct s = true →
           ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
         (∀ i : Fin cap, actRec i = true →
           ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)
      then 1 else 0
    netVol K slotPortAssembleFun ≤
      cAsm * 2 ^ k_asm * (k_asm + 1) ^ 2 *
        (B_v + B_p + B_pos + k_asm + 2) := by
  intro hdrSecW extSecW outRunW outSecW inRunW inSecW recW recSecW totW k_asm slotPortAssembleFun
  let C_arith : ℕ := cArith
  let C_sp : ℕ := cSp
  let C_bs : ℕ := cBs
  have hArith := (Classical.choose_spec SimpleOmega94.compression_prep.2.2.2.1).2
  have hSp := (Classical.choose_spec SimpleOmega94.compression_stream_pack).2
  have hBs := (Classical.choose_spec SimpleOmega94.compression_batcher).2
  let B_add : ℕ := max B_p B_pos + 1
  let k_eE : ℕ := max 1 (Nat.clog 2 (T_cells + cap))
  let k_eO : ℕ := max 1 (Nat.clog 2 (R_out + cap))
  let k_eI : ℕ := max 1 (Nat.clog 2 (R_in + cap))
  let k_m : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + 3 * cap + cap))
  let expERunW : ℕ := B_pos + B_v
  let expEBufW : ℕ := 1 + B_v + B_pos
  let expETotW : ℕ := T_cells * expERunW + cap * expEBufW
  let expORunW : ℕ := B_pos + (B_v + B_p)
  let expOBufW : ℕ := 1 + (B_v + B_p) + B_pos
  let expOTotW : ℕ := R_out * expORunW + cap * expOBufW
  let expITotW : ℕ := R_in * expORunW + cap * expOBufW
  let mRecW : ℕ := 1 + (B_v + B_p) + 1
  let mTotW : ℕ := (T_cells * W_hdr + 3 * cap + cap) * mRecW
  obtain ⟨N_expE, hExpET, hExpEE, hExpES⟩ :=
    exists_trivalent_of_netVol (hSp.1.2 K T_cells cap B_pos B_v hCap)
  obtain ⟨N_expO, hExpOT, hExpOE, hExpOS⟩ :=
    exists_trivalent_of_netVol (hSp.1.2 K R_out cap B_pos (B_v + B_p) hCap)
  obtain ⟨N_expI, hExpIT, hExpIE, hExpIS⟩ :=
    exists_trivalent_of_netVol (hSp.1.2 K R_in cap B_pos (B_v + B_p) hCap)
  obtain ⟨N_add, hAddT, hAddE, hAddS⟩ := exists_trivalent_of_netVol ((hArith K).1 B_add)
  obtain ⟨N_le, hLeT, hLeE, hLeS⟩ := exists_trivalent_of_netVol ((hArith K).2.1 (B_v + B_p))
  obtain ⟨N_mat, hMatT, hMatE, hMatS⟩ :=
    exists_trivalent_of_netVol (hBs.2.1 K (T_cells * W_hdr + 3 * cap) cap (B_v + B_p) 1)
  rw [show Classical.choose SimpleOmega94.compression_stream_pack = C_sp from rfl] at hExpES hExpOS hExpIS
  rw [show Classical.choose SimpleOmega94.compression_batcher = C_bs from rfl] at hMatS
  rw [show Classical.choose SimpleOmega94.compression_prep.2.2.2.1 = C_arith from rfl] at hAddS hLeS
  let arity := asmArity T_cells W_hdr R_out R_in cap B_v B_p B_pos
  let net : ∀ m : AsmMod cap B_v B_p, TensorNet K (arity m) := fun m =>
    match m with
    | .mZero => singleVertNet 1 (fun z => if z 0 = false then 1 else 0)
    | .mOne => singleVertNet 1 (fun z => if z 0 = true then 1 else 0)
    | .mExpExt => N_expE
    | .mExpOut => N_expO
    | .mExpIn => N_expI
    | .mAddExt _ => N_add
    | .mAddOut _ => N_add
    | .mAddIn _ => N_add
    | .mKeyPin _ _ => singleVertNet 2 (fun z => if z 0 = false → z 1 = false then 1 else 0)
    | .mBitPin _ => singleVertNet 2 (fun z => if z 0 = false → z 1 = false then 1 else 0)
    | .mAdjLe _ => N_le
    | .mAdjChk _ => singleVertNet 3 (fun z => if z 1 = true → z 0 = true ∧ z 2 = false then 1 else 0)
    | .mMatch => N_mat
  have hTriv : ∀ m : AsmMod cap B_v B_p, (net m).isTrivalent := fun m => by
    cases m with
    | mZero => exact singleVertNet_triv 1 (by omega) _
    | mOne => exact singleVertNet_triv 1 (by omega) _
    | mExpExt => exact hExpET
    | mExpOut => exact hExpOT
    | mExpIn => exact hExpIT
    | mAddExt _ => exact hAddT
    | mAddOut _ => exact hAddT
    | mAddIn _ => exact hAddT
    | mKeyPin _ _ => exact singleVertNet_triv 2 (by omega) _
    | mBitPin _ => exact singleVertNet_triv 2 (by omega) _
    | mAdjLe _ => exact hLeT
    | mAdjChk _ => exact singleVertNet_triv 3 (by omega) _
    | mMatch => exact hMatT
  let wire := asmWire T_cells W_hdr R_out R_in cap B_v B_p B_pos
  obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet
    (AsmVar cap B_v B_p B_pos) (AsmMod cap B_v B_p) arity net hTriv wire
  refine le_trans (Nat.sInf_le ⟨N, hNT, ?_, rfl⟩) ?_
  · funext x
    rw [hNE x]
    let actC (c : Fin T_cells) : Bool :=
      x ⟨c.1 * (1 + W_hdr), by
        have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
    let hdrBit (c : Fin T_cells) (j : Fin W_hdr) : Bool :=
      x ⟨c.1 * (1 + W_hdr) + 1 + j.1, by
        have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
    let extLen (c : Fin T_cells) : ℕ :=
      bitsToNat fun b : Fin B_pos =>
        x ⟨hdrSecW + c.1 * B_pos + b.1, by
          have h1 : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, extSecW] at h1 ⊢; omega⟩
    let actExt (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [totW, extSecW]; omega⟩
    let valExt (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2 + 1, by dsimp only [totW, extSecW]; omega⟩
    let outLen (r : Fin R_out) : ℕ :=
      bitsToNat fun b : Fin B_pos =>
        x ⟨hdrSecW + extSecW + r.1 * outRunW + b.1, by
          have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
    let outCell (r : Fin R_out) : ℕ :=
      bitsToNat fun b : Fin B_v =>
        x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + b.1, by
          have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
    let outBase (r : Fin R_out) : ℕ :=
      bitsToNat fun b : Fin B_p =>
        x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + b.1, by
          have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
    let actOut (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [totW, outSecW]; omega⟩
    let valOut (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2 + 1, by dsimp only [totW, outSecW]; omega⟩
    let inLen (r : Fin R_in) : ℕ :=
      bitsToNat fun b : Fin B_pos =>
        x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + b.1, by
          have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
    let inCell (r : Fin R_in) : ℕ :=
      bitsToNat fun b : Fin B_v =>
        x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + b.1, by
          have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
    let inBase (r : Fin R_in) : ℕ :=
      bitsToNat fun b : Fin B_p =>
        x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + b.1, by
          have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
    let actIn (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [totW, inSecW]; omega⟩
    let valIn (pos : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2 + 1, by dsimp only [totW, inSecW]; omega⟩
    let actRec (i : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
        have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
    let keyRecBit (i : Fin cap) (b : Fin (B_v + B_p)) : Bool :=
      x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + b.1, by
        have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
    let keyRec (i : Fin cap) : ℕ := bitsToNat (keyRecBit i)
    let bitRec (i : Fin cap) : Bool :=
      x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (B_v + B_p), by
        have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
    let prefExt (c : Fin T_cells) : ℕ :=
      ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
    let totExt : ℕ := ∑ c : Fin T_cells, extLen c
    let prefOut (r : Fin R_out) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
    let totOut : ℕ := ∑ r : Fin R_out, outLen r
    let prefIn (r : Fin R_in) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
    let totInW : ℕ := ∑ r : Fin R_in, inLen r
    let srcKey :
        (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
      match s with
      | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
      | Sum.inr (Sum.inl pos) =>
          if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
            let c := Classical.choose h
            c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
          else 0
      | Sum.inr (Sum.inr (Sum.inl pos)) =>
          if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
            let r := Classical.choose h
            outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
          else 0
      | Sum.inr (Sum.inr (Sum.inr pos)) =>
          if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
            let r := Classical.choose h
            inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
          else 0
    let srcAct :
        (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, _) => actC c
      | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
      | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
      | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
    let srcBit :
        (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, j) => hdrBit c j
      | Sum.inr (Sum.inl pos) => valExt pos
      | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
      | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
    -- Evaluate every module for arbitrary `assign`, then hand off to `asm_eval_collapse`
    let evalM (assign : AsmVar cap B_v B_p B_pos → Bool) (m : AsmMod cap B_v B_p) : K :=
      (net m).eval (fun p => Sum.elim assign x (wire m p))
    have heZero : ∀ assign, evalM assign .mZero = if assign .vZero = false then 1 else 0 :=
      fun _ => singleVertNet_eval 1 _ _
    have heOne : ∀ assign, evalM assign .mOne = if assign .vOne = true then 1 else 0 :=
      fun _ => singleVertNet_eval 1 _ _
    have heKeyPin : ∀ assign (i : Fin cap) (b : Fin (B_v + B_p)),
        evalM assign (.mKeyPin i b) = if actRec i = false → keyRecBit i b = false then 1 else 0 :=
      fun _ _ _ => singleVertNet_eval 2 _ _
    have heBitPin : ∀ assign (i : Fin cap),
        evalM assign (.mBitPin i) = if actRec i = false → bitRec i = false then 1 else 0 :=
      fun _ _ => singleVertNet_eval 2 _ _
    have heAdjChk : ∀ assign (i : Fin (cap - 1)),
        evalM assign (.mAdjChk i) =
          if actRec ⟨i.1 + 1, by omega⟩ = true →
            actRec ⟨i.1, by omega⟩ = true ∧ assign (.vAdjLe i) = false
          then 1 else 0 := fun _ _ => singleVertNet_eval 3 _ _
    have heAdjLe : ∀ assign (i : Fin (cap - 1)),
        evalM assign (.mAdjLe i) =
          if assign (.vAdjLe i) = decide (keyRec ⟨i.1 + 1, by omega⟩ ≤ keyRec ⟨i.1, by omega⟩)
          then 1 else 0 := by
      intro assign i; dsimp only [evalM, net]
      have hAux : ∀ (y : Fin (2 * (B_v + B_p) + 1) → Bool),
          (bitsToNat (fun b : Fin (B_v + B_p) => y ⟨b.1, by omega⟩) = keyRec ⟨i.1 + 1, by omega⟩) →
          (bitsToNat (fun b : Fin (B_v + B_p) => y ⟨B_v + B_p + b.1, by omega⟩) = keyRec ⟨i.1, by omega⟩) →
          y ⟨2 * (B_v + B_p), by omega⟩ = assign (.vAdjLe i) →
          N_le.eval y =
            if assign (.vAdjLe i) = decide (keyRec ⟨i.1 + 1, by omega⟩ ≤ keyRec ⟨i.1, by omega⟩)
            then 1 else 0 := by
        intro y h1 h2 h3; rw [hLeE]; dsimp only; rw [h1, h2, h3]
      refine hAux (fun p => Sum.elim assign x (wire (.mAdjLe i) p)) ?_ ?_ ?_
      · congr 1; funext b; dsimp only [wire, asmWire]; rw [dif_pos b.2]; rfl
      · congr 1; funext b; dsimp only [wire, asmWire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW]; omega)
      · dsimp only [wire, asmWire]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
    obtain ⟨heExpE, heExpO, heExpI⟩ :=
      asmWire_eval_exp T_cells W_hdr R_out R_in cap B_v B_p B_pos N_expE N_expO N_expI hExpEE hExpOE hExpIE x
    -- Helpers for `mAddExt`, `mAddOut`, `mAddIn`
    have heAddExt : ∀ assign (pos : Fin cap), assign .vZero = false →
        evalM assign (.mAddExt pos) =
          if (if actExt pos = true then W_hdr else 0) + bitsToNat (fun b => assign (.vExtOff pos b)) =
             bitsToNat (fun b => assign (.vExtPort pos b))
          then 1 else 0 := by
      intro assign pos hz
      refine decode_add_eval B_add N_add (fun p => Sum.elim assign x (wire (.mAddExt pos) p)) _ _ _ (hAddE _) ?_ ?_ ?_
      · by_cases ha : actExt pos = true
        · rw [if_pos ha]
          trans bitsToNat (natToBits B_add W_hdr)
          · congr 1; funext i; dsimp only [wire, asmWire, natToBits]; rw [dif_pos i.2]
            cases Nat.testBit W_hdr i.1
            · simp [hz]
            · simp [actExt] at ha ⊢; exact ha
          · exact bitsToNat_natToBits B_add W_hdr (lt_of_le_of_lt hWp (Nat.pow_lt_pow_right (by omega) (by dsimp only [B_add]; omega)))
        · rw [if_neg ha]
          have haf : actExt pos = false := Bool.eq_false_iff.mpr ha
          trans bitsToNat (fun _ : Fin B_add => false)
          · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_pos i.2]
            cases Nat.testBit W_hdr i.1
            · simp [hz]
            · simp [actExt] at haf ⊢; exact haf
          · exact bitsToNat_zero
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_pos then assign (.vExtOff pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_pos (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_pos
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vExtOff pos b))
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_p then assign (.vExtPort pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_neg (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_p
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vExtPort pos b))
    have heAddOut : ∀ assign (pos : Fin cap), assign .vZero = false →
        evalM assign (.mAddOut pos) =
          if bitsToNat (fun b => assign (.vOutBase pos b)) + bitsToNat (fun b => assign (.vOutOff pos b)) =
             bitsToNat (fun b => assign (.vOutPort pos b))
          then 1 else 0 := by
      intro assign pos hz
      refine decode_add_eval B_add N_add (fun p => Sum.elim assign x (wire (.mAddOut pos) p)) _ _ _ (hAddE _) ?_ ?_ ?_
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_p then assign (.vOutBase pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_pos i.2]
          by_cases hi : i.1 < B_p
          · rw [dif_pos hi, dif_pos hi]; rfl
          · rw [dif_neg hi, dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vOutBase pos b))
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_pos then assign (.vOutOff pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_pos (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_pos
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vOutOff pos b))
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_p then assign (.vOutPort pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_neg (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_p
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vOutPort pos b))
    have heAddIn : ∀ assign (pos : Fin cap), assign .vZero = false →
        evalM assign (.mAddIn pos) =
          if bitsToNat (fun b => assign (.vInBase pos b)) + bitsToNat (fun b => assign (.vInOff pos b)) =
             bitsToNat (fun b => assign (.vInPort pos b))
          then 1 else 0 := by
      intro assign pos hz
      refine decode_add_eval B_add N_add (fun p => Sum.elim assign x (wire (.mAddIn pos) p)) _ _ _ (hAddE _) ?_ ?_ ?_
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_p then assign (.vInBase pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_pos i.2]
          by_cases hi : i.1 < B_p
          · rw [dif_pos hi, dif_pos hi]; rfl
          · rw [dif_neg hi, dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vInBase pos b))
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_pos then assign (.vInOff pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_pos (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_pos
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vInOff pos b))
      · trans bitsToNat (fun i : Fin B_add => if hi : i.1 < B_p then assign (.vInPort pos ⟨i.1, hi⟩) else false)
        · congr 1; funext i; dsimp only [wire, asmWire]; rw [dif_neg (by dsimp only [B_add]; omega), dif_neg (by dsimp only [B_add]; omega)]
          by_cases hi : i.1 < B_p
          · rw [dif_pos (by dsimp only [B_add]; omega), dif_pos hi]; dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only [B_add]; omega)
          · rw [dif_neg (by dsimp only [B_add]; omega), dif_neg hi]; exact hz
        · exact bitsToNat_ext_zero (by dsimp only [B_add]; omega) (fun b => assign (.vInPort pos b))
    -- Helper for `mMatch` (evaluated purely in terms of Side A wire values)
    let actA_w : (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
      match s with
      | Sum.inl (c, _) => actC c
      | Sum.inr (Sum.inl pos) => actExt pos
      | Sum.inr (Sum.inr (Sum.inl pos)) => actOut pos
      | Sum.inr (Sum.inr (Sum.inr pos)) => actIn pos
    let keyA_w (assign : AsmVar cap B_v B_p B_pos → Bool) :
        (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
      match s with
      | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
      | Sum.inr (Sum.inl pos) =>
          bitsToNat (fun b => assign (.vExtCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vExtPort pos b))
      | Sum.inr (Sum.inr (Sum.inl pos)) =>
          bitsToNat (fun b => assign (.vOutCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vOutPort pos b))
      | Sum.inr (Sum.inr (Sum.inr pos)) =>
          bitsToNat (fun b => assign (.vInCell pos b)) + 2 ^ B_v * bitsToNat (fun b => assign (.vInPort pos b))
    have heMatch : ∀ assign, assign .vZero = false → assign .vOne = true →
        evalM assign .mMatch =
          if (∀ s₁ s₂, actA_w s₁ = true → actA_w s₂ = true → keyA_w assign s₁ = keyA_w assign s₂ → s₁ = s₂) ∧
             (∀ i₁ i₂ : Fin cap, actRec i₁ = true → actRec i₂ = true → keyRec i₁ = keyRec i₂ → i₁ = i₂) ∧
             (∀ s, actA_w s = true → ∃ i : Fin cap, actRec i = true ∧ keyRec i = keyA_w assign s ∧ bitRec i = srcBit s) ∧
             (∀ i : Fin cap, actRec i = true → ∃ s, actA_w s = true ∧ keyA_w assign s = keyRec i ∧ srcBit s = bitRec i)
          then 1 else 0 := by
      intro assign hz ho; dsimp only [evalM, net]
      let N_A := T_cells * W_hdr + 3 * cap
      refine decode_match_eval T_cells W_hdr cap B_v B_p N_mat hMatE actA_w (keyA_w assign) srcBit
        actRec keyRec bitRec (fun p => Sum.elim assign x (wire .mMatch p)) ?_ ?_ ?_ ?_ ?_ ?_
      · intro a; dsimp only [wire, asmWire]
        have hdiv : a.1 * (1 + (B_v + B_p) + 1) / (1 + (B_v + B_p) + 1) = a.1 := Nat.mul_div_cancel _ (by omega)
        have hmod : a.1 * (1 + (B_v + B_p) + 1) % (1 + (B_v + B_p) + 1) = 0 := Nat.mul_mod_left _ _
        rw [dif_pos (by rw [hdiv]; exact a.2)]
        have hae : (⟨a.1 * (1 + (B_v + B_p) + 1) / (1 + (B_v + B_p) + 1), by rw [hdiv]; exact a.2⟩ : Fin N_A) = a := Fin.ext hdiv
        rw [hae]
        cases hs : sideAEquiv T_cells W_hdr cap a with
        | inl cj => rcases cj with ⟨c, j⟩; dsimp only; rw [dif_pos hmod]; rfl
        | inr r1 =>
          rcases r1 with pos | r2
          · dsimp only; rw [dif_pos hmod]; rfl
          · rcases r2 with pos | pos
            · dsimp only; rw [dif_pos hmod]; rfl
            · dsimp only; rw [dif_pos hmod]; rfl
      · intro a
        have hbit : ∀ b : Fin (B_v + B_p),
            Sum.elim assign x (wire .mMatch ⟨a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1, by
              have h1 : (a.1 + 1) * (1 + (B_v + B_p) + 1) ≤ (N_A + cap) * (1 + (B_v + B_p) + 1) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [asmArity, N_A] at h1 ⊢; omega⟩) =
            match sideAEquiv T_cells W_hdr cap a with
            | Sum.inl (c, j) => natToBits (B_v + B_p) (c.1 + 2 ^ B_v * j.1) b
            | Sum.inr (Sum.inl pos) =>
                if hb : b.1 < B_v then assign (.vExtCell pos ⟨b.1, hb⟩)
                else assign (.vExtPort pos ⟨b.1 - B_v, by omega⟩)
            | Sum.inr (Sum.inr (Sum.inl pos)) =>
                if hb : b.1 < B_v then assign (.vOutCell pos ⟨b.1, hb⟩)
                else assign (.vOutPort pos ⟨b.1 - B_v, by omega⟩)
            | Sum.inr (Sum.inr (Sum.inr pos)) =>
                if hb : b.1 < B_v then assign (.vInCell pos ⟨b.1, hb⟩)
                else assign (.vInPort pos ⟨b.1 - B_v, by omega⟩) := by
          intro b; dsimp only [wire, asmWire]
          have hrew : a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1 = (1 + b.1) + a.1 * (1 + (B_v + B_p) + 1) := by omega
          have hdiv : (a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1) / (1 + (B_v + B_p) + 1) = a.1 := by
            rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1) % (1 + (B_v + B_p) + 1) = 1 + b.1 := by
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [dif_pos (by rw [hdiv]; exact a.2)]
          have hae : (⟨(a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1) / (1 + (B_v + B_p) + 1), by rw [hdiv]; exact a.2⟩ : Fin N_A) = a :=
            Fin.ext hdiv
          rw [hae]
          cases hs : sideAEquiv T_cells W_hdr cap a with
          | inl cj =>
            rcases cj with ⟨c, j⟩
            dsimp only; rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega)]
            have hsub : (a.1 * (1 + (B_v + B_p) + 1) + 1 + b.1) % (1 + (B_v + B_p) + 1) - 1 = b.1 := by rw [hmod]; omega
            rw [hsub]; dsimp only [natToBits]
            cases htb : Nat.testBit (c.1 + 2 ^ B_v * j.1) b.1
            · simp [hz]
            · simp [ho]
          | inr r1 =>
            rcases r1 with pos | r2
            · dsimp only; rw [dif_neg (by rw [hmod]; omega)]
              by_cases hb : b.1 < B_v
              · rw [dif_pos (by rw [hmod]; omega), dif_pos hb]; dsimp only [Sum.elim]; congr 2
                exact Fin.ext (by dsimp only; rw [hmod]; omega)
              · rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega), dif_neg hb]
                dsimp only [Sum.elim]; congr 2
                exact Fin.ext (by dsimp only; rw [hmod]; omega)
            · rcases r2 with pos | pos
              · dsimp only; rw [dif_neg (by rw [hmod]; omega)]
                by_cases hb : b.1 < B_v
                · rw [dif_pos (by rw [hmod]; omega), dif_pos hb]; dsimp only [Sum.elim]; congr 2
                  exact Fin.ext (by dsimp only; rw [hmod]; omega)
                · rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega), dif_neg hb]
                  dsimp only [Sum.elim]; congr 2
                  exact Fin.ext (by dsimp only; rw [hmod]; omega)
              · dsimp only; rw [dif_neg (by rw [hmod]; omega)]
                by_cases hb : b.1 < B_v
                · rw [dif_pos (by rw [hmod]; omega), dif_pos hb]; dsimp only [Sum.elim]; congr 2
                  exact Fin.ext (by dsimp only; rw [hmod]; omega)
                · rw [dif_neg (by rw [hmod]; omega), dif_pos (by rw [hmod]; omega), dif_neg hb]
                  dsimp only [Sum.elim]; congr 2
                  exact Fin.ext (by dsimp only; rw [hmod]; omega)
        trans bitsToNat (fun b : Fin (B_v + B_p) =>
          match sideAEquiv T_cells W_hdr cap a with
          | Sum.inl (c, j) => natToBits (B_v + B_p) (c.1 + 2 ^ B_v * j.1) b
          | Sum.inr (Sum.inl pos) =>
              if hb : b.1 < B_v then assign (.vExtCell pos ⟨b.1, hb⟩)
              else assign (.vExtPort pos ⟨b.1 - B_v, by omega⟩)
          | Sum.inr (Sum.inr (Sum.inl pos)) =>
              if hb : b.1 < B_v then assign (.vOutCell pos ⟨b.1, hb⟩)
              else assign (.vOutPort pos ⟨b.1 - B_v, by omega⟩)
          | Sum.inr (Sum.inr (Sum.inr pos)) =>
              if hb : b.1 < B_v then assign (.vInCell pos ⟨b.1, hb⟩)
              else assign (.vInPort pos ⟨b.1 - B_v, by omega⟩))
        · exact congrArg bitsToNat (funext hbit)
        cases hs : sideAEquiv T_cells W_hdr cap a with
        | inl cj =>
          rcases cj with ⟨c, j⟩; dsimp only [keyA_w]
          refine bitsToNat_natToBits (B_v + B_p) (c.1 + 2 ^ B_v * j.1) ?_
          have hc : c.1 < 2 ^ B_v := lt_of_lt_of_le c.2 hTv
          have hj : j.1 + 1 ≤ 2 ^ B_p := le_trans (Nat.succ_le_of_lt j.2) hWp
          have hm : 2 ^ B_v * (j.1 + 1) ≤ 2 ^ B_v * 2 ^ B_p := Nat.mul_le_mul_left _ hj
          rw [Nat.mul_add, mul_one, ← pow_add] at hm; omega
        | inr r1 =>
          rcases r1 with pos | r2
          · exact bitsToNat_append (fun b => assign (.vExtCell pos b)) (fun b => assign (.vExtPort pos b))
          · rcases r2 with pos | pos
            · exact bitsToNat_append (fun b => assign (.vOutCell pos b)) (fun b => assign (.vOutPort pos b))
            · exact bitsToNat_append (fun b => assign (.vInCell pos b)) (fun b => assign (.vInPort pos b))
      · intro a b; dsimp only [wire, asmWire]
        have hb0 : b.1 = 0 := by omega
        have hrew : a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1 = (1 + (B_v + B_p)) + a.1 * (1 + (B_v + B_p) + 1) := by omega
        have hdiv : (a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1) / (1 + (B_v + B_p) + 1) = a.1 := by
          rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1) % (1 + (B_v + B_p) + 1) = 1 + (B_v + B_p) := by
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [dif_pos (by rw [hdiv]; exact a.2)]
        have hae : (⟨(a.1 * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1) / (1 + (B_v + B_p) + 1), by rw [hdiv]; exact a.2⟩ : Fin N_A) = a :=
          Fin.ext hdiv
        rw [hae]
        cases hs : sideAEquiv T_cells W_hdr cap a with
        | inl cj =>
          rcases cj with ⟨c, j⟩
          dsimp only; rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]; rfl
        | inr r1 =>
          rcases r1 with pos | r2
          · dsimp only; rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]; rfl
          · rcases r2 with pos | pos
            · dsimp only; rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]; rfl
            · dsimp only; rw [dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega), dif_neg (by rw [hmod]; omega)]; rfl
      · intro i; dsimp only [wire, asmWire]
        have hdiv : (N_A + i.1) * (1 + (B_v + B_p) + 1) / (1 + (B_v + B_p) + 1) = N_A + i.1 := Nat.mul_div_cancel _ (by omega)
        have hmod : (N_A + i.1) * (1 + (B_v + B_p) + 1) % (1 + (B_v + B_p) + 1) = 0 := Nat.mul_mod_left _ _
        rw [dif_neg (by rw [hdiv]; dsimp only [N_A]; omega)]; dsimp only [Sum.elim, actRec]; congr 1
        exact Fin.ext (by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW, N_A] at hdiv ⊢
          have hsub : T_cells * W_hdr + 3 * cap + i.1 - (T_cells * W_hdr + 3 * cap) = i.1 := by omega
          rw [hdiv, hmod, hsub]; omega)
      · intro i; congr 1; funext b; dsimp only [wire, asmWire]
        have hrew : (N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1 = (1 + b.1) + (N_A + i.1) * (1 + (B_v + B_p) + 1) := by omega
        have hdiv : ((N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1) / (1 + (B_v + B_p) + 1) = N_A + i.1 := by
          rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : ((N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + b.1) % (1 + (B_v + B_p) + 1) = 1 + b.1 := by
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [dif_neg (by rw [hdiv]; dsimp only [N_A]; omega)]; dsimp only [Sum.elim]; congr 1
        exact Fin.ext (by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW, N_A] at hdiv ⊢
          have hsub : T_cells * W_hdr + 3 * cap + i.1 - (T_cells * W_hdr + 3 * cap) = i.1 := by omega
          rw [hdiv, hmod, hsub]; omega)
      · intro i b; dsimp only [wire, asmWire]
        have hb0 : b.1 = 0 := by omega
        have hrew : (N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1 =
            (1 + (B_v + B_p)) + (N_A + i.1) * (1 + (B_v + B_p) + 1) := by omega
        have hdiv : ((N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1) / (1 + (B_v + B_p) + 1) = N_A + i.1 := by
          rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : ((N_A + i.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1) % (1 + (B_v + B_p) + 1) = 1 + (B_v + B_p) := by
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [dif_neg (by rw [hdiv]; dsimp only [N_A]; omega)]; dsimp only [Sum.elim, bitRec]; congr 1
        exact Fin.ext (by
          dsimp only [hdrSecW, extSecW, outSecW, outRunW, inSecW, inRunW, recW, N_A] at hdiv ⊢
          have hsub : T_cells * W_hdr + 3 * cap + i.1 - (T_cells * W_hdr + 3 * cap) = i.1 := by omega
          rw [hdiv, hmod, hsub]; omega)
    -- Every module evaluates to 0 or 1
    have h01 : ∀ assign (m : AsmMod cap B_v B_p), evalM assign m = 0 ∨ evalM assign m = 1 := by
      intro assign m; cases m with
      | mZero => rw [heZero]; split_ifs <;> simp
      | mOne => rw [heOne]; split_ifs <;> simp
      | mExpExt => exact eq_ite_zero_or_one (hExpEE (fun p => Sum.elim assign x (wire .mExpExt p)))
      | mExpOut => exact eq_ite_zero_or_one (hExpOE (fun p => Sum.elim assign x (wire .mExpOut p)))
      | mExpIn => exact eq_ite_zero_or_one (hExpIE (fun p => Sum.elim assign x (wire .mExpIn p)))
      | mAddExt p => exact eq_ite_zero_or_one (hAddE (fun q => Sum.elim assign x (wire (.mAddExt p) q)))
      | mAddOut p => exact eq_ite_zero_or_one (hAddE (fun q => Sum.elim assign x (wire (.mAddOut p) q)))
      | mAddIn p => exact eq_ite_zero_or_one (hAddE (fun q => Sum.elim assign x (wire (.mAddIn p) q)))
      | mKeyPin i b => rw [heKeyPin]; split_ifs <;> simp
      | mBitPin i => rw [heBitPin]; split_ifs <;> simp
      | mAdjLe i => rw [heAdjLe]; split_ifs <;> simp
      | mAdjChk i => rw [heAdjChk]; split_ifs <;> simp
      | mMatch => exact eq_ite_zero_or_one (hMatE (fun p => Sum.elim assign x (wire .mMatch p)))
    change (∑ assign, ∏ m, evalM assign m) = _
    dsimp only [slotPortAssembleFun]
    exact asm_eval_collapse T_cells W_hdr R_out R_in cap B_v B_p B_pos hTv hWp hCap
      actC hdrBit extLen actExt valExt outLen outCell outBase actOut valOut
      inLen inCell inBase actIn valIn actRec keyRecBit bitRec
      (fun _ => bitsToNat_lt _) (fun _ => bitsToNat_lt _)
      (fun _ => bitsToNat_lt _) (fun _ => bitsToNat_lt _)
      evalM h01 heZero heOne heKeyPin heBitPin heAdjChk heAdjLe
      heExpE heExpO heExpI heAddExt heAddOut heAddIn heMatch
  · -- Size bound
    exact le_trans hNS (asm_compile_size_le T_cells W_hdr R_out R_in cap B_v B_p B_pos
      N_expE N_expO N_expI N_add N_le N_mat hExpES hExpOS hExpIS hAddS hLeS hMatS
      net rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl totW rfl)

end SimpleOmega94.Step2SlotAssemble

open SimpleOmega94

theorem solution :
    ∃ C_asm : ℕ, 1 ≤ C_asm ∧
      -- =======================================================================
      -- PART 1: Single-slot port-record assembly (`slotPortAssembleFun`)
      -- =======================================================================
      ((∀ (T_cells W_hdr R_out R_in cap B_v B_p : ℕ),
          T_cells ≤ 2 ^ B_v → W_hdr ≤ 2 ^ B_p →
          ∀ (actC : Fin T_cells → Bool)
            (hdrBit : Fin T_cells → Fin W_hdr → Bool)
            (extLen : Fin T_cells → ℕ) (valExt : Fin cap → Bool)
            (outLen outCell outBase : Fin R_out → ℕ) (valOut : Fin cap → Bool)
            (inLen inCell inBase : Fin R_in → ℕ) (valIn : Fin cap → Bool),
            let prefExt (c : Fin T_cells) : ℕ :=
              ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
            let totExt : ℕ := ∑ c : Fin T_cells, extLen c
            let prefOut (r : Fin R_out) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
            let totOut : ℕ := ∑ r : Fin R_out, outLen r
            let prefIn (r : Fin R_in) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
            let totInW : ℕ := ∑ r : Fin R_in, inLen r
            let totHdr : ℕ := (Finset.univ.filter fun c : Fin T_cells => actC c = true).card * W_hdr
            totExt ≤ cap → totOut ≤ cap → totInW ≤ cap →
            totHdr + totExt + totOut + totInW ≤ cap →
            (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) →
            (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outCell r < 2 ^ B_v ∧ outBase r + q < 2 ^ B_p) →
            (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inCell r < 2 ^ B_v ∧ inBase r + q < 2 ^ B_p) →
            let srcKey :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
              match s with
              | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
              | Sum.inr (Sum.inl pos) =>
                  if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
                    let c := Classical.choose h
                    c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
                  else 0
              | Sum.inr (Sum.inr (Sum.inl pos)) =>
                  if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
                    let r := Classical.choose h
                    outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
                  else 0
              | Sum.inr (Sum.inr (Sum.inr pos)) =>
                  if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
                    let r := Classical.choose h
                    inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
                  else 0
            let srcAct :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, _) => actC c
              | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
              | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
              | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
            let srcBit :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, j) => hdrBit c j
              | Sum.inr (Sum.inl pos) => valExt pos
              | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
              | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
            (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) →
            ∃! out : (Fin cap → Bool) × (Fin cap → ℕ) × (Fin cap → Bool),
              let actRec := out.1
              let keyRec := out.2.1
              let bitRec := out.2.2
              (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
              (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
                actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
              (∀ s, srcAct s = true →
                ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
              (∀ i : Fin cap, actRec i = true →
                ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)) ∧
       (∀ (K : Type) [Field K] (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ),
          T_cells ≤ 2 ^ B_v → W_hdr ≤ 2 ^ B_p → cap < 2 ^ B_pos →
          let hdrSecW : ℕ := T_cells * (1 + W_hdr)
          let extSecW : ℕ := T_cells * B_pos + 2 * cap
          let outRunW : ℕ := B_pos + B_v + B_p
          let outSecW : ℕ := R_out * outRunW + 2 * cap
          let inRunW : ℕ := B_pos + B_v + B_p
          let inSecW : ℕ := R_in * inRunW + 2 * cap
          let recW : ℕ := 1 + (B_v + B_p) + 1
          let recSecW : ℕ := cap * recW
          let totW : ℕ := hdrSecW + extSecW + outSecW + inSecW + recSecW
          let k_asm : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap))
          let slotPortAssembleFun : (Fin totW → Bool) → K := fun x =>
            let actC (c : Fin T_cells) : Bool :=
              x ⟨c.1 * (1 + W_hdr), by
                have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
            let hdrBit (c : Fin T_cells) (j : Fin W_hdr) : Bool :=
              x ⟨c.1 * (1 + W_hdr) + 1 + j.1, by
                have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
            let extLen (c : Fin T_cells) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + c.1 * B_pos + b.1, by
                  have h1 : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, extSecW] at h1 ⊢; omega⟩
            let actExt (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [totW, extSecW]; omega⟩
            let valExt (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2 + 1, by dsimp only [totW, extSecW]; omega⟩
            let outLen (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let outCell (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let outBase (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let actOut (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [totW, outSecW]; omega⟩
            let valOut (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2 + 1, by dsimp only [totW, outSecW]; omega⟩
            let inLen (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let inCell (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let inBase (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let actIn (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [totW, inSecW]; omega⟩
            let valIn (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2 + 1, by dsimp only [totW, inSecW]; omega⟩
            let actRec (i : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
                have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let keyRec (i : Fin cap) : ℕ :=
              bitsToNat fun b : Fin (B_v + B_p) =>
                x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + b.1, by
                  have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let bitRec (i : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (B_v + B_p), by
                have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let prefExt (c : Fin T_cells) : ℕ :=
              ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
            let totExt : ℕ := ∑ c : Fin T_cells, extLen c
            let prefOut (r : Fin R_out) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
            let totOut : ℕ := ∑ r : Fin R_out, outLen r
            let prefIn (r : Fin R_in) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
            let totInW : ℕ := ∑ r : Fin R_in, inLen r
            let srcKey :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
              match s with
              | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
              | Sum.inr (Sum.inl pos) =>
                  if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
                    let c := Classical.choose h
                    c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
                  else 0
              | Sum.inr (Sum.inr (Sum.inl pos)) =>
                  if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
                    let r := Classical.choose h
                    outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
                  else 0
              | Sum.inr (Sum.inr (Sum.inr pos)) =>
                  if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
                    let r := Classical.choose h
                    inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
                  else 0
            let srcAct :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, _) => actC c
              | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
              | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
              | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
            let srcBit :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, j) => hdrBit c j
              | Sum.inr (Sum.inl pos) => valExt pos
              | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
              | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
            if totExt ≤ cap ∧ totOut ≤ cap ∧ totInW ≤ cap ∧
               (∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt)) ∧
               (∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut)) ∧
               (∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW)) ∧
               (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) ∧
               (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p) ∧
               (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p) ∧
               (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) ∧
               (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
               (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
                 actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
               (∀ s, srcAct s = true →
                 ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
               (∀ i : Fin cap, actRec i = true →
                 ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)
            then 1 else 0
          netVol K slotPortAssembleFun ≤
            C_asm * 2 ^ k_asm * (k_asm + 1) ^ 2 * (B_v + B_p + B_pos + k_asm + 2))) := by
  refine ⟨Step2SlotAssemble.cAsm, by dsimp only [Step2SlotAssemble.cAsm]; omega, ?_, ?_⟩
  · intro T_cells W_hdr R_out R_in cap B_v B_p _hTv _hWp actC hdrBit extLen valExt
      outLen outCell outBase valOut inLen inCell inBase valIn
      prefExt totExt prefOut totOut prefIn totInW totHdr
      hExtCap hOutCap hInCap hTotCap _hBdE _hBdO _hBdI srcKey srcAct srcBit hDisj
    exact Step2SlotAssemble.slotPortAssemble_unique T_cells W_hdr R_out R_in cap B_v B_p
      actC hdrBit extLen valExt outLen outCell outBase valOut inLen inCell inBase valIn
      hExtCap hOutCap hInCap hTotCap hDisj
  · intro K _ T_cells W_hdr R_out R_in cap B_v B_p B_pos hTv hWp hCap
    exact Step2SlotAssemble.slotPortAssemble_bound (K := K) T_cells W_hdr R_out R_in cap B_v B_p B_pos hTv hWp hCap
