-- Prove2me | solution 1 for SimpleOmega94.compression_step2_sharp_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T03:07:24.663774+00:00
-- url     : https://prove2.me/submissions/262226f5-6d9e-4eab-b191-172394ef063d

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_cf.hex_4d.Thm_SimpleOmega94_compression_dyadic_router
import Theorems.hex_9e.hex_9b.Thm_SimpleOmega94_compression_stream_pack
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.Step2SharpTransport

/-! ## Section 1: Core Modular Compilation, Bit Utilities, and Ceiling-Division Gadget -/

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

private lemma singleVertNet_triv {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ} {U : (Fin n → Bool) → K}
    (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = U) : netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, hT, hE, rfl⟩

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type} [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i : ι, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i : ι, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : f i = 0 := (h01 i).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

private lemma sum_ite_eq_val {K : Type} [Field K] {α : Type} {inst : Fintype α}
    (a₀ : α) {dec : ∀ a : α, Decidable (a = a₀)} (v : K) :
    (@Finset.univ α inst).sum (fun a => @ite K (a = a₀) (dec a) v 0) = v := by
  let : Fintype α := inst
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x =
          ∑ assign : IntVar → Bool,
            ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  have hMod := SimpleOmega94.compression_prep.2.2.1 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  obtain ⟨N, hDeg, hEval, hSize⟩ := hMod
  refine ⟨N, fun v => (hDeg v).elim id (fun ⟨r, _⟩ => r.elim0), ?_, ?_⟩
  · intro x
    rw [hEval x]
    refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun m _ => ?_
    rfl
  · refine le_trans hSize ?_
    dsimp only
    have hsum : (∑ m : Mod, ((net m).numVerts + (net m).numIntEdges + 3 * arity m)) ≤
        ∑ m : Mod, 3 * (net m).size := by
      refine Finset.sum_le_sum fun m _ => ?_
      change (net m).numVerts + (net m).numIntEdges + 3 * arity m ≤
        3 * ((net m).numVerts + (net m).numIntEdges + arity m)
      omega
    omega

private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), Fin k.1 → Bool
  let rootNode : Node := ⟨⟨0, by omega⟩, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 1
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) =>
        singleVertNet 1 (fun a => if a 0 = true then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t
    | Sum.inl () => fun _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩) => fun p =>
        if p.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if p.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z) => fun _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hT, funext fun x => ?_⟩
  rw [hE x]
  let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, w i = x ⟨i.1, by omega⟩)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hmid : (∏ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
        (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h01 : ∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 0 ∨
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1 := by
        rintro ⟨k, w, bit⟩
        have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
            if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
            then 1 else 0 := singleVertNet_eval 3 _ _
        rw [hstep]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hiff : (∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1) ↔
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        constructor
        · intro hall k w bit
          have h1 := hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep] at h1
          by_contra hne; rw [if_neg hne] at h1; exact zero_ne_one h1
        · rintro hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep, if_pos (hall k w bit)]
      by_cases hp : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    rw [hroot, hmid]
    by_cases hgood : assign = good
    · subst hgood
      have h1 : good rootNode = true := by simp [good, rootNode]
      have h2 : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit; dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h; refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
          · simpa [Fin.snoc] using (h ⟨k.1, by omega⟩).symm
        · rintro ⟨hw, hb⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq; simpa [Fin.snoc] using hb.symm
      rw [if_pos h1, if_pos h2, one_mul, one_mul, if_pos rfl]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by
          simp [good, funext_iff]
        have hstep : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := singleVertNet_eval 1 _ _
        rw [hstep]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos (hgz.mpr rfl), if_pos rfl]
        · rw [if_neg (mt hgz.mp hzx), if_neg hzx]
      simp_rw [hleaf]
      rw [Finset.prod_eq_single x]
      · rw [if_pos rfl]
      · intro z _ hzx; rw [if_neg hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · rw [if_neg hgood]
      by_cases hcond : assign rootNode = true ∧
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · exfalso; apply hgood; funext ⟨⟨kv, hkv⟩, w⟩
        induction kv with
        | zero =>
          have hw : w = Fin.elim0 := funext fun i => i.elim0
          subst hw; exact hcond.1.trans (by simp [good])
        | succ k ih =>
          let w0 : Fin k → Bool := fun i => w ⟨i.1, by dsimp only; omega⟩
          let bit : Bool := w ⟨k, by dsimp only; omega⟩
          have hw : w = Fin.snoc w0 bit := by
            funext ⟨i, hi⟩
            by_cases hlt : i < k
            · simp [Fin.snoc, hlt, w0]
            · have heq : i = k := by dsimp only at hi; omega
              subst heq; simp [Fin.snoc, bit]
          have hch : (⟨⟨k + 1, hkv⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ w0 bit := by
            simp [childNode, hw]
          rw [hch, hcond.2 ⟨k, by omega⟩ w0 bit, ih (by omega) w0]
          dsimp only [good, childNode]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨hw', hb'⟩ ⟨i, hi⟩
            by_cases hlt : i < k
            · simpa [Fin.snoc, hlt] using hw' ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; simpa [Fin.snoc] using hb'.symm
          · intro h
            refine ⟨fun i => ?_, ?_⟩
            · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
            · simpa [Fin.snoc] using (h ⟨k, by omega⟩).symm
      · by_cases h1 : assign rootNode = true
        · have h2 : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h => hcond ⟨h1, h⟩
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  obtain ⟨N₀, hT₀, hE₀⟩ := exists_trivalent_any n U
  exact Nat.sInf_mem (s := { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s })
    ⟨N₀.size, N₀, hT₀, hE₀, rfl⟩

private lemma bitsToNat_natToBits {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNat (fun b : Fin B => Nat.testBit n b.1) = n := by
  induction B generalizing n with
  | zero => simp [bitsToNat]; omega
  | succ B ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hlt : n / 2 < 2 ^ B := by rw [pow_succ, mul_comm] at hn; omega
    have hsum : (∑ i : Fin B, (if Nat.testBit n (i.1 + 1) then 2 ^ (i.1 + 1) else 0)) =
        2 * bitsToNat (fun i : Fin B => Nat.testBit (n / 2) i.1) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; rw [← Nat.testBit_div_two, pow_succ, mul_comm (2 ^ i.1) 2]; split_ifs <;> simp
    rw [hsum, ih hlt]
    have h0 : (if Nat.testBit n 0 = true then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]; omega

private lemma bitsToNat_testBit {B : ℕ} (a : Fin B → Bool) (i : Fin B) :
    Nat.testBit (bitsToNat a) i.1 = a i := by
  induction B with
  | zero => exact i.elim0
  | succ B ih =>
    have hstep : bitsToNat a = (if a 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin B => a j.succ) := by
      unfold bitsToNat; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]; split_ifs <;> ring
    rw [hstep]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : a 0 <;> simp [Nat.add_mul_mod_self_left]
    | succ j =>
      simp only [Fin.val_succ, ← Nat.testBit_div_two]
      have hdiv : ((if a 0 = true then 1 else 0) + 2 * bitsToNat (fun k : Fin B => a k.succ)) / 2 =
          bitsToNat (fun k : Fin B => a k.succ) := by
        cases a 0 <;> (simp; try omega)
      rw [hdiv, ih (fun k : Fin B => a k.succ) j]

private lemma bitsToNat_injective {B : ℕ} : Function.Injective (bitsToNat (m := B)) := by
  intro a b h; funext i; rw [← bitsToNat_testBit a i, ← bitsToNat_testBit b i, h]

private lemma bitsToNat_zero (B : ℕ) : bitsToNat (fun _ : Fin B => false) = 0 := by
  simp [bitsToNat]

private lemma bitsToNat_eq_zero_iff {B : ℕ} (a : Fin B → Bool) :
    bitsToNat a = 0 ↔ ∀ i : Fin B, a i = false := by
  constructor
  · intro h i; have := bitsToNat_testBit a i; rw [h, Nat.zero_testBit] at this; exact this.symm
  · intro h; simp [bitsToNat, h]

private lemma bitsToNat_append {A B : ℕ} (f : Fin A → Bool) (g : Fin B → Bool) :
    bitsToNat (fun q : Fin (A + B) => if h : q.1 < A then f ⟨q.1, h⟩ else g ⟨q.1 - A, by omega⟩) =
      bitsToNat f + 2 ^ A * bitsToNat g := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (A + j.1 < A) := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    split_ifs <;> simp [pow_add]

private lemma div_lt_of_lt_mul_right {x a b : ℕ} (h : x < a * b) : x / b < a :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm b a]; exact h)

private lemma bitsToNat_append3 {A B : ℕ} (f : Fin A → Bool) (g : Fin B → Bool) (h : Fin B → Bool) :
    bitsToNat (fun t : Fin (A + 2 * B) =>
      if h12 : t.1 < A + B then
        if h1 : t.1 < A then f ⟨t.1, h1⟩ else g ⟨t.1 - A, by omega⟩
      else h ⟨t.1 - (A + B), by omega⟩) =
    bitsToNat f + 2 ^ A * (bitsToNat g + 2 ^ B * bitsToNat h) := by
  have hcast : A + 2 * B = (A + B) + B := by omega
  have hEq : bitsToNat (fun t : Fin (A + 2 * B) =>
      if h12 : t.1 < A + B then
        if h1 : t.1 < A then f ⟨t.1, h1⟩ else g ⟨t.1 - A, by omega⟩
      else h ⟨t.1 - (A + B), by omega⟩) =
      bitsToNat (fun t : Fin ((A + B) + B) =>
        if h12 : t.1 < A + B then
          if h1 : t.1 < A then f ⟨t.1, h1⟩ else g ⟨t.1 - A, by omega⟩
        else h ⟨t.1 - (A + B), by omega⟩) := by
    unfold bitsToNat
    exact Finset.sum_equiv (finCongr hcast) (fun _ => by simp) (fun t _ => by rfl)
  rw [hEq]
  have h1 := bitsToNat_append (A := A + B) (B := B)
    (fun t : Fin (A + B) => if h1 : t.1 < A then f ⟨t.1, h1⟩ else g ⟨t.1 - A, by omega⟩) h
  have h2 := bitsToNat_append (A := A) (B := B) f g
  rw [h1, h2, pow_add]; ring

private lemma div_mod_pair_eq {M a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M)
    (h : a₁ + M * b₁ = a₂ + M * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have hmod : a₁ = a₂ := by
    have h1 := congrArg (· % M) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁,
      Nat.mod_eq_of_lt ha₂] at h1
    exact h1
  subst hmod
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hM (by omega)⟩

private lemma mulConstNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (B c : ℕ) :
    ∃ N : TensorNet K (2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (2 * B) → Bool,
        N.eval x =
          if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) * c =
             bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩)
          then 1 else 0) ∧
      N.size ≤ (3 * C_arith + 40) * (B + 1) ^ 2 := by
  let addFunB : (Fin (3 * B) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B => y ⟨2 * B + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let IntVar := (Fin (B + 1) × Fin B) ⊕ (Fin B × Fin B)
  let vAcc (k : Fin (B + 1)) (j : Fin B) : IntVar := Sum.inl (k, j)
  let vTerm (k j : Fin B) : IntVar := Sum.inr (k, j)
  let Mod := Fin B ⊕ (Fin B × Fin B) ⊕ Fin B ⊕ Fin B ⊕ Fin B
  let arity : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr (Sum.inl _)) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl _ => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl (k, j)) =>
        if c * 2 ^ k.1 < 2 ^ B then
          singleVertNet 2 (fun a => if a 1 = (a 0 && Nat.testBit (c * 2 ^ k.1) j.1) then 1 else 0)
        else
          singleVertNet 2 (fun a => if a 1 = false then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl k)) =>
        if c * 2 ^ k.1 < 2 ^ B then singleVertNet 1 (fun _ => 1)
        else singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => N_add
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
        singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (2 * B)
    | Sum.inl j => fun _ => Sum.inl (vAcc ⟨0, by omega⟩ j)
    | Sum.inr (Sum.inl (k, j)) => fun q =>
        if q.1 = 0 then Sum.inr ⟨k.1, by omega⟩ else Sum.inl (vTerm k j)
    | Sum.inr (Sum.inr (Sum.inl k)) => fun _ => Sum.inr ⟨k.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fun q =>
        if h1 : q.1 < B then Sum.inl (vAcc ⟨k.1, by omega⟩ ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B then Sum.inl (vTerm k ⟨q.1 - B, by omega⟩)
        else Sum.inl (vAcc ⟨k.1 + 1, by omega⟩ ⟨q.1 - 2 * B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => fun q =>
        if q.1 = 0 then Sum.inl (vAcc ⟨B, by omega⟩ j) else Sum.inr ⟨B + j.1, by omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with j | ⟨k, j⟩ | k | k | j
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    · exact hAddT
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x; rw [hE x]
    let aBits (i : Fin B) : Bool := x ⟨i.1, by omega⟩
    let pBits (i : Fin B) : Bool := x ⟨B + i.1, by omega⟩
    let termVal (k : Fin B) : ℕ := if aBits k = true ∧ c * 2 ^ k.1 < 2 ^ B then c * 2 ^ k.1 else 0
    let prefVal (k : ℕ) : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin B => i.1 < k), termVal i
    have hMulExpand : bitsToNat aBits * c = ∑ i : Fin B, (if aBits i then c * 2 ^ i.1 else 0) := by
      unfold bitsToNat; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
    let good : IntVar → Bool
      | Sum.inl (k, j) => Nat.testBit (prefVal k.1) j.1
      | Sum.inr (k, j) => if c * 2 ^ k.1 < 2 ^ B then aBits k && Nat.testBit (c * 2 ^ k.1) j.1 else false
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hTermBits : ∀ k : Fin B,
        bitsToNat (fun j : Fin B => good (vTerm k j)) = termVal k := by
      intro k; dsimp only [good, vTerm, termVal]
      by_cases hlt : c * 2 ^ k.1 < 2 ^ B
      · simp only [hlt, ↓reduceIte]
        cases ha : aBits k
        · simp [bitsToNat_zero]
        · simp [bitsToNat_natToBits hlt]
      · simp only [hlt, ↓reduceIte, bitsToNat_zero, and_false]
    have hPrefStep : ∀ k : Fin B, prefVal (k.1 + 1) = prefVal k.1 + termVal k := by
      intro k; dsimp only [prefVal]
      have hfs : Finset.univ.filter (fun i : Fin B => i.1 < k.1 + 1) =
          insert k (Finset.univ.filter (fun i : Fin B => i.1 < k.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi; by_cases he : i.1 = k.1
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> omega
      rw [hfs, Finset.sum_insert (by simp), add_comm]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if bitsToNat aBits * c = bitsToNat pBits then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with j | ⟨k, j⟩ | k | k | j
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;>
            simp only [h, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;>
            simp only [h, ↓reduceIte, singleVertNet_eval] <;> (try split_ifs) <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ bitsToNat aBits * c = bitsToNat pBits) := by
        constructor
        · intro hall
          have hNoOvf : ∀ k : Fin B, ¬ (c * 2 ^ k.1 < 2 ^ B) → aBits k = false := by
            intro k hge
            have h1 := hall (Sum.inr (Sum.inr (Sum.inl k))); dsimp only [net, wire] at h1
            simp only [hge, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
            exact h1
          have hTermEq : ∀ k j : Fin B, assign (vTerm k j) = good (vTerm k j) := by
            intro k j
            have h1 := hall (Sum.inr (Sum.inl (k, j))); dsimp only [net, wire, arity] at h1
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · simp only [hlt, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simpa [good, vTerm, hlt, aBits] using h1
            · simp only [hlt, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simpa [good, vTerm, hlt] using h1
          have hAccVal : ∀ (kv : ℕ) (hkv : kv ≤ B),
              bitsToNat (fun j : Fin B => assign (vAcc ⟨kv, by omega⟩ j)) = prefVal kv := by
            intro kv
            induction kv with
            | zero =>
              intro _
              have h0 : ∀ j : Fin B, assign (vAcc ⟨0, by omega⟩ j) = false := fun j => by
                have h1 := hall (Sum.inl j); dsimp only [net, wire] at h1
                rw [singleVertNet_eval, hite1] at h1; exact h1
              rw [(bitsToNat_eq_zero_iff _).mpr h0]; dsimp only [prefVal]; simp
            | succ k ih =>
              intro hk
              have h1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
              change N_add.eval _ = 1 at h1; rw [hAddE] at h1; dsimp only [addFunB] at h1
              rw [hite1] at h1
              have ha : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨j.1, by dsimp only [arity]; omega⟩)) = prefVal k := by
                rw [← ih (by omega)]; congr 1; funext j; dsimp only [wire]; simp [j.2]
              have hb : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨B + j.1, by dsimp only [arity]; omega⟩)) = termVal ⟨k, by omega⟩ := by
                rw [← hTermBits ⟨k, by omega⟩]; congr 1; funext j; dsimp only [wire]
                have h1' : ¬ (B + j.1 < B) := by omega
                have h2' : B + j.1 < 2 * B := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, hTermEq]
              have hc : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun j : Fin B => assign (vAcc ⟨k + 1, by omega⟩ j)) := by
                congr 1; funext j; dsimp only [wire]
                have h1' : ¬ (2 * B + j.1 < B) := by omega
                have h2' : ¬ (2 * B + j.1 < 2 * B) := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
              rw [ha, hb, hc] at h1
              rw [← h1, hPrefStep ⟨k, by omega⟩]
          have hAccEq : ∀ (k : Fin (B + 1)) (j : Fin B), assign (vAcc k j) = good (vAcc k j) := by
            intro k j
            have hv := hAccVal k.1 (by omega)
            have hlt : prefVal k.1 < 2 ^ B := hv ▸ bitsToNat_lt _
            have hbi : (fun j' : Fin B => assign (vAcc k j')) =
                (fun j' : Fin B => Nat.testBit (prefVal k.1) j'.1) :=
              bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)
            exact congrFun hbi j
          have hAss : assign = good := by
            funext u; rcases u with ⟨k, j⟩ | ⟨k, j⟩
            · exact hAccEq k j
            · exact hTermEq k j
          have hProd : bitsToNat (fun j : Fin B => assign (vAcc ⟨B, by omega⟩ j)) = bitsToNat pBits := by
            congr 1; funext j
            have h1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1; exact h1
          have hEqMul : bitsToNat aBits * c = prefVal B := by
            rw [hMulExpand]; dsimp only [prefVal]
            have hallB : Finset.univ.filter (fun i : Fin B => i.1 < B) = Finset.univ :=
              Finset.filter_true_of_mem fun i _ => i.2
            rw [hallB]; refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [termVal]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · cases ha : aBits k <;> simp [hlt]
            · simp [hlt, hNoOvf k hlt]
          exact ⟨hAss, hEqMul.trans ((hAccVal B le_rfl).symm.trans hProd)⟩
        · rintro ⟨rfl, hmul⟩ m
          have hPlt : bitsToNat aBits * c < 2 ^ B := hmul ▸ bitsToNat_lt pBits
          have hNoOvf : ∀ k : Fin B, ¬ (c * 2 ^ k.1 < 2 ^ B) → aBits k = false := by
            intro k hge
            cases ha : aBits k
            · rfl
            · exfalso
              have h1 := Finset.single_le_sum (f := fun i : Fin B => if aBits i then c * 2 ^ i.1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              rw [if_pos ha, ← hMulExpand] at h1; omega
          have hPrefLe : ∀ k : Fin (B + 1), prefVal k.1 < 2 ^ B := by
            intro k
            have h1 : prefVal k.1 ≤ bitsToNat aBits * c := by
              rw [hMulExpand]; dsimp only [prefVal]
              refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [termVal]
              by_cases h1 : aBits i = true <;> by_cases h2 : c * 2 ^ i.1 < 2 ^ B <;> simp [h1, h2]
            omega
          have hPrefB : prefVal B = bitsToNat aBits * c := by
            rw [hMulExpand]; dsimp only [prefVal]
            have hallB : Finset.univ.filter (fun i : Fin B => i.1 < B) = Finset.univ :=
              Finset.filter_true_of_mem fun i _ => i.2
            rw [hallB]; refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [termVal]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · cases ha : aBits k <;> simp [hlt]
            · simp [hlt, hNoOvf k hlt]
          rcases m with j | ⟨k, j⟩ | k | k | j
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            dsimp only [good, vAcc, prefVal]; simp
          · dsimp only [net, wire, arity]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B <;>
              simp only [hlt, ↓reduceIte, singleVertNet_eval, Fin.val_zero, Fin.val_one,
                Nat.one_ne_zero, Sum.elim_inl, Sum.elim_inr, good, vTerm, aBits]
          · dsimp only [net, wire, arity]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · simp only [hlt, ↓reduceIte, singleVertNet_eval]
            · simp only [hlt, ↓reduceIte, singleVertNet_eval, hite1, Sum.elim_inr]
              exact hNoOvf k hlt
          · change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            have ha : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨j.1, by dsimp only [arity]; omega⟩)) = prefVal k.1 := by
              have hfun : (fun j : Fin B => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨j.1, by dsimp only [arity]; omega⟩)) =
                  (fun j : Fin B => Nat.testBit (prefVal k.1) j.1) := by
                funext j; dsimp only [wire]; simp [j.2, good, vAcc]
              rw [hfun, bitsToNat_natToBits (hPrefLe ⟨k.1, by omega⟩)]
            have hb : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨B + j.1, by dsimp only [arity]; omega⟩)) = termVal k := by
              rw [← hTermBits k]; congr 1; funext j; dsimp only [wire]
              have h1' : ¬ (B + j.1 < B) := by omega
              have h2' : B + j.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            have hc : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) = prefVal (k.1 + 1) := by
              have hfun : (fun j : Fin B => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) =
                  (fun j : Fin B => Nat.testBit (prefVal (k.1 + 1)) j.1) := by
                funext j; dsimp only [wire]
                have h1' : ¬ (2 * B + j.1 < B) := by omega
                have h2' : ¬ (2 * B + j.1 < 2 * B) := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, good, vAcc]
              rw [hfun, bitsToNat_natToBits (hPrefLe ⟨k.1 + 1, by omega⟩)]
            rw [ha, hb, hc, hPrefStep k]
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
              Sum.elim_inr, good, vAcc, hPrefB, hmul]
            exact bitsToNat_testBit pBits j
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : bitsToNat aBits * c = bitsToNat pBits
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ j : Fin B, 3 * (net (Sum.inl j)).size) = 6 * B := by
      have : ∀ j : Fin B, 3 * (net (Sum.inl j)).size = 6 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s2 : (∑ p : Fin B × Fin B, 3 * (net (Sum.inr (Sum.inl p))).size) = 9 * (B * B) := by
      have : ∀ p : Fin B × Fin B, 3 * (net (Sum.inr (Sum.inl p))).size = 9 := fun ⟨k, j⟩ => by
        dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s3 : (∑ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inl k)))).size) = 6 * B := by
      have : ∀ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inl k)))).size = 6 := fun k => by
        dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s4 : (∑ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).size) ≤
        3 * C_arith * (B + 1) ^ 2 := by
      have : ∀ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).size = 3 * N_add.size :=
        fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hA : N_add.size ≤ C_arith * (B + 1) := by rw [hAddSz]; exact hAdd B
      calc B * (3 * N_add.size) ≤ (B + 1) * (3 * (C_arith * (B + 1))) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3 hA)
        _ = 3 * C_arith * (B + 1) ^ 2 := by ring
    have s5 : (∑ j : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))).size) = 9 * B := by
      have : ∀ j : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have hcard : Fintype.card IntVar = (B + 1) * B + B * B := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hB2 : B ≤ (B + 1) ^ 2 := by nlinarith
    have hBB : B * B ≤ (B + 1) ^ 2 := by nlinarith
    have hB1B : (B + 1) * B ≤ (B + 1) ^ 2 := by nlinarith
    rw [s1, s2, s3, s5, hcard]
    nlinarith

private lemma divCeilConstNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (B w : ℕ) (hw : 1 ≤ w) :
    ∃ N : TensorNet K (2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (2 * B) → Bool,
        let L := bitsToNat fun i : Fin B => x ⟨i.1, by omega⟩
        let q := bitsToNat fun i : Fin B => x ⟨B + i.1, by omega⟩
        N.eval x = if q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w then 1 else 0) ∧
      N.size ≤ (15 * C_arith + 150) * (B + 1) ^ 2 := by
  obtain ⟨N_mul, hMulT, hMulE, hMulSz⟩ := mulConstNet_exists (K := K) C_arith hAdd B w
  let addFunB : (Fin (3 * B) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B => y ⟨2 * B + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let leFunB : (Fin (2 * B + 1) → Bool) → K := fun y =>
    if y ⟨2 * B, by omega⟩ =
        decide (bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunB
  let IntVar := Unit ⊕ Unit ⊕ Fin B ⊕ Fin B
  let vF : IntVar := Sum.inl ()
  let vT : IntVar := Sum.inr (Sum.inl ())
  let vQW (i : Fin B) : IntVar := Sum.inr (Sum.inr (Sum.inl i))
  let vRem (i : Fin B) : IntVar := Sum.inr (Sum.inr (Sum.inr i))
  let Mod := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => 2 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 3 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 2 * B + 1
  let cCap : ℕ := min (w - 1) (2 ^ B - 1)
  have hcCap_lt : cCap < 2 ^ B := by
    have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  let net' : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl ()) => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl ())) => N_mul
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => N_add
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => N_le
  let wire' : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (2 * B)
    | Sum.inl () => fun _ => Sum.inl vF
    | Sum.inr (Sum.inl ()) => fun _ => Sum.inl vT
    | Sum.inr (Sum.inr (Sum.inl ())) => fun q =>
        if h : q.1 < B then Sum.inr ⟨B + q.1, by omega⟩
        else Sum.inl (vQW ⟨q.1 - B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => fun q =>
        if h1 : q.1 < B then Sum.inr ⟨q.1, by omega⟩
        else if h2 : q.1 < 2 * B then Sum.inl (vRem ⟨q.1 - B, by omega⟩)
        else Sum.inl (vQW ⟨q.1 - 2 * B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun q =>
        if h1 : q.1 < B then Sum.inl (vRem ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B then
          if Nat.testBit cCap (q.1 - B) then Sum.inl vT else Sum.inl vF
        else Sum.inl vT
  have hTriv : ∀ m : Mod, (net' m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact hMulT
    · exact hAddT
    · exact hLeT
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net' hTriv wire'
  refine ⟨N, hT, ?_, ?_⟩
  · intro x L q; rw [hE x]
    let good : IntVar → Bool
      | Sum.inl () => false
      | Sum.inr (Sum.inl ()) => true
      | Sum.inr (Sum.inr (Sum.inl i)) => Nat.testBit (q * w) i.1
      | Sum.inr (Sum.inr (Sum.inr i)) => Nat.testBit (q * w - L) i.1
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net' m).eval (fun p => Sum.elim assign x (wire' m p))) =
        if assign = good then if q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w then 1 else 0 else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 0 ∨
          (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
        · dsimp only [net', arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net', arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_mul.eval _ = 0 ∨ _; rw [hMulE]; split_ifs <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 1) ↔
          (assign = good ∧ q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w) := by
        constructor
        · intro hall
          have hF : assign vF = false := by
            have h1 := hall (Sum.inl ()); dsimp only [net', wire'] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT' : assign vT = true := by
            have h1 := hall (Sum.inr (Sum.inl ())); dsimp only [net', wire'] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hM := hall (Sum.inr (Sum.inr (Sum.inl ())))
          change N_mul.eval _ = 1 at hM; rw [hMulE, hite1] at hM
          have hM1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q := by
            dsimp only [q]; congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hM2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vQW i)) := by
            congr 1; funext i; dsimp only [wire']
            have hnot : ¬ (B + i.1 < B) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hM1, hM2] at hM
          have hA := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          change N_add.eval _ = 1 at hA; rw [hAddE] at hA; dsimp only [addFunB] at hA; rw [hite1] at hA
          have hA1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = L := by
            dsimp only [L]; congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hA2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vRem i)) := by
            congr 1; funext i; dsimp only [wire']
            have h1' : ¬ (B + i.1 < B) := by omega
            have h2' : B + i.1 < 2 * B := by omega
            simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          have hA3 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨2 * B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vQW i)) := by
            congr 1; funext i; dsimp only [wire']
            have h1' : ¬ (2 * B + i.1 < B) := by omega
            have h2' : ¬ (2 * B + i.1 < 2 * B) := by omega
            simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hA1, hA2, hA3] at hA
          have hL := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          change N_le.eval _ = 1 at hL; rw [hLeE] at hL; dsimp only [leFunB] at hL; rw [hite1] at hL
          have hL1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vRem i)) := by
            congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hL2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = cCap := by
            have hfun : (fun i : Fin B => Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨B + i.1, by dsimp only [arity]; omega⟩)) = (fun i : Fin B => Nat.testBit cCap i.1) := by
              funext i; dsimp only [wire']
              have h1' : ¬ (B + i.1 < B) := by omega
              have h2' : B + i.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
              cases Nat.testBit cCap i.1 <;> simp [hF, hT']
            rw [hfun, bitsToNat_natToBits hcCap_lt]
          have hL3 : Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨2 * B, by dsimp only [arity]; omega⟩) = true := by
            dsimp only [wire']
            have h1' : ¬ (2 * B < B) := by omega
            simp [h1', hT']
          rw [hL1, hL2, hL3] at hL
          have hRemLe : bitsToNat (fun i : Fin B => assign (vRem i)) ≤ cCap := of_decide_eq_true hL.symm
          have hRemLt : bitsToNat (fun i : Fin B => assign (vRem i)) < w := by
            have : cCap ≤ w - 1 := min_le_left _ _; omega
          have hQWlt : q * w < 2 ^ B := hM ▸ bitsToNat_lt _
          have hRemEq : bitsToNat (fun i : Fin B => assign (vRem i)) = q * w - L := by omega
          have hQWEq : (fun i : Fin B => assign (vQW i)) = (fun i : Fin B => Nat.testBit (q * w) i.1) :=
            bitsToNat_injective (hM.symm.trans (bitsToNat_natToBits hQWlt).symm)
          have hRemBits : (fun i : Fin B => assign (vRem i)) = (fun i : Fin B => Nat.testBit (q * w - L) i.1) :=
            bitsToNat_injective (hRemEq.trans (bitsToNat_natToBits (by omega)).symm)
          have hAss : assign = good := by
            funext u; rcases u with ⟨⟩ | ⟨⟩ | i | i
            · exact hF
            · exact hT'
            · exact congrFun hQWEq i
            · exact congrFun hRemBits i
          exact ⟨hAss, hQWlt, by omega, by omega⟩
        · rintro ⟨rfl, hQWlt, hLle, hQWub⟩ m
          have hQWbits : bitsToNat (fun i : Fin B => good (vQW i)) = q * w := bitsToNat_natToBits hQWlt
          have hRembits : bitsToNat (fun i : Fin B => good (vRem i)) = q * w - L :=
            bitsToNat_natToBits (by omega)
          rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
          · dsimp only [net', wire']; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net', wire']; rw [singleVertNet_eval, hite1]; rfl
          · change N_mul.eval _ = 1; rw [hMulE, hite1]
            have hM1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q := by
              dsimp only [q]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hM2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = q * w := by
              rw [← hQWbits]; congr 1; funext i; dsimp only [wire']
              have hnot : ¬ (B + i.1 < B) := by omega
              simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            rw [hM1, hM2]
          · change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            have hA1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = L := by
              dsimp only [L]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hA2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = q * w - L := by
              rw [← hRembits]; congr 1; funext i; dsimp only [wire']
              have h1' : ¬ (B + i.1 < B) := by omega
              have h2' : B + i.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            have hA3 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨2 * B + i.1, by dsimp only [arity]; omega⟩)) = q * w := by
              rw [← hQWbits]; congr 1; funext i; dsimp only [wire']
              have h1' : ¬ (2 * B + i.1 < B) := by omega
              have h2' : ¬ (2 * B + i.1 < 2 * B) := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            rw [hA1, hA2, hA3]; omega
          · change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            have hL1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q * w - L := by
              rw [← hRembits]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hL2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = cCap := by
              have hfun : (fun i : Fin B => Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                  ⟨B + i.1, by dsimp only [arity]; omega⟩)) = (fun i : Fin B => Nat.testBit cCap i.1) := by
                funext i; dsimp only [wire']
                have h1' : ¬ (B + i.1 < B) := by omega
                have h2' : B + i.1 < 2 * B := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit cCap i.1 <;> rfl
              rw [hfun, bitsToNat_natToBits hcCap_lt]
            have hL3 : Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨2 * B, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire']
              have h1' : ¬ (2 * B < B) := by omega
              simp [h1', good, vT]
            rw [hL1, hL2, hL3]
            symm; exact decide_eq_true (le_min (by omega) (by omega))
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ u : Unit, 3 * (net' (Sum.inl u)).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have s2 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inl u))).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have s3 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inl u)))).size) = 3 * N_mul.size := by
      rw [Fintype.sum_unique]
    have s4 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))).size) = 3 * N_add.size := by
      rw [Fintype.sum_unique]
    have s5 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))).size) = 3 * N_le.size := by
      rw [Fintype.sum_unique]
    have hcard : Fintype.card IntVar = 2 + 2 * B := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]; omega
    have hA : N_add.size ≤ C_arith * (B + 1) := by rw [hAddSz]; exact hAdd B
    have hL : N_le.size ≤ C_arith * (B + 1) := by rw [hLeSz]; exact hLe B
    have hB1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hCA1 : C_arith * (B + 1) ≤ C_arith * (B + 1) ^ 2 := Nat.mul_le_mul_left C_arith hB1
    rw [s1, s2, s3, s4, s5, hcard]
    nlinarith

private lemma divCeil_iff_mul_bounds {L w q : ℕ} (hw : 1 ≤ w) :
    (L ≤ q * w ∧ q * w < L + w) ↔ q = (L + w - 1) / w := by
  have hw0 : 0 < w := by omega
  have hmod := Nat.div_add_mod (L + w - 1) w
  have hlt := Nat.mod_lt (L + w - 1) hw0
  rw [mul_comm w] at hmod
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : q * w ≤ L + w - 1 := by omega
    have h4 : L + w - 1 < (q + 1) * w := by rw [Nat.add_mul, one_mul]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hltq | hgtq
    · have := Nat.mul_le_mul_right w (show q + 1 ≤ (L + w - 1) / w by omega); omega
    · have := Nat.mul_le_mul_right w (show (L + w - 1) / w + 1 ≤ q by omega)
      rw [Nat.add_mul, one_mul] at this; omega
  · rintro rfl; omega

private lemma prefSum_add_le_tot {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), f j) + f i ≤ ∑ j : Fin n, f j := by
  have hsplit : (∑ j : Fin n, f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j.1 < i.1)), f j) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hge : f i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j.1 < i.1)), f j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
  omega

private lemma prefSum_mono {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (hij : i.1 < j.1) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i.1), f k) + f i ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j.1), f k := by
  have hsub : insert i (Finset.univ.filter (fun k : Fin n => k.1 < i.1)) ⊆
      Finset.univ.filter (fun k : Fin n => k.1 < j.1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk <;> omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp), add_comm] at h1
  exact h1

/-- Canonical bijection `(Σ i : Fin n, Fin (f i)) ≃ Fin (∑ i : Fin n, f i)` sending
    `⟨i, k⟩ ↦ (∑ i' < i, f i') + k`. -/
private def sigmaFinEquiv {n : ℕ} (f : Fin n → ℕ) :
    (Σ i : Fin n, Fin (f i)) ≃ Fin (∑ i : Fin n, f i) := by
  let pref (i : Fin n) : ℕ := ∑ i' ∈ Finset.univ.filter (fun i' : Fin n => i'.1 < i.1), f i'
  let fwd : (Σ i : Fin n, Fin (f i)) → Fin (∑ i : Fin n, f i) := fun ⟨i, k⟩ =>
    ⟨pref i + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 (pref i)) (prefSum_add_le_tot f i)⟩
  have hInj : Function.Injective fwd := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have hval : pref i₁ + k₁.1 = pref i₂ + k₂.1 := congrArg Fin.val h
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have hm := prefSum_mono f hlt; have := k₁.2; dsimp only [pref] at hval; omega
    · have hi : i₁ = i₂ := Fin.ext heq; subst hi
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have hm := prefSum_mono f hgt; have := k₂.2; dsimp only [pref] at hval; omega
  have hCard : Fintype.card (Σ i : Fin n, Fin (f i)) = Fintype.card (Fin (∑ i : Fin n, f i)) := by
    simp [Fintype.card_sigma]
  exact Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hInj, hCard⟩)

private lemma sigmaFinEquiv_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (k : Fin (f i)) :
    (sigmaFinEquiv f ⟨i, k⟩).1 =
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin n => i'.1 < i.1), f i') + k.1 := rfl


/-! ## Section 3: Part 2 — Global Multi-Slot Wide-Chunk Stream Transport -/

private def stK (cap : ℕ) (w_chk D : ℕ) : ℕ :=
  (cap + w_chk - 1) / w_chk + D

private def stSlotW (D B_s B_e B_pos cap : ℕ) : ℕ :=
  D * (B_e + B_pos) + cap * (1 + B_s + B_pos + 1)

private def stSlotOff {S : ℕ} (cap : Fin S → ℕ) (D B_s B_e B_pos : ℕ) (i : Fin S) : ℕ :=
  ∑ i' ∈ Finset.univ.filter (fun i' : Fin S => i'.1 < i.1), stSlotW D B_s B_e B_pos (cap i')

private lemma stSlotOff_add_le {S : ℕ} (cap : Fin S → ℕ) (D B_s B_e B_pos : ℕ) (i : Fin S) :
    stSlotOff cap D B_s B_e B_pos i + stSlotW D B_s B_e B_pos (cap i) ≤
      ∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i') :=
  prefSum_add_le_tot (fun i' => stSlotW D B_s B_e B_pos (cap i')) i

private inductive StSideVar {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) where
  | vNumChk (i : Fin S) (d : Fin D) (b : Fin B_pos)
  | vActChk (i : Fin S) (k : Fin (stK (cap i) w_chk D))
  | vStrChk (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (b : Fin B_s)
  | vCidxChk (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (b : Fin B_pos)
  | vPayChk (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (q : Fin w_chk)
  | vActTag (i : Fin S) (k : Fin (stK (cap i) w_chk D))
  | vEidChk (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (b : Fin B_e)
  | vLenChk (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (b : Fin B_pos)
  | vOffTag (i : Fin S) (k : Fin (stK (cap i) w_chk D)) (b : Fin B_pos)

private def stSideVarEquiv {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) :
    StSideVar cap D w_chk B_s B_e B_pos ≃
      (Fin S × Fin D × Fin B_pos) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D)) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin B_s) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin B_pos) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin w_chk) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D)) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin B_e) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin B_pos) ⊕
      (Σ i : Fin S, Fin (stK (cap i) w_chk D) × Fin B_pos) where
  toFun := fun
    | .vNumChk i d b => Sum.inl (i, d, b)
    | .vActChk i k => Sum.inr (Sum.inl ⟨i, k⟩)
    | .vStrChk i k b => Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩))
    | .vCidxChk i k b => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩)))
    | .vPayChk i k q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, q⟩))))
    | .vActTag i k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k⟩)))))
    | .vEidChk i k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩))))))
    | .vLenChk i k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩)))))))
    | .vOffTag i k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, k, b⟩)))))))
  invFun := fun
    | Sum.inl (i, d, b) => .vNumChk i d b
    | Sum.inr (Sum.inl ⟨i, k⟩) => .vActChk i k
    | Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩)) => .vStrChk i k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩))) => .vCidxChk i k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, q⟩)))) => .vPayChk i k q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k⟩))))) => .vActTag i k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩)))))) => .vEidChk i k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, k, b⟩))))))) => .vLenChk i k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, k, b⟩))))))) => .vOffTag i k b
  left_inv := by rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
  right_inv := by
    rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl

private instance instFintypeStSideVar {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) :
    Fintype (StSideVar cap D w_chk B_s B_e B_pos) :=
  Fintype.ofEquiv _ (stSideVarEquiv cap D w_chk B_s B_e B_pos).symm

private lemma card_stSideVar {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) :
    Fintype.card (StSideVar cap D w_chk B_s B_e B_pos) =
      ∑ i : Fin S, (D * B_pos + stK (cap i) w_chk D * (2 + B_s + B_e + 3 * B_pos + w_chk)) := by
  rw [Fintype.card_congr (stSideVarEquiv cap D w_chk B_s B_e B_pos)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have h1 : S * (D * B_pos) = ∑ _i : Fin S, D * B_pos := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [h1]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

private def stPackWire {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) (i : Fin S)
    (p : Fin (D * B_pos + cap i * (1 + B_s + B_pos + 1) +
      stK (cap i) w_chk D * (1 + B_s + B_pos + w_chk))) :
    StSideVar cap D w_chk B_s B_e B_pos ⊕ Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) :=
  let bitRecW := 1 + B_s + B_pos + 1
  let chkRecW := 1 + B_s + B_pos + w_chk
  let off := stSlotOff cap D B_s B_e B_pos i
  have ho := stSlotOff_add_le cap D B_s B_e B_pos i
  if h1 : p.1 < D * B_pos then
    have hBp : 0 < B_pos := by
      by_contra h0
      have hB0 : B_pos = 0 := by omega
      have hmul0 : D * B_pos = 0 := by rw [hB0, Nat.mul_zero]
      omega
    let d := p.1 / B_pos
    let b := p.1 % B_pos
    have hd : d < D := div_lt_of_lt_mul_right h1
    have hb : b < B_pos := Nat.mod_lt p.1 hBp
    Sum.inr ⟨off + d * (B_e + B_pos) + B_e + b, by
      have hm := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at hm; dsimp only [off, stSlotW] at ho ⊢; omega⟩
  else if h2 : p.1 < D * B_pos + cap i * bitRecW then
    let r := p.1 - D * B_pos
    Sum.inr ⟨off + D * (B_e + B_pos) + r, by
      dsimp only [off, stSlotW, bitRecW] at ho h2 ⊢; omega⟩
  else
    have hCR : 0 < chkRecW := by dsimp only [chkRecW]; omega
    let r := p.1 - (D * B_pos + cap i * bitRecW)
    let k := r / chkRecW
    let q := r % chkRecW
    have hrLt : r < stK (cap i) w_chk D * chkRecW := by
      have := p.2; dsimp only [r, bitRecW, chkRecW] at h2 this ⊢; omega
    have hk : k < stK (cap i) w_chk D := div_lt_of_lt_mul_right hrLt
    have hq : q < chkRecW := Nat.mod_lt r hCR
    if hq0 : q = 0 then Sum.inl (.vActChk i ⟨k, hk⟩)
    else if hq1 : q < 1 + B_s then Sum.inl (.vStrChk i ⟨k, hk⟩ ⟨q - 1, by omega⟩)
    else if hq2 : q < 1 + B_s + B_pos then Sum.inl (.vCidxChk i ⟨k, hk⟩ ⟨q - 1 - B_s, by omega⟩)
    else Sum.inl (.vPayChk i ⟨k, hk⟩ ⟨q - (1 + B_s + B_pos), by dsimp only [chkRecW] at hq; omega⟩)

private lemma stPackWire_eval {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) (i : Fin S)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool)
    (sideAssign : StSideVar cap D w_chk B_s B_e B_pos → Bool) :
    let bitRecW := 1 + B_s + B_pos + 1
    let chkRecW := 1 + B_s + B_pos + w_chk
    let K_i := stK (cap i) w_chk D
    let totW := D * B_pos + cap i * bitRecW + K_i * chkRecW
    let f (p : Fin totW) : Bool := Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i p)
    let ho := stSlotOff_add_le cap D B_s B_e B_pos i
    (∀ (d : Fin D) (b : Fin B_pos),
      f ⟨d.1 * B_pos + b.1, by
        have h1 := Nat.mul_le_mul_right B_pos (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW]; omega⟩ =
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩) ∧
    (∀ (r : ℕ) (hr : r < cap i * bitRecW),
      f ⟨D * B_pos + r, by dsimp only [totW]; omega⟩ =
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + r, by
        dsimp only [stSlotW, bitRecW] at ho hr ⊢; omega⟩) ∧
    (∀ (k : Fin K_i),
      f ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW, by
        have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩ =
      sideAssign (.vActChk i k)) ∧
    (∀ (k : Fin K_i) (b : Fin B_s),
      f ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩ =
      sideAssign (.vStrChk i k b)) ∧
    (∀ (k : Fin K_i) (b : Fin B_pos),
      f ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩ =
      sideAssign (.vCidxChk i k b)) ∧
    (∀ (k : Fin K_i) (q : Fin w_chk),
      f ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + q.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩ =
      sideAssign (.vPayChk i k q)) := by
  intro bitRecW chkRecW K_i totW f ho
  have hCR : 0 < chkRecW := by dsimp only [chkRecW]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d b
    have hBp : 0 < B_pos := by have := b.2; omega
    have h1 : d.1 * B_pos + b.1 < D * B_pos := by
      have hm := Nat.mul_le_mul_right B_pos (by omega : d.1 + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at hm; omega
    have hd : (d.1 * B_pos + b.1) / B_pos = d.1 := by
      rw [mul_comm, Nat.mul_add_div hBp, Nat.div_eq_of_lt b.2, add_zero]
    have hm : (d.1 * B_pos + b.1) % B_pos = b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
    dsimp only [f, stPackWire]; simp only [h1, ↓reduceDIte, hd, hm, Sum.elim_inr]
  · intro r hr
    have h1 : ¬ (D * B_pos + r < D * B_pos) := by omega
    have h2 : D * B_pos + r < D * B_pos + cap i * (1 + B_s + B_pos + 1) := by dsimp only [bitRecW] at hr; omega
    dsimp only [f, stPackWire, bitRecW]
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]
  · intro k
    have h1 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) < D * B_pos) := by omega
    have h2 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) <
        D * B_pos + cap i * (1 + B_s + B_pos + 1)) := by omega
    have hd : (k.1 * (1 + B_s + B_pos + w_chk)) / (1 + B_s + B_pos + w_chk) = k.1 := Nat.mul_div_cancel _ hCR
    have hm : (k.1 * (1 + B_s + B_pos + w_chk)) % (1 + B_s + B_pos + w_chk) = 0 := Nat.mul_mod_left _ _
    dsimp only [f, stPackWire, bitRecW, chkRecW]
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, hd, hm, Sum.elim_inl, Fin.eta]
  · intro k b
    have h1 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + b.1 < D * B_pos) := by omega
    have h2 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + b.1 <
        D * B_pos + cap i * (1 + B_s + B_pos + 1)) := by omega
    have hsub : D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + b.1 -
        (D * B_pos + cap i * (1 + B_s + B_pos + 1)) = k.1 * (1 + B_s + B_pos + w_chk) + (1 + b.1) := by omega
    have hd : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + b.1)) / (1 + B_s + B_pos + w_chk) = k.1 := by
      rw [mul_comm, Nat.mul_add_div hCR, Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + b.1)) % (1 + B_s + B_pos + w_chk) = 1 + b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hq0 : 1 + b.1 ≠ 0 := by omega
    have hq1 : 1 + b.1 < 1 + B_s := by omega
    dsimp only [f, stPackWire, bitRecW, chkRecW]
    simp only [h1, h2, ↓reduceDIte, hsub, hd, hm, hq0, hq1, Nat.add_sub_cancel_left, Sum.elim_inl, Fin.eta]
  · intro k b
    have h1 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + b.1 < D * B_pos) := by omega
    have h2 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + b.1 <
        D * B_pos + cap i * (1 + B_s + B_pos + 1)) := by omega
    have hsub : D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + b.1 -
        (D * B_pos + cap i * (1 + B_s + B_pos + 1)) = k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + b.1) := by omega
    have hd : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + b.1)) / (1 + B_s + B_pos + w_chk) = k.1 := by
      rw [mul_comm, Nat.mul_add_div hCR, Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + b.1)) % (1 + B_s + B_pos + w_chk) = 1 + B_s + b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hq0 : 1 + B_s + b.1 ≠ 0 := by omega
    have hq1 : ¬ (1 + B_s + b.1 < 1 + B_s) := by omega
    have hq2 : 1 + B_s + b.1 < 1 + B_s + B_pos := by omega
    have hs : 1 + B_s + b.1 - 1 - B_s = b.1 := by omega
    dsimp only [f, stPackWire, bitRecW, chkRecW]
    simp only [h1, h2, ↓reduceDIte, hsub, hd, hm, hq0, hq1, hq2, hs, Sum.elim_inl, Fin.eta]
  · intro k q
    have h1 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + B_pos + q.1 < D * B_pos) := by omega
    have h2 : ¬ (D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + B_pos + q.1 <
        D * B_pos + cap i * (1 + B_s + B_pos + 1)) := by omega
    have hsub : D * B_pos + cap i * (1 + B_s + B_pos + 1) + k.1 * (1 + B_s + B_pos + w_chk) + 1 + B_s + B_pos + q.1 -
        (D * B_pos + cap i * (1 + B_s + B_pos + 1)) = k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + B_pos + q.1) := by omega
    have hd : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + B_pos + q.1)) / (1 + B_s + B_pos + w_chk) = k.1 := by
      rw [mul_comm, Nat.mul_add_div hCR, Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (k.1 * (1 + B_s + B_pos + w_chk) + (1 + B_s + B_pos + q.1)) % (1 + B_s + B_pos + w_chk) = 1 + B_s + B_pos + q.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hq0 : 1 + B_s + B_pos + q.1 ≠ 0 := by omega
    have hq1 : ¬ (1 + B_s + B_pos + q.1 < 1 + B_s) := by omega
    have hq2 : ¬ (1 + B_s + B_pos + q.1 < 1 + B_s + B_pos) := by omega
    have hs : 1 + B_s + B_pos + q.1 - (1 + B_s + B_pos) = q.1 := by omega
    dsimp only [f, stPackWire, bitRecW, chkRecW]
    simp only [h1, h2, ↓reduceDIte, hsub, hd, hm, hq0, hq1, hq2, hs, Sum.elim_inl, Fin.eta]

private def stTagWire {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) (i : Fin S)
    (p : Fin (D * (B_pos + (B_e + B_pos)) + stK (cap i) w_chk D * (1 + (B_e + B_pos) + B_pos))) :
    StSideVar cap D w_chk B_s B_e B_pos ⊕ Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) :=
  let runW := B_pos + (B_e + B_pos)
  let bufW := 1 + (B_e + B_pos) + B_pos
  let off := stSlotOff cap D B_s B_e B_pos i
  have ho := stSlotOff_add_le cap D B_s B_e B_pos i
  if h1 : p.1 < D * runW then
    have hRW : 0 < runW := by
      by_contra h0; have : runW = 0 := by omega
      rw [this, Nat.mul_zero] at h1; omega
    let d := p.1 / runW
    let q := p.1 % runW
    have hd : d < D := div_lt_of_lt_mul_right h1
    have hq : q < runW := Nat.mod_lt p.1 hRW
    if hq1 : q < B_pos then Sum.inl (.vNumChk i ⟨d, hd⟩ ⟨q, hq1⟩)
    else
      Sum.inr ⟨off + d * (B_e + B_pos) + (q - B_pos), by
        have hm := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at hm; dsimp only [off, stSlotW, runW] at ho hq ⊢; omega⟩
  else
    have hBW : 0 < bufW := by dsimp only [bufW]; omega
    let r := p.1 - D * runW
    let k := r / bufW
    let q := r % bufW
    have hrLt : r < stK (cap i) w_chk D * bufW := by
      have := p.2; dsimp only [r, runW, bufW] at h1 this ⊢; omega
    have hk : k < stK (cap i) w_chk D := div_lt_of_lt_mul_right hrLt
    have hq : q < bufW := Nat.mod_lt r hBW
    if hq0 : q = 0 then Sum.inl (.vActTag i ⟨k, hk⟩)
    else if hq1 : q < 1 + B_e then Sum.inl (.vEidChk i ⟨k, hk⟩ ⟨q - 1, by omega⟩)
    else if hq2 : q < 1 + B_e + B_pos then Sum.inl (.vLenChk i ⟨k, hk⟩ ⟨q - 1 - B_e, by omega⟩)
    else Sum.inl (.vOffTag i ⟨k, hk⟩ ⟨q - (1 + B_e + B_pos), by dsimp only [bufW] at hq; omega⟩)

private lemma stTagWire_eval {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ) (i : Fin S)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool)
    (sideAssign : StSideVar cap D w_chk B_s B_e B_pos → Bool) :
    let runW := B_pos + (B_e + B_pos)
    let bufW := 1 + (B_e + B_pos) + B_pos
    let K_i := stK (cap i) w_chk D
    let f (p : Fin (D * runW + K_i * bufW)) : Bool :=
      Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i p)
    let ho := stSlotOff_add_le cap D B_s B_e B_pos i
    (∀ (d : Fin D) (b : Fin B_pos),
      f ⟨d.1 * runW + b.1, by
        have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩ =
      sideAssign (.vNumChk i d b)) ∧
    (∀ (d : Fin D) (b : Fin (B_e + B_pos)),
      f ⟨d.1 * runW + B_pos + b.1, by
        have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩ =
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩) ∧
    (∀ (k : Fin K_i),
      f ⟨D * runW + k.1 * bufW, by
        have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bufW] at h1 ⊢; omega⟩ =
      sideAssign (.vActTag i k)) ∧
    (∀ (k : Fin K_i) (b : Fin (B_e + B_pos)),
      f ⟨D * runW + k.1 * bufW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bufW] at h1 ⊢; omega⟩ =
      if hb : b.1 < B_e then sideAssign (.vEidChk i k ⟨b.1, hb⟩)
      else sideAssign (.vLenChk i k ⟨b.1 - B_e, by omega⟩)) ∧
    (∀ (k : Fin K_i) (b : Fin B_pos),
      f ⟨D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bufW] at h1 ⊢; omega⟩ =
      sideAssign (.vOffTag i k b)) := by
  intro runW bufW K_i f ho
  have hBW : 0 < bufW := by dsimp only [bufW]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d b
    have hRW : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have h1 : d.1 * runW + b.1 < D * runW := by
      have hm := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at hm; dsimp only [runW] at hm ⊢; omega
    have hd : (d.1 * runW + b.1) / runW = d.1 := by
      rw [mul_comm, Nat.mul_add_div hRW, Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + b.1) % runW = b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    dsimp only [runW] at h1 hd hm
    dsimp only [f, stTagWire, runW]
    simp only [h1, ↓reduceDIte, hd, hm, b.2, Sum.elim_inl, Fin.eta]
  · intro d b
    have hRW : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have h1 : d.1 * runW + B_pos + b.1 < D * runW := by
      have hm := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at hm; dsimp only [runW] at hm ⊢; omega
    have hd : (d.1 * runW + B_pos + b.1) / runW = d.1 := by
      rw [Nat.add_assoc, mul_comm, Nat.mul_add_div hRW,
        Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + B_pos + b.1) % runW = B_pos + b.1 := by
      rw [Nat.add_assoc, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    have hq1 : ¬ (B_pos + b.1 < B_pos) := by omega
    dsimp only [runW] at h1 hd hm
    dsimp only [f, stTagWire, runW]
    simp only [h1, ↓reduceDIte, hd, hm, hq1, Nat.add_sub_cancel_left, Sum.elim_inr]
  · intro k
    have h1 : ¬ (D * runW + k.1 * bufW < D * runW) := by omega
    have hd : (k.1 * bufW) / bufW = k.1 := Nat.mul_div_cancel _ hBW
    have hm : (k.1 * bufW) % bufW = 0 := Nat.mul_mod_left _ _
    dsimp only [runW, bufW] at h1 hd hm
    dsimp only [f, stTagWire, runW, bufW]
    simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hd, hm, Sum.elim_inl, Fin.eta]
  · intro k b
    have h1 : ¬ (D * runW + k.1 * bufW + 1 + b.1 < D * runW) := by omega
    have hsub : D * runW + k.1 * bufW + 1 + b.1 - D * runW = k.1 * bufW + (1 + b.1) := by omega
    have hd : (k.1 * bufW + (1 + b.1)) / bufW = k.1 := by
      rw [mul_comm, Nat.mul_add_div hBW, Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (k.1 * bufW + (1 + b.1)) % bufW = 1 + b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    have hq0 : 1 + b.1 ≠ 0 := by omega
    dsimp only [runW, bufW] at h1 hsub hd hm
    dsimp only [f, stTagWire, runW, bufW]
    simp only [h1, ↓reduceDIte, hsub, hd, hm, hq0]
    by_cases hb : b.1 < B_e
    · have hq1 : 1 + b.1 < 1 + B_e := by omega
      simp only [hb, hq1, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, Fin.eta]
    · have hq1 : ¬ (1 + b.1 < 1 + B_e) := by omega
      have hq2 : 1 + b.1 < 1 + B_e + B_pos := by omega
      have hs : 1 + b.1 - 1 - B_e = b.1 - B_e := by omega
      simp only [hb, hq1, hq2, ↓reduceDIte, hs, Sum.elim_inl, Fin.eta]
  · intro k b
    have h1 : ¬ (D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1 < D * runW) := by omega
    have hsub : D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1 - D * runW =
        k.1 * bufW + (1 + B_e + B_pos + b.1) := by omega
    have hd : (k.1 * bufW + (1 + B_e + B_pos + b.1)) / bufW = k.1 := by
      rw [mul_comm, Nat.mul_add_div hBW, Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (k.1 * bufW + (1 + B_e + B_pos + b.1)) % bufW = 1 + B_e + B_pos + b.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    have hq0 : 1 + B_e + B_pos + b.1 ≠ 0 := by omega
    have hq1 : ¬ (1 + B_e + B_pos + b.1 < 1 + B_e) := by omega
    have hq2 : ¬ (1 + B_e + B_pos + b.1 < 1 + B_e + B_pos) := by omega
    have hs : 1 + B_e + B_pos + b.1 - (1 + B_e + B_pos) = b.1 := by omega
    dsimp only [runW, bufW] at h1 hsub hd hm
    dsimp only [f, stTagWire, runW, bufW]
    simp only [h1, ↓reduceDIte, hsub, hd, hm, hq0, hq1, hq2, hs, Sum.elim_inl, Fin.eta]

private def stBijWire {S_src S_dst : ℕ} (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (p : Fin (((∑ i : Fin S_src, stK (cap_src i) w_chk D_out) +
               (∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in)) *
              (B_e + 2 * B_pos + w_chk + 1))) :
    (StSideVar cap_src D_out w_chk B_s_out B_e B_pos ⊕
     StSideVar cap_dst D_in w_chk B_s_in B_e B_pos) ⊕
    Fin ((∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)) +
         (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j))) :=
  let N_src := ∑ i : Fin S_src, stK (cap_src i) w_chk D_out
  let N_dst := ∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in
  let w := B_e + 2 * B_pos + w_chk
  let idx := p.1 / (w + 1)
  let off := p.1 % (w + 1)
  have hoff : off < w + 1 := Nat.mod_lt p.1 (by omega)
  if hsrc : idx < N_src then
    let ik := (sigmaFinEquiv (fun i : Fin S_src => stK (cap_src i) w_chk D_out)).symm ⟨idx, hsrc⟩
    if h0 : off = 0 then Sum.inl (Sum.inl (.vActChk ik.1 ik.2))
    else if h1 : off < 1 + B_e then Sum.inl (Sum.inl (.vEidChk ik.1 ik.2 ⟨off - 1, by omega⟩))
    else if h2 : off < 1 + B_e + B_pos then Sum.inl (Sum.inl (.vLenChk ik.1 ik.2 ⟨off - 1 - B_e, by omega⟩))
    else if h3 : off < 1 + B_e + 2 * B_pos then Sum.inl (Sum.inl (.vCidxChk ik.1 ik.2 ⟨off - 1 - B_e - B_pos, by omega⟩))
    else Sum.inl (Sum.inl (.vPayChk ik.1 ik.2 ⟨off - (1 + B_e + 2 * B_pos), by dsimp only [w] at hoff; omega⟩))
  else
    have hidxLt : idx < N_src + N_dst := div_lt_of_lt_mul_right p.2
    let jk := (sigmaFinEquiv (fun j : Fin S_dst => stK (cap_dst j) w_chk D_in)).symm ⟨idx - N_src, by omega⟩
    if h0 : off = 0 then Sum.inl (Sum.inr (.vActChk jk.1 jk.2))
    else if h1 : off < 1 + B_e then Sum.inl (Sum.inr (.vEidChk jk.1 jk.2 ⟨off - 1, by omega⟩))
    else if h2 : off < 1 + B_e + B_pos then Sum.inl (Sum.inr (.vLenChk jk.1 jk.2 ⟨off - 1 - B_e, by omega⟩))
    else if h3 : off < 1 + B_e + 2 * B_pos then Sum.inl (Sum.inr (.vCidxChk jk.1 jk.2 ⟨off - 1 - B_e - B_pos, by omega⟩))
    else Sum.inl (Sum.inr (.vPayChk jk.1 jk.2 ⟨off - (1 + B_e + 2 * B_pos), by dsimp only [w] at hoff; omega⟩))

private lemma stBijWire_eval {S_src S_dst : ℕ} (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (x : Fin ((∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)) +
              (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j))) → Bool)
    (assign : StSideVar cap_src D_out w_chk B_s_out B_e B_pos ⊕
              StSideVar cap_dst D_in w_chk B_s_in B_e B_pos → Bool) :
    let eSrc := sigmaFinEquiv (fun i : Fin S_src => stK (cap_src i) w_chk D_out)
    let eDst := sigmaFinEquiv (fun j : Fin S_dst => stK (cap_dst j) w_chk D_in)
    let N_src := ∑ i : Fin S_src, stK (cap_src i) w_chk D_out
    let N_dst := ∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in
    let w := B_e + 2 * B_pos + w_chk
    let f (p : Fin ((N_src + N_dst) * (w + 1))) : Bool :=
      Sum.elim assign x (stBijWire cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos p)
    (∀ (i : Fin S_src) (k : Fin (stK (cap_src i) w_chk D_out)),
      let idx := eSrc ⟨i, k⟩
      f ⟨idx.1 * (w + 1), by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : idx.1 + 1 ≤ N_src + N_dst)
        rw [Nat.add_mul, one_mul] at h1; omega⟩ = assign (Sum.inl (.vActChk i k)) ∧
      bitsToNat (fun t : Fin (B_e + 2 * B_pos) =>
        f ⟨idx.1 * (w + 1) + 1 + t.1, by
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : idx.1 + 1 ≤ N_src + N_dst)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩) =
        bitsToNat (fun b : Fin B_e => assign (Sum.inl (.vEidChk i k b))) +
          2 ^ B_e * (bitsToNat (fun b : Fin B_pos => assign (Sum.inl (.vLenChk i k b))) +
            2 ^ B_pos * bitsToNat (fun b : Fin B_pos => assign (Sum.inl (.vCidxChk i k b)))) ∧
      ∀ q : Fin w_chk,
        f ⟨idx.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1), by
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : idx.1 + 1 ≤ N_src + N_dst)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩ =
        assign (Sum.inl (.vPayChk i k q))) ∧
    (∀ (j : Fin S_dst) (k : Fin (stK (cap_dst j) w_chk D_in)),
      let idx := eDst ⟨j, k⟩
      f ⟨(N_src + idx.1) * (w + 1), by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src + idx.1 + 1 ≤ N_src + N_dst)
        rw [Nat.add_mul, one_mul] at h1; omega⟩ = assign (Sum.inr (.vActChk j k)) ∧
      bitsToNat (fun t : Fin (B_e + 2 * B_pos) =>
        f ⟨(N_src + idx.1) * (w + 1) + 1 + t.1, by
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src + idx.1 + 1 ≤ N_src + N_dst)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩) =
        bitsToNat (fun b : Fin B_e => assign (Sum.inr (.vEidChk j k b))) +
          2 ^ B_e * (bitsToNat (fun b : Fin B_pos => assign (Sum.inr (.vLenChk j k b))) +
            2 ^ B_pos * bitsToNat (fun b : Fin B_pos => assign (Sum.inr (.vCidxChk j k b)))) ∧
      ∀ q : Fin w_chk,
        f ⟨(N_src + idx.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1), by
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src + idx.1 + 1 ≤ N_src + N_dst)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩ =
        assign (Sum.inr (.vPayChk j k q))) := by
  intro eSrc eDst N_src N_dst w f
  have hwp : 0 < w + 1 := by omega
  constructor
  · intro i k idx
    have hik : (sigmaFinEquiv (fun i : Fin S_src => stK (cap_src i) w_chk D_out)).symm idx = ⟨i, k⟩ :=
      eSrc.symm_apply_apply ⟨i, k⟩
    refine ⟨?_, ?_, ?_⟩
    · have hd0 : (idx.1 * (w + 1)) / (w + 1) = idx.1 := Nat.mul_div_cancel _ hwp
      have hm0 : (idx.1 * (w + 1)) % (w + 1) = 0 := Nat.mul_mod_left _ _
      have hidxLt : idx.1 < ∑ i : Fin S_src, stK (cap_src i) w_chk D_out := idx.2
      dsimp only [w] at hd0 hm0
      dsimp only [f, stBijWire, w, N_src]
      simp only [hd0, hm0, hidxLt, ↓reduceDIte, Sum.elim_inl]
      have hEq : (⟨idx.1 * (B_e + 2 * B_pos + w_chk + 1) / (B_e + 2 * B_pos + w_chk + 1),
          by rw [hd0]; exact hidxLt⟩ : Fin (∑ i, stK (cap_src i) w_chk D_out)) = idx := Fin.ext hd0
      rw [hEq, hik]
    · have hKey : (fun t : Fin (B_e + 2 * B_pos) =>
          f ⟨idx.1 * (w + 1) + 1 + t.1, by
            have h1 := Nat.mul_le_mul_right (w + 1) (by omega : idx.1 + 1 ≤ N_src + N_dst)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩) =
          (fun t : Fin (B_e + 2 * B_pos) =>
            if h12 : t.1 < B_e + B_pos then
              if h1 : t.1 < B_e then assign (Sum.inl (.vEidChk i k ⟨t.1, h1⟩))
              else assign (Sum.inl (.vLenChk i k ⟨t.1 - B_e, by omega⟩))
            else assign (Sum.inl (.vCidxChk i k ⟨t.1 - (B_e + B_pos), by omega⟩))) := by
        funext t
        have hd : (idx.1 * (w + 1) + 1 + t.1) / (w + 1) = idx.1 := by
          rw [Nat.add_assoc, mul_comm, Nat.mul_add_div hwp,
            Nat.div_eq_of_lt (by dsimp only [w]; omega), add_zero]
        have hm : (idx.1 * (w + 1) + 1 + t.1) % (w + 1) = 1 + t.1 := by
          rw [Nat.add_assoc, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by dsimp only [w]; omega)]
        have hne0 : 1 + t.1 ≠ 0 := by omega
        have hidxLt : idx.1 < ∑ i : Fin S_src, stK (cap_src i) w_chk D_out := idx.2
        dsimp only [w] at hd hm
        dsimp only [f, stBijWire, w, N_src]
        simp only [hd, hm, hidxLt, ↓reduceDIte, hne0]
        have hEq : (⟨(idx.1 * (B_e + 2 * B_pos + w_chk + 1) + 1 + t.1) / (B_e + 2 * B_pos + w_chk + 1),
            by rw [hd]; exact hidxLt⟩ : Fin (∑ i, stK (cap_src i) w_chk D_out)) = idx := Fin.ext hd
        by_cases h1 : t.1 < B_e
        · have h1a : 1 + t.1 < 1 + B_e := by omega
          have h12 : t.1 < B_e + B_pos := by omega
          simp only [h1a, h12, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hEq, hik]
        · have h1a : ¬ (1 + t.1 < 1 + B_e) := by omega
          by_cases h12 : t.1 < B_e + B_pos
          · have h2a : 1 + t.1 < 1 + B_e + B_pos := by omega
            have hs : 1 + t.1 - 1 - B_e = t.1 - B_e := by omega
            simp only [h1a, h2a, h12, h1, ↓reduceDIte, hs, Sum.elim_inl]
            rw [hEq, hik]
          · have h2a : ¬ (1 + t.1 < 1 + B_e + B_pos) := by omega
            have h3a : 1 + t.1 < 1 + B_e + 2 * B_pos := by omega
            have hs : 1 + t.1 - 1 - B_e - B_pos = t.1 - (B_e + B_pos) := by omega
            simp only [h1a, h2a, h3a, h12, ↓reduceDIte, hs, Sum.elim_inl]
            rw [hEq, hik]
      rw [hKey]
      exact bitsToNat_append3 (fun b => assign (Sum.inl (.vEidChk i k b)))
        (fun b => assign (Sum.inl (.vLenChk i k b)))
        (fun b => assign (Sum.inl (.vCidxChk i k b)))
    · intro q
      have hd : (idx.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1)) / (w + 1) = idx.1 := by
        have : idx.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1) =
            (w + 1) * idx.1 + (1 + B_e + 2 * B_pos + q.1) := by ring
        rw [this, Nat.mul_add_div hwp, Nat.div_eq_of_lt (by dsimp only [w]; omega), add_zero]
      have hm : (idx.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1)) % (w + 1) = 1 + B_e + 2 * B_pos + q.1 := by
        have : idx.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1) =
            idx.1 * (w + 1) + (1 + B_e + 2 * B_pos + q.1) := by ring
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [w]; omega)]
      have hne0 : 1 + B_e + 2 * B_pos + q.1 ≠ 0 := by omega
      have hn1 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e) := by omega
      have hn2 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e + B_pos) := by omega
      have hn3 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e + 2 * B_pos) := by omega
      have hs : 1 + B_e + 2 * B_pos + q.1 - (1 + B_e + 2 * B_pos) = q.1 := by omega
      have hidxLt : idx.1 < ∑ i : Fin S_src, stK (cap_src i) w_chk D_out := idx.2
      dsimp only [w] at hd hm
      dsimp only [f, stBijWire, w, N_src]
      simp only [hd, hm, hidxLt, ↓reduceDIte, hne0, hn1, hn2, hn3, hs, Sum.elim_inl]
      have hEq : (⟨(idx.1 * (B_e + 2 * B_pos + w_chk + 1) + 1 + (B_e + 2 * B_pos + q.1)) /
            (B_e + 2 * B_pos + w_chk + 1), by rw [hd]; exact hidxLt⟩ :
          Fin (∑ i, stK (cap_src i) w_chk D_out)) = idx := Fin.ext hd
      rw [hEq, hik]
  · intro j k idx
    have hge : ¬ (N_src + idx.1 < N_src) := by omega
    have hjk : (sigmaFinEquiv (fun j : Fin S_dst => stK (cap_dst j) w_chk D_in)).symm idx = ⟨j, k⟩ :=
      eDst.symm_apply_apply ⟨j, k⟩
    refine ⟨?_, ?_, ?_⟩
    · have hd0 : ((N_src + idx.1) * (w + 1)) / (w + 1) = N_src + idx.1 := Nat.mul_div_cancel _ hwp
      have hm0 : ((N_src + idx.1) * (w + 1)) % (w + 1) = 0 := Nat.mul_mod_left _ _
      dsimp only [w, N_src] at hd0 hm0 hge
      dsimp only [f, stBijWire, w, N_src]
      simp only [hd0, hm0, hge, ↓reduceDIte, Sum.elim_inl]
      have hEq : (⟨((∑ i, stK (cap_src i) w_chk D_out) + idx.1) * (B_e + 2 * B_pos + w_chk + 1) /
            (B_e + 2 * B_pos + w_chk + 1) - (∑ i, stK (cap_src i) w_chk D_out),
          by rw [hd0, Nat.add_sub_cancel_left]; exact idx.2⟩ :
          Fin (∑ j, stK (cap_dst j) w_chk D_in)) = idx :=
        Fin.ext (by dsimp only; rw [hd0, Nat.add_sub_cancel_left])
      rw [hEq, hjk]
    · have hKey : (fun t : Fin (B_e + 2 * B_pos) =>
          f ⟨(N_src + idx.1) * (w + 1) + 1 + t.1, by
            have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src + idx.1 + 1 ≤ N_src + N_dst)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [w] at h1 ⊢; omega⟩) =
          (fun t : Fin (B_e + 2 * B_pos) =>
            if h12 : t.1 < B_e + B_pos then
              if h1 : t.1 < B_e then assign (Sum.inr (.vEidChk j k ⟨t.1, h1⟩))
              else assign (Sum.inr (.vLenChk j k ⟨t.1 - B_e, by omega⟩))
            else assign (Sum.inr (.vCidxChk j k ⟨t.1 - (B_e + B_pos), by omega⟩))) := by
        funext t
        have hd : ((N_src + idx.1) * (w + 1) + 1 + t.1) / (w + 1) = N_src + idx.1 := by
          rw [Nat.add_assoc, mul_comm, Nat.mul_add_div hwp,
            Nat.div_eq_of_lt (by dsimp only [w]; omega), add_zero]
        have hm : ((N_src + idx.1) * (w + 1) + 1 + t.1) % (w + 1) = 1 + t.1 := by
          rw [Nat.add_assoc, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by dsimp only [w]; omega)]
        have hne0 : 1 + t.1 ≠ 0 := by omega
        dsimp only [w, N_src] at hd hm hge
        dsimp only [f, stBijWire, w, N_src]
        simp only [hd, hm, hge, ↓reduceDIte, hne0]
        have hEq : (⟨(((∑ i, stK (cap_src i) w_chk D_out) + idx.1) * (B_e + 2 * B_pos + w_chk + 1) + 1 + t.1) /
              (B_e + 2 * B_pos + w_chk + 1) - (∑ i, stK (cap_src i) w_chk D_out),
            by rw [hd, Nat.add_sub_cancel_left]; exact idx.2⟩ :
            Fin (∑ j, stK (cap_dst j) w_chk D_in)) = idx :=
          Fin.ext (by dsimp only; rw [hd, Nat.add_sub_cancel_left])
        by_cases h1 : t.1 < B_e
        · have h1a : 1 + t.1 < 1 + B_e := by omega
          have h12 : t.1 < B_e + B_pos := by omega
          simp only [h1a, h12, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hEq, hjk]
        · have h1a : ¬ (1 + t.1 < 1 + B_e) := by omega
          by_cases h12 : t.1 < B_e + B_pos
          · have h2a : 1 + t.1 < 1 + B_e + B_pos := by omega
            have hs : 1 + t.1 - 1 - B_e = t.1 - B_e := by omega
            simp only [h1a, h2a, h12, h1, ↓reduceDIte, hs, Sum.elim_inl]
            rw [hEq, hjk]
          · have h2a : ¬ (1 + t.1 < 1 + B_e + B_pos) := by omega
            have h3a : 1 + t.1 < 1 + B_e + 2 * B_pos := by omega
            have hs : 1 + t.1 - 1 - B_e - B_pos = t.1 - (B_e + B_pos) := by omega
            simp only [h1a, h2a, h3a, h12, ↓reduceDIte, hs, Sum.elim_inl]
            rw [hEq, hjk]
      rw [hKey]
      exact bitsToNat_append3 (fun b => assign (Sum.inr (.vEidChk j k b)))
        (fun b => assign (Sum.inr (.vLenChk j k b)))
        (fun b => assign (Sum.inr (.vCidxChk j k b)))
    · intro q
      have hd : ((N_src + idx.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1)) / (w + 1) = N_src + idx.1 := by
        have : (N_src + idx.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1) =
            (w + 1) * (N_src + idx.1) + (1 + B_e + 2 * B_pos + q.1) := by ring
        rw [this, Nat.mul_add_div hwp, Nat.div_eq_of_lt (by dsimp only [w]; omega), add_zero]
      have hm : ((N_src + idx.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1)) % (w + 1) =
          1 + B_e + 2 * B_pos + q.1 := by
        have : (N_src + idx.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1) =
            (N_src + idx.1) * (w + 1) + (1 + B_e + 2 * B_pos + q.1) := by ring
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [w]; omega)]
      have hne0 : 1 + B_e + 2 * B_pos + q.1 ≠ 0 := by omega
      have hn1 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e) := by omega
      have hn2 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e + B_pos) := by omega
      have hn3 : ¬ (1 + B_e + 2 * B_pos + q.1 < 1 + B_e + 2 * B_pos) := by omega
      have hs : 1 + B_e + 2 * B_pos + q.1 - (1 + B_e + 2 * B_pos) = q.1 := by omega
      dsimp only [w, N_src] at hd hm hge
      dsimp only [f, stBijWire, w, N_src]
      simp only [hd, hm, hge, ↓reduceDIte, hne0, hn1, hn2, hn3, hs, Sum.elim_inl]
      have hEq : (⟨(((∑ i, stK (cap_src i) w_chk D_out) + idx.1) * (B_e + 2 * B_pos + w_chk + 1) +
            1 + (B_e + 2 * B_pos + q.1)) / (B_e + 2 * B_pos + w_chk + 1) -
            (∑ i, stK (cap_src i) w_chk D_out),
          by rw [hd, Nat.add_sub_cancel_left]; exact idx.2⟩ :
          Fin (∑ j, stK (cap_dst j) w_chk D_in)) = idx :=
        Fin.ext (by dsimp only; rw [hd, Nat.add_sub_cancel_left])
      rw [hEq, hjk]

/-- Reusable per-side network bundle for Part 2: fetches `N_pack i` (`chunkStreamPackFun`) and
    `N_tag i` (`batcherRunExpandFun`) for every slot `i : Fin S` cleanly. -/
private lemma st_side_nets {K : Type} [Field K] {S : ℕ} (cap : Fin S → ℕ)
    (D w_chk B_s B_e B_pos : ℕ) (hw : 1 ≤ w_chk) (hBs : D ≤ 2 ^ B_s)
    (hBp : ∀ i : Fin S, cap i + w_chk + D < 2 ^ B_pos) :
    let C_sp := Classical.choose SimpleOmega94.compression_stream_pack
    let bitRecW := 1 + B_s + B_pos + 1
    let chkRecW := 1 + B_s + B_pos + w_chk
    let runW := B_pos + (B_e + B_pos)
    let bufW := 1 + (B_e + B_pos) + B_pos
    let k_s (i : Fin S) := max 1 (Nat.clog 2 (D + cap i + stK (cap i) w_chk D * w_chk))
    let k_chk (i : Fin S) := max 1 (Nat.clog 2 (D + stK (cap i) w_chk D))
    (∀ i : Fin S,
      ∃ N_pk : TensorNet K (D * B_pos + cap i * bitRecW + stK (cap i) w_chk D * chkRecW),
        N_pk.isTrivalent ∧
        (∀ input, N_pk.eval input =
          let K_chk := stK (cap i) w_chk D
          let len (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
            input ⟨d.1 * B_pos + b.1, by
              have h1 := Nat.mul_le_mul_right B_pos (by omega : d.1 + 1 ≤ D)
              rw [Nat.add_mul, one_mul] at h1; omega⟩
          let actBit (pos : Fin (cap i)) : Bool :=
            input ⟨D * B_pos + pos.1 * bitRecW, by
              have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
          let strBit (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_s =>
            input ⟨D * B_pos + pos.1 * bitRecW + 1 + b.1, by
              have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
          let offBit (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_pos =>
            input ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
              have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
          let valBit (pos : Fin (cap i)) : Bool :=
            input ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
              have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
          let actChk (k : Fin K_chk) : Bool :=
            input ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW, by
              have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, chkRecW] at h1 ⊢; omega⟩
          let strChk (k : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_s =>
            input ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + b.1, by
              have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, chkRecW] at h1 ⊢; omega⟩
          let cidxChk (k : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_pos =>
            input ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
              have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, chkRecW] at h1 ⊢; omega⟩
          let payChk (k : Fin K_chk) (j : Fin w_chk) : Bool :=
            input ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
              have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, chkRecW] at h1 ⊢; omega⟩
          let prefLen (d : Fin D) : ℕ :=
            ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), len d'
          let totBits : ℕ := ∑ d : Fin D, len d
          let numChk (d : Fin D) : ℕ := (len d + w_chk - 1) / w_chk
          let prefChk (d : Fin D) : ℕ :=
            ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), numChk d'
          let totChk : ℕ := ∑ d : Fin D, numChk d
          if totBits ≤ cap i ∧
             (∀ pos : Fin (cap i),
               if pos.1 < totBits then
                 actBit pos = true ∧
                 ∃ d : Fin D, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
                   strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
               else
                 actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
             (∀ k : Fin K_chk,
               if k.1 < totChk then
                 actChk k = true ∧
                 ∃ d : Fin D, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                   strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                   ∀ j : Fin w_chk,
                     if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                       ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < cap i,
                         payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
                     else payChk k j = false
               else
                 actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                 ∀ j : Fin w_chk, payChk k j = false)
          then 1 else 0) ∧
        N_pk.size ≤ C_sp * (2 ^ k_s i * (k_s i + 1) ^ 2 * (B_s + B_pos + k_s i + 2) +
          (D + stK (cap i) w_chk D + 1) * (B_pos + 1) ^ 2)) ∧
    (∀ i : Fin S,
      ∃ N_tg : TensorNet K (D * runW + stK (cap i) w_chk D * bufW),
        N_tg.isTrivalent ∧
        (∀ input, N_tg.eval input =
          let K_chk := stK (cap i) w_chk D
          let len (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
            input ⟨d.1 * runW + b.1, by
              have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩
          let tag (d : Fin D) (b : Fin (B_e + B_pos)) : Bool :=
            input ⟨d.1 * runW + B_pos + b.1, by
              have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩
          let act (k : Fin K_chk) : Bool :=
            input ⟨D * runW + k.1 * bufW, by
              have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, bufW] at h1 ⊢; omega⟩
          let tagOut (k : Fin K_chk) (b : Fin (B_e + B_pos)) : Bool :=
            input ⟨D * runW + k.1 * bufW + 1 + b.1, by
              have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, bufW] at h1 ⊢; omega⟩
          let offOut (k : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_pos =>
            input ⟨D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1, by
              have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_chk)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [K_chk, bufW] at h1 ⊢; omega⟩
          let pref (d : Fin D) : ℕ :=
            ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), len d'
          let tot : ℕ := ∑ d : Fin D, len d
          if tot ≤ K_chk ∧
             ∀ k : Fin K_chk,
               if k.1 < tot then
                 act k = true ∧
                 ∃ d : Fin D, pref d ≤ k.1 ∧ k.1 < pref d + len d ∧
                   tagOut k = tag d ∧ offOut k = k.1 - pref d
               else
                 act k = false ∧ (∀ b : Fin (B_e + B_pos), tagOut k b = false) ∧ offOut k = 0
          then 1 else 0) ∧
        N_tg.size ≤ C_sp * 2 ^ k_chk i * (k_chk i + 1) ^ 2 * (B_e + 2 * B_pos + k_chk i + 2)) := by
  intro C_sp bitRecW chkRecW runW bufW k_s k_chk
  have hSP := Classical.choose_spec SimpleOmega94.compression_stream_pack
  obtain ⟨_, hRE, hCSP, _⟩ := hSP
  constructor
  · intro i
    have hVol := hCSP.2 K D (cap i) w_chk B_s B_pos hw hBs (hBp i)
    obtain ⟨N, hT, hE, hS⟩ := netVol_exists_optimal (K := K) _
    exact ⟨N, hT, fun inp => congrFun hE inp, hS ▸ hVol⟩
  · intro i
    have hKlt : stK (cap i) w_chk D < 2 ^ B_pos := by
      have hdiv : (cap i + w_chk - 1) / w_chk ≤ cap i + w_chk - 1 := Nat.div_le_self _ _
      have hi := hBp i; dsimp only [stK]; omega
    have hVol := hRE.2 K D (stK (cap i) w_chk D) B_pos (B_e + B_pos) hKlt
    obtain ⟨N, hT, hE, hS⟩ := netVol_exists_optimal (K := K) _
    refine ⟨N, hT, fun inp => congrFun hE inp, ?_⟩
    rw [hS]
    refine le_trans hVol ?_
    have hlin : B_pos + (B_e + B_pos) + k_chk i + 2 = B_e + 2 * B_pos + k_chk i + 2 := by omega
    dsimp only [k_chk] at hlin ⊢
    rw [hlin]

/-- Side-level specification equivalence for Part 2: given `sideX` and `sideAssign`,
    all per-slot modules (`divCeil`, `chunkStreamPack`, `batcherRunExpand`) evaluate to `1`
    iff every slot has canonical bit-buffer layout and `sideAssign` is the unique canonical
    chunk/tag witness. -/
private lemma st_side_slot_iff {S : ℕ} (cap : Fin S → ℕ)
    (D w_chk B_s B_e B_pos : ℕ) (hw : 1 ≤ w_chk)
    (hBp : ∀ i : Fin S, cap i + w_chk + D < 2 ^ B_pos)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool)
    (i : Fin S) :
    let ho := stSlotOff_add_le cap D B_s B_e B_pos i
    let K_i := stK (cap i) w_chk D
    let len (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let totBits : ℕ := ∑ d : Fin D, len d
    let numChk (d : Fin D) : ℕ := (len d + w_chk - 1) / w_chk
    let prefChk (d : Fin D) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), numChk d'
    let totChk : ℕ := ∑ d : Fin D, numChk d
    totBits ≤ cap i →
    totChk ≤ K_i ∧
    (∀ d : Fin D, numChk d * w_chk < 2 ^ B_pos ∧ len d ≤ numChk d * w_chk ∧ numChk d * w_chk < len d + w_chk) ∧
    (∀ k : Fin K_i, k.1 < totChk →
      ∃! d : Fin D, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d) := by
  intro ho K_i len totBits numChk prefChk totChk hTot
  have hDivLe : ∀ d : Fin D, numChk d * w_chk < len d + w_chk := fun d =>
    ((divCeil_iff_mul_bounds hw).mpr rfl).2
  have hTotChk : totChk ≤ K_i := by
    have hmul : totChk * w_chk ≤ totBits + D * (w_chk - 1) := by
      dsimp only [totChk, totBits]; rw [Finset.sum_mul]
      have hsum : (∑ d : Fin D, numChk d * w_chk) ≤ ∑ d : Fin D, (len d + (w_chk - 1)) :=
        Finset.sum_le_sum fun d _ => by have := hDivLe d; omega
      refine le_trans hsum ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hKmul : totBits + D * (w_chk - 1) < (K_i + 1) * w_chk := by
      have hdiv := Nat.div_add_mod (cap i + w_chk - 1) w_chk
      have hmod := Nat.mod_lt (cap i + w_chk - 1) (by omega : 0 < w_chk)
      have hD : D * (w_chk - 1) ≤ D * w_chk := Nat.mul_le_mul_left D (by omega)
      dsimp only [K_i, stK]
      rw [mul_comm w_chk] at hdiv
      rw [Nat.add_mul, Nat.add_mul, one_mul]
      omega
    have hlt : totChk < K_i + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul hKmul)
    omega
  refine ⟨hTotChk, fun d => ?_, fun k hk => ?_⟩
  · have hlenLe : len d ≤ totBits :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    have hbounds := (divCeil_iff_mul_bounds hw).mpr (rfl : numChk d = (len d + w_chk - 1) / w_chk)
    have hi := hBp i
    exact ⟨by omega, hbounds.1, hbounds.2⟩
  · have hEx : ∃ d : Fin D, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d := by
      have hNonempty : (Finset.univ.filter (fun d : Fin D => k.1 < prefChk d + numChk d)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ d : Fin D, prefChk d + numChk d ≤ k.1 := fun d => by
          by_contra hlt
          have hmem : d ∈ Finset.univ.filter (fun d : Fin D => k.1 < prefChk d + numChk d) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, by omega⟩
          rw [hempty] at hmem; exact Finset.notMem_empty d hmem
        cases D with
        | zero => dsimp only [totChk] at hk; simp at hk
        | succ D' =>
          have hlast := hall ⟨D', by omega⟩
          have htotEq : totChk = prefChk ⟨D', by omega⟩ + numChk ⟨D', by omega⟩ := by
            dsimp only [totChk, prefChk]
            have hfs : Finset.univ = insert (⟨D', by omega⟩ : Fin (D' + 1))
                (Finset.univ.filter (fun d' : Fin (D' + 1) => d'.1 < D')) := by
              ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
              by_cases hx : x.1 = D'
              · exact Or.inl (Fin.ext hx)
              · exact Or.inr (by omega)
            conv_lhs => rw [hfs]
            rw [Finset.sum_insert (by simp), add_comm]
          omega
      let Sset := Finset.univ.filter (fun d : Fin D => k.1 < prefChk d + numChk d)
      let d0 := Sset.min' hNonempty
      have hd0mem := Finset.mem_filter.mp (Finset.min'_mem Sset hNonempty)
      refine ⟨d0, ?_, hd0mem.2⟩
      by_cases h0 : d0.1 = 0
      · dsimp only [prefChk]; rw [h0]; simp
      · let dp : Fin D := ⟨d0.1 - 1, by omega⟩
        have hnotmem : dp ∉ Sset := fun hm => by
          have hle := Finset.min'_le Sset dp hm
          change d0.1 ≤ dp.1 at hle; dsimp only [dp] at hle; omega
        have hple : prefChk dp + numChk dp ≤ k.1 := by
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
          exact hnotmem
        have hEq : prefChk d0 = prefChk dp + numChk dp := by
          dsimp only [prefChk]
          have hfs : Finset.univ.filter (fun d' : Fin D => d'.1 < d0.1) =
              insert dp (Finset.univ.filter (fun d' : Fin D => d'.1 < dp.1)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hx; by_cases he : x.1 = dp.1
              · exact Or.inl (Fin.ext he)
              · exact Or.inr (by dsimp only [dp] at he ⊢; omega)
            · rintro (rfl | hx) <;> (dsimp only [dp] at *; omega)
          rw [hfs, Finset.sum_insert (by simp), add_comm]
        omega
    obtain ⟨d, hd1, hd2⟩ := hEx
    refine ⟨d, ⟨hd1, hd2⟩, ?_⟩
    rintro d' ⟨hd'1, hd'2⟩
    rcases lt_trichotomy d'.1 d.1 with hlt | heq | hgt
    · have hm := prefSum_mono numChk hlt; dsimp only [prefChk] at hd1 hd'2; omega
    · exact Fin.ext heq
    · have hm := prefSum_mono numChk hgt; dsimp only [prefChk] at hd'1 hd2; omega

private lemma st_size_arith (C_arith C_sp : ℕ) (C_rt : ℝ)
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hCsp : 1 ≤ C_sp) (hCarith : 1 ≤ C_arith) (hCrt : 0 < C_rt)
    (szDC : ℕ) (szPkOut szTgOut : Fin S_src → ℕ) (szPkIn szTgIn : Fin S_dst → ℕ)
    (szBij : ℕ) (szN : ℕ) (M_st h_st : ℕ) (ζ : ℝ) (_hζ : 0 < ζ)
    (hDC : szDC ≤ (15 * C_arith + 150) * (B_pos + 1) ^ 2)
    (hPkOut : ∀ i, szPkOut i ≤ C_sp *
      (2 ^ max 1 (Nat.clog 2 (D_out + cap_src i + stK (cap_src i) w_chk D_out * w_chk)) *
       (max 1 (Nat.clog 2 (D_out + cap_src i + stK (cap_src i) w_chk D_out * w_chk)) + 1) ^ 2 *
       (B_s_out + B_pos + max 1 (Nat.clog 2 (D_out + cap_src i + stK (cap_src i) w_chk D_out * w_chk)) + 2) +
       (D_out + stK (cap_src i) w_chk D_out + 1) * (B_pos + 1) ^ 2))
    (hTgOut : ∀ i, szTgOut i ≤ C_sp *
      2 ^ max 1 (Nat.clog 2 (D_out + stK (cap_src i) w_chk D_out)) *
      (max 1 (Nat.clog 2 (D_out + stK (cap_src i) w_chk D_out)) + 1) ^ 2 *
      (B_e + 2 * B_pos + max 1 (Nat.clog 2 (D_out + stK (cap_src i) w_chk D_out)) + 2))
    (hPkIn : ∀ j, szPkIn j ≤ C_sp *
      (2 ^ max 1 (Nat.clog 2 (D_in + cap_dst j + stK (cap_dst j) w_chk D_in * w_chk)) *
       (max 1 (Nat.clog 2 (D_in + cap_dst j + stK (cap_dst j) w_chk D_in * w_chk)) + 1) ^ 2 *
       (B_s_in + B_pos + max 1 (Nat.clog 2 (D_in + cap_dst j + stK (cap_dst j) w_chk D_in * w_chk)) + 2) +
       (D_in + stK (cap_dst j) w_chk D_in + 1) * (B_pos + 1) ^ 2))
    (hTgIn : ∀ j, szTgIn j ≤ C_sp *
      2 ^ max 1 (Nat.clog 2 (D_in + stK (cap_dst j) w_chk D_in)) *
      (max 1 (Nat.clog 2 (D_in + stK (cap_dst j) w_chk D_in)) + 1) ^ 2 *
      (B_e + 2 * B_pos + max 1 (Nat.clog 2 (D_in + stK (cap_dst j) w_chk D_in)) + 2))
    (hBij : (szBij : ℝ) ≤ C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)
    (hN : szN ≤
      (∑ i : Fin S_src, (D_out * (3 * szDC) + 3 * szPkOut i + 3 * szTgOut i +
        D_out * B_pos + stK (cap_src i) w_chk D_out * (2 + B_s_out + B_e + 3 * B_pos + w_chk))) +
      (∑ j : Fin S_dst, (D_in * (3 * szDC) + 3 * szPkIn j + 3 * szTgIn j +
        D_in * B_pos + stK (cap_dst j) w_chk D_in * (2 + B_s_in + B_e + 3 * B_pos + w_chk))) +
      3 * szBij +
      ((∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)) +
       (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j)))) :
    let k_src (i : Fin S_src) := max 1 (Nat.clog 2 (D_out + cap_src i + stK (cap_src i) w_chk D_out * w_chk))
    let k_dst (j : Fin S_dst) := max 1 (Nat.clog 2 (D_in + cap_dst j + stK (cap_dst j) w_chk D_in * w_chk))
    let k_chk_out (i : Fin S_src) := max 1 (Nat.clog 2 (D_out + stK (cap_src i) w_chk D_out))
    let k_chk_in (j : Fin S_dst) := max 1 (Nat.clog 2 (D_in + stK (cap_dst j) w_chk D_in))
    let totIn := (∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)) +
                 (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j))
    (szN : ℝ) ≤
      ((50 * C_arith + 12 * C_sp + 500 : ℕ) : ℝ) *
        (((∑ i : Fin S_src,
            (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
             2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
             (D_out + stK (cap_src i) w_chk D_out + 1) * (B_pos + 1) ^ 2) +
          ∑ j : Fin S_dst,
            (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
             2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
             (D_in + stK (cap_dst j) w_chk D_in + 1) * (B_pos + 1) ^ 2) +
          totIn + 1 : ℕ) : ℝ) +
         C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  intro k_src k_dst k_chk_out k_chk_in totIn
  have hSideBound : ∀ (D cap B_s k kc pk tg : ℕ),
      k = max 1 (Nat.clog 2 (D + cap + stK cap w_chk D * w_chk)) →
      kc = max 1 (Nat.clog 2 (D + stK cap w_chk D)) →
      pk ≤ C_sp * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) + (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) →
      tg ≤ C_sp * 2 ^ kc * (kc + 1) ^ 2 * (B_e + 2 * B_pos + kc + 2) →
      D * (3 * szDC) + 3 * pk + 3 * tg + D * B_pos +
        stK cap w_chk D * (2 + B_s + B_e + 3 * B_pos + w_chk) ≤
      (50 * C_arith + 12 * C_sp + 500) *
        (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) +
         2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2) +
         (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) := by
    intro D cap B_s k kc pk tg hk hkc hpk htg
    have hpow : D + cap + stK cap w_chk D * w_chk ≤ 2 ^ k := by
      rw [hk]
      exact le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hpowC : D + stK cap w_chk D ≤ 2 ^ kc := by
      rw [hkc]
      exact le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hK_le : stK cap w_chk D ≤ 2 ^ k :=
      le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < w_chk)) (by omega)
    have hKc_le : stK cap w_chk D ≤ 2 ^ kc := by omega
    have hKw_le : stK cap w_chk D * w_chk ≤ 2 ^ k := by omega
    have h1 : D * (3 * szDC) ≤ (45 * C_arith + 450) * ((D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) := by
      calc D * (3 * szDC) ≤ D * (3 * ((15 * C_arith + 150) * (B_pos + 1) ^ 2)) :=
            Nat.mul_le_mul_left D (Nat.mul_le_mul_left 3 hDC)
        _ = (45 * C_arith + 450) * (D * (B_pos + 1) ^ 2) := by ring
        _ ≤ (45 * C_arith + 450) * ((D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 3 * pk ≤ (3 * C_sp) * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) +
        (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) := by
      calc 3 * pk ≤ 3 * (C_sp * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) +
              (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2)) := Nat.mul_le_mul_left 3 hpk
        _ = (3 * C_sp) * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) +
              (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) := by ring
    have h3 : 3 * tg ≤ (6 * C_sp) * (2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2)) := by
      have hlin : B_e + 2 * B_pos + kc + 2 ≤ 2 * (B_e + B_pos + kc + 2) := by omega
      calc 3 * tg ≤ 3 * (C_sp * 2 ^ kc * (kc + 1) ^ 2 * (B_e + 2 * B_pos + kc + 2)) := Nat.mul_le_mul_left 3 htg
        _ ≤ 3 * (C_sp * 2 ^ kc * (kc + 1) ^ 2 * (2 * (B_e + B_pos + kc + 2))) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hlin)
        _ = (6 * C_sp) * (2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2)) := by ring
    have h4 : D * B_pos ≤ (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2 := by
      have hbp : B_pos ≤ (B_pos + 1) ^ 2 :=
        le_trans (Nat.le_succ B_pos) (Nat.le_self_pow (by omega) _)
      exact Nat.mul_le_mul (by omega) hbp
    have h5 : stK cap w_chk D * (2 + B_s + B_e + 3 * B_pos + w_chk) ≤
        4 * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2)) +
        2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2) := by
      have hsq : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      have hsqC : 1 ≤ (kc + 1) ^ 2 := Nat.one_le_pow 2 (kc + 1) (Nat.succ_pos kc)
      have hlin : 2 + B_s + 3 * B_pos ≤ 3 * (B_s + B_pos + k + 2) := by omega
      have h5a : stK cap w_chk D * (2 + B_s + 3 * B_pos) ≤
          3 * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2)) := by
        calc stK cap w_chk D * (2 + B_s + 3 * B_pos)
            ≤ 2 ^ k * (3 * (B_s + B_pos + k + 2)) := Nat.mul_le_mul hK_le hlin
          _ = 3 * (2 ^ k * 1 * (B_s + B_pos + k + 2)) := by ring
          _ ≤ 3 * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2)) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq))
      have h5b : stK cap w_chk D * w_chk ≤ 2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) := by
        calc stK cap w_chk D * w_chk ≤ 2 ^ k := hKw_le
          _ = 2 ^ k * 1 * 1 := by ring
          _ ≤ 2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) (by omega)
      have h5c : stK cap w_chk D * B_e ≤ 2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2) := by
        calc stK cap w_chk D * B_e ≤ 2 ^ kc * (B_e + B_pos + kc + 2) :=
              Nat.mul_le_mul hKc_le (by omega)
          _ = 2 ^ kc * 1 * (B_e + B_pos + kc + 2) := by ring
          _ ≤ 2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsqC)
      have hsp : stK cap w_chk D * (2 + B_s + B_e + 3 * B_pos + w_chk) =
          stK cap w_chk D * (2 + B_s + 3 * B_pos) + stK cap w_chk D * w_chk + stK cap w_chk D * B_e := by ring
      omega
    have hsum : D * (3 * szDC) + 3 * pk + 3 * tg + D * B_pos +
        stK cap w_chk D * (2 + B_s + B_e + 3 * B_pos + w_chk) ≤
        (45 * C_arith + 450 + 3 * C_sp + 6 * C_sp + 5) *
          (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) +
           2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2) +
           (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2) := by
      set A := 2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2)
      set Ac := 2 ^ kc * (kc + 1) ^ 2 * (B_e + B_pos + kc + 2)
      set B := (D + stK cap w_chk D + 1) * (B_pos + 1) ^ 2
      have : (45 * C_arith + 450 + 3 * C_sp + 6 * C_sp + 5) * (A + Ac + B) =
          (45 * C_arith + 450) * B + (3 * C_sp) * (A + B) + (6 * C_sp) * Ac + B + 4 * A + Ac +
          ((45 * C_arith + 450 + 6 * C_sp + 1) * A + (45 * C_arith + 450 + 3 * C_sp + 4) * Ac +
           (6 * C_sp + 4) * B) := by ring
      omega
    exact le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  have hS1 : (∑ i : Fin S_src, (D_out * (3 * szDC) + 3 * szPkOut i + 3 * szTgOut i +
        D_out * B_pos + stK (cap_src i) w_chk D_out * (2 + B_s_out + B_e + 3 * B_pos + w_chk))) ≤
      (50 * C_arith + 12 * C_sp + 500) *
        ∑ i : Fin S_src,
          (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
           2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
           (D_out + stK (cap_src i) w_chk D_out + 1) * (B_pos + 1) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hSideBound D_out (cap_src i) B_s_out (k_src i) (k_chk_out i) (szPkOut i) (szTgOut i)
      rfl rfl (hPkOut i) (hTgOut i)
  have hS2 : (∑ j : Fin S_dst, (D_in * (3 * szDC) + 3 * szPkIn j + 3 * szTgIn j +
        D_in * B_pos + stK (cap_dst j) w_chk D_in * (2 + B_s_in + B_e + 3 * B_pos + w_chk))) ≤
      (50 * C_arith + 12 * C_sp + 500) *
        ∑ j : Fin S_dst,
          (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
           2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
           (D_in + stK (cap_dst j) w_chk D_in + 1) * (B_pos + 1) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hSideBound D_in (cap_dst j) B_s_in (k_dst j) (k_chk_in j) (szPkIn j) (szTgIn j)
      rfl rfl (hPkIn j) (hTgIn j)
  set S1 := ∑ i : Fin S_src,
      (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
       2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
       (D_out + stK (cap_src i) w_chk D_out + 1) * (B_pos + 1) ^ 2)
  set S2 := ∑ j : Fin S_dst,
      (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
       2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
       (D_in + stK (cap_dst j) w_chk D_in + 1) * (B_pos + 1) ^ 2)
  set C := 50 * C_arith + 12 * C_sp + 500
  set S_nat := S1 + S2 + totIn + 1
  have hNat : szN ≤ C * S_nat + 3 * szBij := by
    have h1 : totIn ≤ C * (totIn + 1) := by
      have : 1 ≤ C := by dsimp only [C]; omega
      exact le_trans (by omega) (Nat.le_mul_of_pos_left (totIn + 1) (by omega))
    have hdist : C * S_nat = C * S1 + C * S2 + C * (totIn + 1) := by
      dsimp only [S_nat]; ring
    omega
  have hCast : (szN : ℝ) ≤ (C : ℝ) * (S_nat : ℝ) + 3 * (szBij : ℝ) := by
    have hle : (szN : ℝ) ≤ ((C * S_nat + 3 * szBij : ℕ) : ℝ) := Nat.cast_le.mpr hNat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hle
    simpa using hle
  have hBijR : 3 * (szBij : ℝ) ≤
      (C : ℝ) * (C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
    have h3le : (3 : ℝ) ≤ (C : ℝ) := by
      have : 3 ≤ C := by dsimp only [C]; omega
      exact_mod_cast this
    have hPos : (0 : ℝ) ≤ C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ := by
      positivity
    calc 3 * (szBij : ℝ)
        ≤ 3 * (C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) :=
          mul_le_mul_of_nonneg_left hBij (by positivity)
      _ ≤ (C : ℝ) * (C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) :=
          mul_le_mul_of_nonneg_right h3le hPos
  have hGoal : (szN : ℝ) ≤
      (C : ℝ) * ((S_nat : ℝ) + C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
    rw [mul_add]; linarith
  exact hGoal

private def stMkGoodSide {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool) :
    StSideVar cap D w_chk B_s B_e B_pos → Bool :=
  let bitRecW := 1 + B_s + B_pos + 1
  let eid (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_e =>
    sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + b.1, by
      have ho := stSlotOff_add_le cap D B_s B_e B_pos i
      have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
  let ln (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
    sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
      have ho := stSlotOff_add_le cap D B_s B_e B_pos i
      have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
  let vb (i : Fin S) (pos : Fin (cap i)) : Bool :=
    sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + B_s + B_pos, by
      have ho := stSlotOff_add_le cap D B_s B_e B_pos i
      have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
  let pL (i : Fin S) (d : Fin D) : ℕ :=
    ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), ln i d'
  let nC (i : Fin S) (d : Fin D) : ℕ := (ln i d + w_chk - 1) / w_chk
  let pC (i : Fin S) (d : Fin D) : ℕ :=
    ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), nC i d'
  let tC (i : Fin S) : ℕ := ∑ d : Fin D, nC i d
  fun
    | .vNumChk i d b => Nat.testBit (nC i d) b.1
    | .vActChk i k => decide (k.1 < tC i)
    | .vStrChk i k b =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          Nat.testBit (Classical.choose h.2).1 b.1
        else false
    | .vCidxChk i k b =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          Nat.testBit (k.1 - pC i (Classical.choose h.2)) b.1
        else false
    | .vPayChk i k q =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          let d := Classical.choose h.2
          if hj : (k.1 - pC i d) * w_chk + q.1 < ln i d then
            if hp : pL i d + ((k.1 - pC i d) * w_chk + q.1) < cap i then
              vb i ⟨pL i d + ((k.1 - pC i d) * w_chk + q.1), hp⟩
            else false
          else false
        else false
    | .vActTag i k => decide (k.1 < tC i)
    | .vEidChk i k b =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          Nat.testBit (eid i (Classical.choose h.2)) b.1
        else false
    | .vLenChk i k b =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          Nat.testBit (ln i (Classical.choose h.2)) b.1
        else false
    | .vOffTag i k b =>
        if h : k.1 < tC i ∧ ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d then
          Nat.testBit (k.1 - pC i (Classical.choose h.2)) b.1
        else false

private lemma st_side_mod_iff {S : ℕ} (cap : Fin S → ℕ) (D w_chk B_s B_e B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hBs : D ≤ 2 ^ B_s)
    (hBp : ∀ i : Fin S, cap i + w_chk + D < 2 ^ B_pos)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool)
    (sideAssign : StSideVar cap D w_chk B_s B_e B_pos → Bool) :
    let bitRecW := 1 + B_s + B_pos + 1
    let eid (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_e =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let ln (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let ab (i : Fin S) (pos : Fin (cap i)) : Bool :=
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let sb (i : Fin S) (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_s =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let ob (i : Fin S) (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_pos =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + B_s + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let vb (i : Fin S) (pos : Fin (cap i)) : Bool :=
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + B_s + B_pos, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let pL (i : Fin S) (d : Fin D) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), ln i d'
    let tL (i : Fin S) : ℕ := ∑ d : Fin D, ln i d
    let nC (i : Fin S) (d : Fin D) : ℕ := (ln i d + w_chk - 1) / w_chk
    let pC (i : Fin S) (d : Fin D) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), nC i d'
    let tC (i : Fin S) : ℕ := ∑ d : Fin D, nC i d
    let dcOk : Prop := ∀ (i : Fin S) (d : Fin D),
      let q := bitsToNat (fun b : Fin B_pos => sideAssign (.vNumChk i d b))
      q * w_chk < 2 ^ B_pos ∧ ln i d ≤ q * w_chk ∧ q * w_chk < ln i d + w_chk
    let pkOk : Prop := ∀ i : Fin S,
      tL i ≤ cap i ∧
      (∀ pos : Fin (cap i),
        if pos.1 < tL i then
          ab i pos = true ∧
          ∃ d : Fin D, pL i d ≤ pos.1 ∧ pos.1 < pL i d + ln i d ∧
            sb i pos = d.1 ∧ ob i pos = pos.1 - pL i d
        else ab i pos = false ∧ sb i pos = 0 ∧ ob i pos = 0 ∧ vb i pos = false) ∧
      (∀ k : Fin (stK (cap i) w_chk D),
        if k.1 < tC i then
          sideAssign (.vActChk i k) = true ∧
          ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d ∧
            bitsToNat (fun b => sideAssign (.vStrChk i k b)) = d.1 ∧
            bitsToNat (fun b => sideAssign (.vCidxChk i k b)) = k.1 - pC i d ∧
            ∀ q : Fin w_chk,
              if _hq : (k.1 - pC i d) * w_chk + q.1 < ln i d then
                ∃ hpos : pL i d + ((k.1 - pC i d) * w_chk + q.1) < cap i,
                  sideAssign (.vPayChk i k q) = vb i ⟨pL i d + ((k.1 - pC i d) * w_chk + q.1), hpos⟩
              else sideAssign (.vPayChk i k q) = false
        else
          sideAssign (.vActChk i k) = false ∧
          bitsToNat (fun b => sideAssign (.vStrChk i k b)) = 0 ∧
          bitsToNat (fun b => sideAssign (.vCidxChk i k b)) = 0 ∧
          ∀ q : Fin w_chk, sideAssign (.vPayChk i k q) = false)
    let tgOk : Prop := ∀ i : Fin S,
      let nC' (d : Fin D) := bitsToNat (fun b : Fin B_pos => sideAssign (.vNumChk i d b))
      let pC' (d : Fin D) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), nC' d'
      let tC' := ∑ d : Fin D, nC' d
      tC' ≤ stK (cap i) w_chk D ∧
      ∀ k : Fin (stK (cap i) w_chk D),
        if k.1 < tC' then
          sideAssign (.vActTag i k) = true ∧
          ∃ d : Fin D, pC' d ≤ k.1 ∧ k.1 < pC' d + nC' d ∧
            bitsToNat (fun b => sideAssign (.vEidChk i k b)) = eid i d ∧
            bitsToNat (fun b => sideAssign (.vLenChk i k b)) = ln i d ∧
            bitsToNat (fun b => sideAssign (.vOffTag i k b)) = k.1 - pC' d
        else
          sideAssign (.vActTag i k) = false ∧
          bitsToNat (fun b => sideAssign (.vEidChk i k b)) = 0 ∧
          bitsToNat (fun b => sideAssign (.vLenChk i k b)) = 0 ∧
          bitsToNat (fun b => sideAssign (.vOffTag i k b)) = 0
    (dcOk ∧ pkOk ∧ tgOk) ↔
      (sideAssign = stMkGoodSide cap D w_chk B_s B_e B_pos sideX ∧
       ∀ i : Fin S,
         tL i ≤ cap i ∧
         ∀ pos : Fin (cap i),
           if pos.1 < tL i then
             ab i pos = true ∧
             ∃ d : Fin D, pL i d ≤ pos.1 ∧ pos.1 < pL i d + ln i d ∧
               sb i pos = d.1 ∧ ob i pos = pos.1 - pL i d
           else ab i pos = false ∧ sb i pos = 0 ∧ ob i pos = 0 ∧ vb i pos = false) := by
  intro bitRecW eid ln ab sb ob vb pL tL nC pC tC dcOk pkOk tgOk
  constructor
  · rintro ⟨hDC1, hPK1, hTG1⟩
    have hBuf : ∀ i : Fin S, tL i ≤ cap i ∧
        ∀ pos : Fin (cap i),
          if pos.1 < tL i then
            ab i pos = true ∧ ∃ d : Fin D, pL i d ≤ pos.1 ∧ pos.1 < pL i d + ln i d ∧
              sb i pos = d.1 ∧ ob i pos = pos.1 - pL i d
          else ab i pos = false ∧ sb i pos = 0 ∧ ob i pos = 0 ∧ vb i pos = false :=
      fun i => ⟨(hPK1 i).1, (hPK1 i).2.1⟩
    have hNumEq : ∀ (i : Fin S) (d : Fin D),
        bitsToNat (fun b : Fin B_pos => sideAssign (.vNumChk i d b)) = nC i d := fun i d =>
      (divCeil_iff_mul_bounds hw).mp ⟨(hDC1 i d).2.1, (hDC1 i d).2.2⟩
    have hAssEq : sideAssign = stMkGoodSide cap D w_chk B_s B_e B_pos sideX := by
      funext v; cases v with
      | vNumChk i d b =>
        have hn := hNumEq i d
        have hlt : nC i d < 2 ^ B_pos := hn ▸ bitsToNat_lt _
        exact congrFun (bitsToNat_injective (hn.trans (bitsToNat_natToBits hlt).symm)) b
      | vActChk i k =>
        have hk := (hPK1 i).2.2 k; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at hk; rw [decide_eq_true hlt]; exact hk.1
        · rw [if_neg hlt] at hk; rw [decide_eq_false hlt]; exact hk.1
      | vStrChk i k b =>
        have hk := (hPK1 i).2.2 k; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at hk
          obtain ⟨_, d, hd1, hd2, hstr, _, _⟩ := hk
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          exact congrFun (bitsToNat_injective (hstr.trans (bitsToNat_natToBits (lt_of_lt_of_le d.2 hBs)).symm)) b
        · rw [if_neg hlt] at hk
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact (bitsToNat_eq_zero_iff _).mp hk.2.1 b
      | vCidxChk i k b =>
        have hk := (hPK1 i).2.2 k; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at hk
          obtain ⟨_, d, hd1, hd2, _, hcidx, _⟩ := hk
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          have hclt : k.1 - pC i d < 2 ^ B_pos := hcidx ▸ bitsToNat_lt _
          exact congrFun (bitsToNat_injective (hcidx.trans (bitsToNat_natToBits hclt).symm)) b
        · rw [if_neg hlt] at hk
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact (bitsToNat_eq_zero_iff _).mp hk.2.2.1 b
      | vPayChk i k q =>
        have hk := (hPK1 i).2.2 k; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at hk
          obtain ⟨_, d, hd1, hd2, _, _, hpay⟩ := hk
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          have hpq := hpay q
          by_cases hj : (k.1 - pC i d) * w_chk + q.1 < ln i d
          · rw [dif_pos hj] at hpq; rw [dif_pos hj]
            obtain ⟨hpos, hveq⟩ := hpq; rw [dif_pos hpos]; exact hveq
          · rw [dif_neg hj] at hpq; rw [dif_neg hj]; exact hpq
        · rw [if_neg hlt] at hk
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact hk.2.2.2 q
      | vActTag i k =>
        have htg := (hTG1 i).2 k; simp only [hNumEq i] at htg; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at htg; rw [decide_eq_true hlt]; exact htg.1
        · rw [if_neg hlt] at htg; rw [decide_eq_false hlt]; exact htg.1
      | vEidChk i k b =>
        have htg := (hTG1 i).2 k; simp only [hNumEq i] at htg; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at htg
          obtain ⟨_, d, hd1, hd2, heid, _, _⟩ := htg
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          exact congrFun (bitsToNat_injective (heid.trans (bitsToNat_natToBits (bitsToNat_lt _)).symm)) b
        · rw [if_neg hlt] at htg
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact (bitsToNat_eq_zero_iff _).mp htg.2.1 b
      | vLenChk i k b =>
        have htg := (hTG1 i).2 k; simp only [hNumEq i] at htg; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at htg
          obtain ⟨_, d, hd1, hd2, _, hln, _⟩ := htg
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          exact congrFun (bitsToNat_injective (hln.trans (bitsToNat_natToBits (bitsToNat_lt _)).symm)) b
        · rw [if_neg hlt] at htg
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact (bitsToNat_eq_zero_iff _).mp htg.2.2.1 b
      | vOffTag i k b =>
        have htg := (hTG1 i).2 k; simp only [hNumEq i] at htg; dsimp only [stMkGoodSide]
        by_cases hlt : k.1 < tC i
        · rw [if_pos hlt] at htg
          obtain ⟨_, d, hd1, hd2, _, _, hoff⟩ := htg
          have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
          rw [dif_pos hex]
          have hdEq : Classical.choose hex.2 = d :=
            (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt |>.unique
              (Classical.choose_spec hex.2) ⟨hd1, hd2⟩
          rw [hdEq]
          have holt : k.1 - pC i d < 2 ^ B_pos := hoff ▸ bitsToNat_lt _
          exact congrFun (bitsToNat_injective (hoff.trans (bitsToNat_natToBits holt).symm)) b
        · rw [if_neg hlt] at htg
          have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
          rw [dif_neg hne]; exact (bitsToNat_eq_zero_iff _).mp htg.2.2.2 b
    exact ⟨hAssEq, hBuf⟩
  · rintro ⟨rfl, hBuf⟩
    have hNumB : ∀ (i : Fin S) (d : Fin D),
        bitsToNat (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vNumChk i d b)) = nC i d :=
      fun i d => by
        have hsb := (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.1 d
        exact bitsToNat_natToBits (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < w_chk)) hsb.1)
    refine ⟨?_, ?_, ?_⟩
    · intro i d; rw [hNumB i d]
      exact (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.1 d
    · intro i
      refine ⟨(hBuf i).1, (hBuf i).2, fun k => ?_⟩
      by_cases hlt : k.1 < tC i
      · rw [if_pos hlt]
        obtain ⟨d, ⟨hd1, hd2⟩, hru⟩ := (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt
        have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
        have hdEq : Classical.choose hex.2 = d := hru (Classical.choose hex.2) (Classical.choose_spec hex.2)
        have hKlt : stK (cap i) w_chk D < 2 ^ B_pos := by
          have hdiv := Nat.div_le_self (cap i + w_chk - 1) w_chk; have hi := hBp i; dsimp only [stK]; omega
        refine ⟨by dsimp only [stMkGoodSide]; exact decide_eq_true hlt, d, hd1, hd2, ?_, ?_, ?_⟩
        · have hfn : (fun b : Fin B_s => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vStrChk i k b)) =
              (fun b : Fin B_s => Nat.testBit d.1 b.1) :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq]
          rw [hfn]; exact bitsToNat_natToBits (lt_of_lt_of_le d.2 hBs)
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vCidxChk i k b)) =
              (fun b : Fin B_pos => Nat.testBit (k.1 - pC i d) b.1) :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq]
          rw [hfn]; exact bitsToNat_natToBits (lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans k.2 hKlt))
        · intro q; by_cases hj : (k.1 - pC i d) * w_chk + q.1 < ln i d
          · rw [dif_pos hj]
            have hpos : pL i d + ((k.1 - pC i d) * w_chk + q.1) < cap i :=
              lt_of_lt_of_le (Nat.add_lt_add_left hj (pL i d)) (le_trans (prefSum_add_le_tot (ln i) d) (hBuf i).1)
            refine ⟨hpos, ?_⟩
            dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq, dif_pos hj, dif_pos hpos]
          · rw [dif_neg hj]; dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq, dif_neg hj]
      · rw [if_neg hlt]
        have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
        refine ⟨by dsimp only [stMkGoodSide]; exact decide_eq_false hlt, ?_, ?_, ?_⟩
        · have hfn : (fun b : Fin B_s => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vStrChk i k b)) = fun _ => false :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_neg hne]
          rw [hfn, bitsToNat_zero]
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vCidxChk i k b)) = fun _ => false :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_neg hne]
          rw [hfn, bitsToNat_zero]
        · intro q; dsimp only [stMkGoodSide]; rw [dif_neg hne]
    · intro i
      simp only [hNumB i]
      refine ⟨(st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).1, fun k => ?_⟩
      by_cases hlt : k.1 < tC i
      · rw [if_pos hlt]
        obtain ⟨d, ⟨hd1, hd2⟩, hru⟩ := (st_side_slot_iff cap D w_chk B_s B_e B_pos hw hBp sideX i (hBuf i).1).2.2 k hlt
        have hex : k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d' := ⟨hlt, d, hd1, hd2⟩
        have hdEq : Classical.choose hex.2 = d := hru (Classical.choose hex.2) (Classical.choose_spec hex.2)
        have hKlt : stK (cap i) w_chk D < 2 ^ B_pos := by
          have hdiv := Nat.div_le_self (cap i + w_chk - 1) w_chk; have hi := hBp i; dsimp only [stK]; omega
        refine ⟨by dsimp only [stMkGoodSide]; exact decide_eq_true hlt, d, hd1, hd2, ?_, ?_, ?_⟩
        · have hfn : (fun b : Fin B_e => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vEidChk i k b)) =
              (fun b : Fin B_e => Nat.testBit (eid i d) b.1) :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq]
          rw [hfn]; exact bitsToNat_natToBits (bitsToNat_lt _)
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vLenChk i k b)) =
              (fun b : Fin B_pos => Nat.testBit (ln i d) b.1) :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq]
          rw [hfn]; exact bitsToNat_natToBits (bitsToNat_lt _)
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vOffTag i k b)) =
              (fun b : Fin B_pos => Nat.testBit (k.1 - pC i d) b.1) :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_pos hex, hdEq]
          rw [hfn]; exact bitsToNat_natToBits (lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans k.2 hKlt))
      · rw [if_neg hlt]
        have hne : ¬ (k.1 < tC i ∧ ∃ d' : Fin D, pC i d' ≤ k.1 ∧ k.1 < pC i d' + nC i d') := fun h => hlt h.1
        refine ⟨by dsimp only [stMkGoodSide]; exact decide_eq_false hlt, ?_, ?_, ?_⟩
        · have hfn : (fun b : Fin B_e => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vEidChk i k b)) = fun _ => false :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_neg hne]
          rw [hfn, bitsToNat_zero]
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vLenChk i k b)) = fun _ => false :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_neg hne]
          rw [hfn, bitsToNat_zero]
        · have hfn : (fun b : Fin B_pos => stMkGoodSide cap D w_chk B_s B_e B_pos sideX (.vOffTag i k b)) = fun _ => false :=
            funext fun b => by dsimp only [stMkGoodSide]; rw [dif_neg hne]
          rw [hfn, bitsToNat_zero]

private lemma st_side_pack_tag_iff {K : Type} [Field K] {S : ℕ} (cap : Fin S → ℕ)
    (D w_chk B_s B_e B_pos : ℕ)
    (N_pk : ∀ i : Fin S, TensorNet K (D * B_pos + cap i * (1 + B_s + B_pos + 1) +
      stK (cap i) w_chk D * (1 + B_s + B_pos + w_chk)))
    (hPkE : ∀ (i : Fin S) (inp),
      (N_pk i).eval inp =
        let bitRecW := 1 + B_s + B_pos + 1
        let chkRecW := 1 + B_s + B_pos + w_chk
        let K_i := stK (cap i) w_chk D
        let len (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
          inp ⟨d.1 * B_pos + b.1, by
            have h1 := Nat.mul_le_mul_right B_pos (by omega : d.1 + 1 ≤ D)
            rw [Nat.add_mul, one_mul] at h1; omega⟩
        let actBit (pos : Fin (cap i)) : Bool :=
          inp ⟨D * B_pos + pos.1 * bitRecW, by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
        let strBit (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_s =>
          inp ⟨D * B_pos + pos.1 * bitRecW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
        let offBit (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_pos =>
          inp ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
        let valBit (pos : Fin (cap i)) : Bool :=
          inp ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩
        let actChk (k : Fin K_i) : Bool :=
          inp ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW, by
            have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, bitRecW, chkRecW] at h1 ⊢; omega⟩
        let strChk (k : Fin K_i) : ℕ := bitsToNat fun b : Fin B_s =>
          inp ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, bitRecW, chkRecW] at h1 ⊢; omega⟩
        let cidxChk (k : Fin K_i) : ℕ := bitsToNat fun b : Fin B_pos =>
          inp ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
            have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, bitRecW, chkRecW] at h1 ⊢; omega⟩
        let payChk (k : Fin K_i) (q : Fin w_chk) : Bool :=
          inp ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + q.1, by
            have h1 := Nat.mul_le_mul_right chkRecW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, bitRecW, chkRecW] at h1 ⊢; omega⟩
        let prefBit (d : Fin D) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), len d'
        let totBits : ℕ := ∑ d : Fin D, len d
        let numChk (d : Fin D) : ℕ := (len d + w_chk - 1) / w_chk
        let prefChk (d : Fin D) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), numChk d'
        let totChk : ℕ := ∑ d : Fin D, numChk d
        if totBits ≤ cap i ∧
           (∀ pos : Fin (cap i),
             if pos.1 < totBits then
               actBit pos = true ∧
               ∃ d : Fin D, prefBit d ≤ pos.1 ∧ pos.1 < prefBit d + len d ∧
                 strBit pos = d.1 ∧ offBit pos = pos.1 - prefBit d
             else actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
           (∀ k : Fin K_i,
             if k.1 < totChk then
               actChk k = true ∧
               ∃ d : Fin D, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                 strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                 ∀ q : Fin w_chk,
                   if _hq : (k.1 - prefChk d) * w_chk + q.1 < len d then
                     ∃ hpos : prefBit d + ((k.1 - prefChk d) * w_chk + q.1) < cap i,
                       payChk k q = valBit ⟨prefBit d + ((k.1 - prefChk d) * w_chk + q.1), hpos⟩
                   else payChk k q = false
             else actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧ ∀ q : Fin w_chk, payChk k q = false)
        then 1 else 0)
    (N_tg : ∀ i : Fin S, TensorNet K (D * (B_pos + (B_e + B_pos)) +
      stK (cap i) w_chk D * (1 + (B_e + B_pos) + B_pos)))
    (hTgE : ∀ (i : Fin S) (inp),
      (N_tg i).eval inp =
        let runW := B_pos + (B_e + B_pos)
        let bufW := 1 + (B_e + B_pos) + B_pos
        let K_i := stK (cap i) w_chk D
        let len (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
          inp ⟨d.1 * runW + b.1, by
            have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩
        let tag (d : Fin D) (b : Fin (B_e + B_pos)) : Bool :=
          inp ⟨d.1 * runW + B_pos + b.1, by
            have h1 := Nat.mul_le_mul_right runW (by omega : d.1 + 1 ≤ D)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩
        let act (k : Fin K_i) : Bool :=
          inp ⟨D * runW + k.1 * bufW, by
            have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, runW, bufW] at h1 ⊢; omega⟩
        let tagOut (k : Fin K_i) (b : Fin (B_e + B_pos)) : Bool :=
          inp ⟨D * runW + k.1 * bufW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, runW, bufW] at h1 ⊢; omega⟩
        let offOut (k : Fin K_i) : ℕ := bitsToNat fun b : Fin B_pos =>
          inp ⟨D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1, by
            have h1 := Nat.mul_le_mul_right bufW (by omega : k.1 + 1 ≤ K_i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [K_i, runW, bufW] at h1 ⊢; omega⟩
        let pref (d : Fin D) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), len d'
        let tot : ℕ := ∑ d : Fin D, len d
        if tot ≤ K_i ∧
           ∀ k : Fin K_i,
             if k.1 < tot then
               act k = true ∧
               ∃ d : Fin D, pref d ≤ k.1 ∧ k.1 < pref d + len d ∧
                 tagOut k = tag d ∧ offOut k = k.1 - pref d
             else act k = false ∧ (∀ b : Fin (B_e + B_pos), tagOut k b = false) ∧ offOut k = 0
        then 1 else 0)
    (sideX : Fin (∑ i' : Fin S, stSlotW D B_s B_e B_pos (cap i')) → Bool)
    (sideAssign : StSideVar cap D w_chk B_s B_e B_pos → Bool) :
    let bitRecW := 1 + B_s + B_pos + 1
    let eid (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_e =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let ln (i : Fin S) (d : Fin D) : ℕ := bitsToNat fun b : Fin B_pos =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let ab (i : Fin S) (pos : Fin (cap i)) : Bool :=
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let sb (i : Fin S) (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_s =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let ob (i : Fin S) (pos : Fin (cap i)) : ℕ := bitsToNat fun b : Fin B_pos =>
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + B_s + b.1, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let vb (i : Fin S) (pos : Fin (cap i)) : Bool :=
      sideX ⟨stSlotOff cap D B_s B_e B_pos i + D * (B_e + B_pos) + pos.1 * bitRecW + 1 + B_s + B_pos, by
        have ho := stSlotOff_add_le cap D B_s B_e B_pos i
        have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecW] at ho h1 ⊢; omega⟩
    let pL (i : Fin S) (d : Fin D) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), ln i d'
    let tL (i : Fin S) : ℕ := ∑ d : Fin D, ln i d
    let nC (i : Fin S) (d : Fin D) : ℕ := (ln i d + w_chk - 1) / w_chk
    let pC (i : Fin S) (d : Fin D) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), nC i d'
    let tC (i : Fin S) : ℕ := ∑ d : Fin D, nC i d
    ((∀ i : Fin S, (N_pk i).eval (fun p => Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i p)) = 1) ↔
     (∀ i : Fin S,
       tL i ≤ cap i ∧
       (∀ pos : Fin (cap i),
         if pos.1 < tL i then
           ab i pos = true ∧
           ∃ d : Fin D, pL i d ≤ pos.1 ∧ pos.1 < pL i d + ln i d ∧
             sb i pos = d.1 ∧ ob i pos = pos.1 - pL i d
         else ab i pos = false ∧ sb i pos = 0 ∧ ob i pos = 0 ∧ vb i pos = false) ∧
       (∀ k : Fin (stK (cap i) w_chk D),
         if k.1 < tC i then
           sideAssign (.vActChk i k) = true ∧
           ∃ d : Fin D, pC i d ≤ k.1 ∧ k.1 < pC i d + nC i d ∧
             bitsToNat (fun b => sideAssign (.vStrChk i k b)) = d.1 ∧
             bitsToNat (fun b => sideAssign (.vCidxChk i k b)) = k.1 - pC i d ∧
             ∀ q : Fin w_chk,
               if _hq : (k.1 - pC i d) * w_chk + q.1 < ln i d then
                 ∃ hpos : pL i d + ((k.1 - pC i d) * w_chk + q.1) < cap i,
                   sideAssign (.vPayChk i k q) = vb i ⟨pL i d + ((k.1 - pC i d) * w_chk + q.1), hpos⟩
               else sideAssign (.vPayChk i k q) = false
         else
           sideAssign (.vActChk i k) = false ∧
           bitsToNat (fun b => sideAssign (.vStrChk i k b)) = 0 ∧
           bitsToNat (fun b => sideAssign (.vCidxChk i k b)) = 0 ∧
           ∀ q : Fin w_chk, sideAssign (.vPayChk i k q) = false))) ∧
    ((∀ i : Fin S, (N_tg i).eval (fun p => Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i p)) = 1) ↔
     (∀ i : Fin S,
       let nC' (d : Fin D) := bitsToNat (fun b : Fin B_pos => sideAssign (.vNumChk i d b))
       let pC' (d : Fin D) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D => d'.1 < d.1), nC' d'
       let tC' := ∑ d : Fin D, nC' d
       tC' ≤ stK (cap i) w_chk D ∧
       ∀ k : Fin (stK (cap i) w_chk D),
         if k.1 < tC' then
           sideAssign (.vActTag i k) = true ∧
           ∃ d : Fin D, pC' d ≤ k.1 ∧ k.1 < pC' d + nC' d ∧
             bitsToNat (fun b => sideAssign (.vEidChk i k b)) = eid i d ∧
             bitsToNat (fun b => sideAssign (.vLenChk i k b)) = ln i d ∧
             bitsToNat (fun b => sideAssign (.vOffTag i k b)) = k.1 - pC' d
         else
           sideAssign (.vActTag i k) = false ∧
           bitsToNat (fun b => sideAssign (.vEidChk i k b)) = 0 ∧
           bitsToNat (fun b => sideAssign (.vLenChk i k b)) = 0 ∧
           bitsToNat (fun b => sideAssign (.vOffTag i k b)) = 0)) := by
  intro bitRecW eid ln ab sb ob vb pL tL nC pC tC
  have hite1 : ∀ (Q : Prop) [Decidable Q], ((if Q then (1 : K) else 0) = 1) ↔ Q := fun Q _ => by
    by_cases hQ : Q <;> simp [hQ]
  let chkRecW := 1 + B_s + B_pos + w_chk
  let runW := B_pos + (B_e + B_pos)
  let bufW := 1 + (B_e + B_pos) + B_pos
  constructor
  · refine forall_congr' fun i => ?_
    rw [hPkE i, hite1]; dsimp only
    obtain ⟨hL, hBufW, hAC, hSC, hCC, hPC⟩ := stPackWire_eval cap D w_chk B_s B_e B_pos i sideX sideAssign
    dsimp only at hL hBufW hAC hSC hCC hPC
    have hlenE : ∀ d : Fin D, bitsToNat (fun b : Fin B_pos =>
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i ⟨d.1 * B_pos + b.1, _⟩)) = ln i d :=
      fun d => congrArg bitsToNat (funext fun b => hL d b)
    have hAbE : ∀ pos : Fin (cap i),
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i ⟨D * B_pos + pos.1 * bitRecW, _⟩) =
        ab i pos := fun pos => hBufW (pos.1 * bitRecW) (by
          have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega)
    have hSbE : ∀ pos : Fin (cap i), bitsToNat (fun b : Fin B_s =>
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i ⟨D * B_pos + pos.1 * bitRecW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩)) =
        sb i pos := fun pos => congrArg bitsToNat (funext fun b => by
          have hr : pos.1 * bitRecW + 1 + b.1 < cap i * bitRecW := by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega
          have h := hBufW (pos.1 * bitRecW + 1 + b.1) hr
          exact (congrArg (fun p => Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i p))
            (Fin.ext (by dsimp only [bitRecW]; omega))).trans
            (h.trans (congrArg sideX (Fin.ext (by dsimp only [bitRecW]; omega)))))
    have hObE : ∀ pos : Fin (cap i), bitsToNat (fun b : Fin B_pos =>
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
          have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩)) =
        ob i pos := fun pos => congrArg bitsToNat (funext fun b => by
          have hr : pos.1 * bitRecW + 1 + B_s + b.1 < cap i * bitRecW := by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega
          have h := hBufW (pos.1 * bitRecW + 1 + B_s + b.1) hr
          exact (congrArg (fun p => Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i p))
            (Fin.ext (by dsimp only [bitRecW]; omega))).trans
            (h.trans (congrArg sideX (Fin.ext (by dsimp only [bitRecW]; omega)))))
    have hVbE : ∀ pos : Fin (cap i),
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i ⟨D * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
          have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) =
        vb i pos := fun pos => by
          have hr : pos.1 * bitRecW + 1 + B_s + B_pos < cap i * bitRecW := by
            have h1 := Nat.mul_le_mul_right bitRecW (by omega : pos.1 + 1 ≤ cap i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega
          have h := hBufW (pos.1 * bitRecW + 1 + B_s + B_pos) hr
          exact (congrArg (fun p => Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i p))
            (Fin.ext (by dsimp only [bitRecW]; omega))).trans
            (h.trans (congrArg sideX (Fin.ext (by dsimp only [bitRecW]; omega))))
    have hScE : ∀ k : Fin (stK (cap i) w_chk D), bitsToNat (fun b : Fin B_s =>
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i
          ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + b.1, _⟩)) =
        bitsToNat (fun b => sideAssign (.vStrChk i k b)) := fun k => congrArg bitsToNat (funext fun b => hSC k b)
    have hCcE : ∀ k : Fin (stK (cap i) w_chk D), bitsToNat (fun b : Fin B_pos =>
        Sum.elim sideAssign sideX (stPackWire cap D w_chk B_s B_e B_pos i
          ⟨D * B_pos + cap i * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, _⟩)) =
        bitsToNat (fun b => sideAssign (.vCidxChk i k b)) := fun k => congrArg bitsToNat (funext fun b => hCC k b)
    dsimp only [bitRecW, chkRecW] at hAbE hSbE hObE hVbE hScE hCcE
    simp only [hlenE, hAbE, hSbE, hObE, hVbE, hAC, hScE, hCcE, hPC]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => ?_
    split_ifs
    · refine and_congr_right fun _ => exists_congr fun d =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun q => ?_
      split_ifs
      · refine exists_congr fun hpos => ?_
        have hv := hVbE ⟨pL i d + ((k.1 - pC i d) * w_chk + q.1), hpos⟩
        dsimp only [pL, pC, nC] at hv ⊢
        rw [hv]
      · rfl
    · rfl
  · refine forall_congr' fun i => ?_
    rw [hTgE i, hite1]; dsimp only
    obtain ⟨hL, hT', hA, hTO, hO⟩ := stTagWire_eval cap D w_chk B_s B_e B_pos i sideX sideAssign
    dsimp only at hL hT' hA hTO hO
    have hLE : ∀ d : Fin D, bitsToNat (fun b : Fin B_pos =>
        Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i ⟨d.1 * runW + b.1, _⟩)) =
        bitsToNat (fun b : Fin B_pos => sideAssign (.vNumChk i d b)) := fun d => congrArg bitsToNat (funext fun b => hL d b)
    have hOE : ∀ k : Fin (stK (cap i) w_chk D), bitsToNat (fun b : Fin B_pos =>
        Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i
          ⟨D * runW + k.1 * bufW + 1 + (B_e + B_pos) + b.1, _⟩)) =
        bitsToNat (fun b : Fin B_pos => sideAssign (.vOffTag i k b)) := fun k => congrArg bitsToNat (funext fun b => hO k b)
    have hTagIff : ∀ (k : Fin (stK (cap i) w_chk D)) (d : Fin D),
        ((fun b : Fin (B_e + B_pos) =>
            Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i ⟨D * runW + k.1 * bufW + 1 + b.1, _⟩)) =
          (fun b : Fin (B_e + B_pos) =>
            Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i ⟨d.1 * runW + B_pos + b.1, _⟩))) ↔
        (bitsToNat (fun b => sideAssign (.vEidChk i k b)) = eid i d ∧
         bitsToNat (fun b => sideAssign (.vLenChk i k b)) = ln i d) := fun k d => by
      constructor
      · intro heq
        refine ⟨congrArg bitsToNat (funext fun b => ?_), congrArg bitsToNat (funext fun b => ?_)⟩
        · have hb := congrFun heq ⟨b.1, by omega⟩
          have h1 := hTO k ⟨b.1, by omega⟩; have h2 := hT' d ⟨b.1, by omega⟩
          have h := h1.symm.trans (hb.trans h2)
          rw [dif_pos b.2] at h; exact h
        · have hb := congrFun heq ⟨B_e + b.1, by omega⟩
          have h1 := hTO k ⟨B_e + b.1, by omega⟩; have h2 := hT' d ⟨B_e + b.1, by omega⟩
          have h := h1.symm.trans (hb.trans h2)
          rw [dif_neg (by omega : ¬ (B_e + b.1 < B_e))] at h
          simp only [Nat.add_sub_cancel_left] at h
          exact h.trans (congrArg sideX (Fin.ext (by dsimp only; omega)))
      · rintro ⟨he, hl⟩
        have he' := bitsToNat_injective he; have hl' := bitsToNat_injective hl
        funext b; dsimp only [runW, bufW]; rw [hTO k b, hT' d b]
        by_cases hb : b.1 < B_e
        · rw [dif_pos hb]; exact congrFun he' ⟨b.1, hb⟩
        · rw [dif_neg hb]
          have h := congrFun hl' ⟨b.1 - B_e, by omega⟩
          convert h using 2; exact Fin.ext (by dsimp only; omega)
    have hTagZeroIff : ∀ (k : Fin (stK (cap i) w_chk D)),
        (∀ b : Fin (B_e + B_pos),
          Sum.elim sideAssign sideX (stTagWire cap D w_chk B_s B_e B_pos i ⟨D * runW + k.1 * bufW + 1 + b.1, _⟩) = false) ↔
        (bitsToNat (fun b => sideAssign (.vEidChk i k b)) = 0 ∧
         bitsToNat (fun b => sideAssign (.vLenChk i k b)) = 0) := fun k => by
      rw [bitsToNat_eq_zero_iff, bitsToNat_eq_zero_iff]
      constructor
      · intro h; refine ⟨fun b => ?_, fun b => ?_⟩
        · have hb := h ⟨b.1, by omega⟩; have h1 := hTO k ⟨b.1, by omega⟩
          have h' := h1.symm.trans hb; rw [dif_pos b.2] at h'; exact h'
        · have hb := h ⟨B_e + b.1, by omega⟩; have h1 := hTO k ⟨B_e + b.1, by omega⟩
          have h' := h1.symm.trans hb
          rw [dif_neg (by omega : ¬ (B_e + b.1 < B_e))] at h'
          simpa [Nat.add_sub_cancel_left] using h'
      · rintro ⟨he, hl⟩ b; dsimp only [runW, bufW]; rw [hTO k b]
        by_cases hb : b.1 < B_e
        · rw [dif_pos hb]; exact he ⟨b.1, hb⟩
        · rw [dif_neg hb]; exact hl ⟨b.1 - B_e, by omega⟩
    dsimp only [runW, bufW] at hLE hOE hTagIff hTagZeroIff
    simp only [hLE, hA, hOE]
    refine and_congr_right fun _ => forall_congr' fun k => ?_
    split_ifs
    · refine and_congr_right fun _ => exists_congr fun d =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [hTagIff k d, and_assoc]
    · refine and_congr_right fun _ => ?_
      rw [hTagZeroIff k, and_assoc]

private lemma st_bij_iff {K : Type} [Field K] {S_src S_dst : ℕ}
    (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hBsOut : D_out ≤ 2 ^ B_s_out) (hBsIn : D_in ≤ 2 ^ B_s_in)
    (hBpSrc : ∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos)
    (hBpDst : ∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos)
    (N_bij : TensorNet K (((∑ i : Fin S_src, stK (cap_src i) w_chk D_out) +
        (∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in)) * (B_e + 2 * B_pos + w_chk + 1)))
    (hBijE : ∀ input, N_bij.eval input =
      let N_src_chk := ∑ i : Fin S_src, stK (cap_src i) w_chk D_out
      let N_dst_chk := ∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in
      let w := B_e + 2 * B_pos + w_chk
      let act_out (i : Fin N_src_chk) : Bool :=
        input ⟨i.1 * (w + 1), by
          have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
          have : (i.1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp only [N_src_chk, N_dst_chk, w] at this ⊢; omega⟩
      let pay_out (i : Fin N_src_chk) (b : Fin w) : Bool :=
        input ⟨i.1 * (w + 1) + 1 + b.1, by
          have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
          have : (i.1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp only [N_src_chk, N_dst_chk, w] at this ⊢; omega⟩
      let act_in (j : Fin N_dst_chk) : Bool :=
        input ⟨(N_src_chk + j.1) * (w + 1), by
          have : (N_src_chk + j.1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp only [N_src_chk, N_dst_chk, w] at this ⊢; omega⟩
      let pay_in (j : Fin N_dst_chk) (b : Fin w) : Bool :=
        input ⟨(N_src_chk + j.1) * (w + 1) + 1 + b.1, by
          have : (N_src_chk + j.1 + 1) * (w + 1) ≤ (N_src_chk + N_dst_chk) * (w + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp only [N_src_chk, N_dst_chk, w] at this ⊢; omega⟩
      if ∃ e : { i : Fin N_src_chk // act_out i = true } ≃ { j : Fin N_dst_chk // act_in j = true },
          ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0)
    (x : Fin ((∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)) +
              (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j))) → Bool) :
    let totSrcW := ∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)
    let xSrc : Fin totSrcW → Bool := fun p => x ⟨p.1, by omega⟩
    let xDst : Fin (∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j)) → Bool :=
      fun p => x ⟨totSrcW + p.1, by omega⟩
    let bitRecOutW := 1 + B_s_out + B_pos + 1
    let bitRecInW := 1 + B_s_in + B_pos + 1
    let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ := bitsToNat fun b : Fin B_e =>
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + d.1 * (B_e + B_pos) + b.1,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW]; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ := bitsToNat fun b : Fin B_pos =>
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW]; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let actBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecOutW] at h1 ⊢; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let strBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ := bitsToNat fun b : Fin B_s_out =>
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecOutW] at h1 ⊢; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let offBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ := bitsToNat fun b : Fin B_pos =>
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecOutW] at h1 ⊢; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let valBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
      xSrc ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos,
        lt_of_lt_of_le (by
          have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecOutW] at h1 ⊢; omega)
          (stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i)⟩
    let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ := bitsToNat fun b : Fin B_e =>
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + b.1, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ := bitsToNat fun b : Fin B_pos =>
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + B_e + b.1, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW] at ho ⊢; omega⟩
    let actBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let strBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ := bitsToNat fun b : Fin B_s_in =>
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let offBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ := bitsToNat fun b : Fin B_pos =>
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let valBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
      xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
        have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
        have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
    let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
    let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
    let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
    (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ → edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
    (∀ i : Fin S_src, totLenOut i ≤ cap_src i ∧
      ∀ pos : Fin (cap_src i),
        if pos.1 < totLenOut i then
          actBitOut i pos = true ∧ ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
            strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
        else actBitOut i pos = false ∧ strBitOut i pos = 0 ∧ offBitOut i pos = 0 ∧ valBitOut i pos = false) →
    (∀ j : Fin S_dst, totLenIn j ≤ cap_dst j ∧
      ∀ pos : Fin (cap_dst j),
        if pos.1 < totLenIn j then
          actBitIn j pos = true ∧ ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
            strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
        else actBitIn j pos = false ∧ strBitIn j pos = 0 ∧ offBitIn j pos = 0 ∧ valBitIn j pos = false) →
    (N_bij.eval (fun p => Sum.elim
      (Sum.elim (stMkGoodSide cap_src D_out w_chk B_s_out B_e B_pos xSrc)
                (stMkGoodSide cap_dst D_in w_chk B_s_in B_e B_pos xDst))
      x (stBijWire cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos p)) = 1 ↔
     ((∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ → edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
      (∀ i d, 0 < lenOut i d →
        ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
          ∀ q : ℕ, q < lenOut i d →
            ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
              valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
      (∀ j d', 0 < lenIn j d' → ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d'))) := by
  intro totSrcW xSrc xDst bitRecOutW bitRecInW edgeIdOut lenOut actBitOut strBitOut offBitOut valBitOut
    edgeIdIn lenIn actBitIn strBitIn offBitIn valBitIn prefOut totLenOut prefIn totLenIn
    hSrcDist hSB hDB
  have hite1 : ∀ (Q : Prop) [Decidable Q], ((if Q then (1 : K) else 0) = 1) ↔ Q := fun Q _ => by
    by_cases hQ : Q <;> simp [hQ]
  let K_out (i : Fin S_src) := stK (cap_src i) w_chk D_out
  let K_in (j : Fin S_dst) := stK (cap_dst j) w_chk D_in
  let N_src_chk := ∑ i : Fin S_src, K_out i
  let N_dst_chk := ∑ j : Fin S_dst, K_in j
  let w := B_e + 2 * B_pos + w_chk
  let numChkOut (i : Fin S_src) (d : Fin D_out) : ℕ := (lenOut i d + w_chk - 1) / w_chk
  let prefChkOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
    ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), numChkOut i d'
  let totChkOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, numChkOut i d
  let numChkIn (j : Fin S_dst) (d : Fin D_in) : ℕ := (lenIn j d + w_chk - 1) / w_chk
  let prefChkIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
    ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), numChkIn j d'
  let totChkIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, numChkIn j d
  let goodSrc := stMkGoodSide cap_src D_out w_chk B_s_out B_e B_pos xSrc
  let goodDst := stMkGoodSide cap_dst D_in w_chk B_s_in B_e B_pos xDst
  let good := Sum.elim goodSrc goodDst
  rw [hBijE, hite1]; dsimp only
  have hKeyEquiv := (Classical.choose_spec SimpleOmega94.compression_dyadic_router).2.2.2.2
  obtain ⟨hB_src, hB_dst⟩ := stBijWire_eval cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos x good
  dsimp only at hB_src hB_dst
  let eSrc := sigmaFinEquiv (fun i : Fin S_src => K_out i)
  let eDst := sigmaFinEquiv (fun j : Fin S_dst => K_in j)
  let inp := fun p => Sum.elim good x (stBijWire cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos p)
  let actOut (u : Fin N_src_chk) : Bool :=
    inp ⟨u.1 * (w + 1), by
      have := u.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : u.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  let keyOut (u : Fin N_src_chk) (t : Fin (B_e + 2 * B_pos)) : Bool :=
    inp ⟨u.1 * (w + 1) + 1 + t.1, by
      have := u.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : u.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  let payOut (u : Fin N_src_chk) (q : Fin w_chk) : Bool :=
    inp ⟨u.1 * (w + 1) + 1 + (B_e + 2 * B_pos + q.1), by
      have := u.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : u.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  let actIn (v : Fin N_dst_chk) : Bool :=
    inp ⟨(N_src_chk + v.1) * (w + 1), by
      have := v.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + v.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  let keyIn (v : Fin N_dst_chk) (t : Fin (B_e + 2 * B_pos)) : Bool :=
    inp ⟨(N_src_chk + v.1) * (w + 1) + 1 + t.1, by
      have := v.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + v.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  let payIn (v : Fin N_dst_chk) (q : Fin w_chk) : Bool :=
    inp ⟨(N_src_chk + v.1) * (w + 1) + 1 + (B_e + 2 * B_pos + q.1), by
      have := v.2
      have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + v.1 + 1 ≤ N_src_chk + N_dst_chk)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩
  have hGoodSrc := (st_side_mod_iff cap_src D_out w_chk B_s_out B_e B_pos hw hBsOut hBpSrc xSrc goodSrc).mpr ⟨rfl, hSB⟩
  have hGoodDst := (st_side_mod_iff cap_dst D_in w_chk B_s_in B_e B_pos hw hBsIn hBpDst xDst goodDst).mpr ⟨rfl, hDB⟩
  have hSrcSlot : ∀ i : Fin S_src,
      totChkOut i ≤ K_out i ∧
      ∀ k : Fin (K_out i), k.1 < totChkOut i →
        ∃! d : Fin D_out, prefChkOut i d ≤ k.1 ∧ k.1 < prefChkOut i d + numChkOut i d :=
    fun i => ⟨(st_side_slot_iff cap_src D_out w_chk B_s_out B_e B_pos hw hBpSrc xSrc i (hSB i).1).1,
      (st_side_slot_iff cap_src D_out w_chk B_s_out B_e B_pos hw hBpSrc xSrc i (hSB i).1).2.2⟩
  have hDstSlot : ∀ j : Fin S_dst,
      totChkIn j ≤ K_in j ∧
      ∀ k : Fin (K_in j), k.1 < totChkIn j →
        ∃! d : Fin D_in, prefChkIn j d ≤ k.1 ∧ k.1 < prefChkIn j d + numChkIn j d :=
    fun j => ⟨(st_side_slot_iff cap_dst D_in w_chk B_s_in B_e B_pos hw hBpDst xDst j (hDB j).1).1,
      (st_side_slot_iff cap_dst D_in w_chk B_s_in B_e B_pos hw hBpDst xDst j (hDB j).1).2.2⟩
  have hSrcChkInfo : ∀ (i : Fin S_src) (k : Fin (K_out i)),
      (actOut (eSrc ⟨i, k⟩) = true ↔ k.1 < totChkOut i) ∧
      (∀ (d : Fin D_out), prefChkOut i d ≤ k.1 → k.1 < prefChkOut i d + numChkOut i d →
        k.1 < totChkOut i ∧
        bitsToNat (keyOut (eSrc ⟨i, k⟩)) =
          edgeIdOut i d + 2 ^ B_e * (lenOut i d + 2 ^ B_pos * (k.1 - prefChkOut i d)) ∧
        ∀ q : Fin w_chk,
          payOut (eSrc ⟨i, k⟩) q =
            if _hq : (k.1 - prefChkOut i d) * w_chk + q.1 < lenOut i d then
              if hp : prefOut i d + ((k.1 - prefChkOut i d) * w_chk + q.1) < cap_src i then
                valBitOut i ⟨prefOut i d + ((k.1 - prefChkOut i d) * w_chk + q.1), hp⟩
              else false
            else false) := fun i k => by
    have hpk := (hGoodSrc.2.1 i).2.2 k
    have htg := (hGoodSrc.2.2 i).2 k
    have hnum : ∀ d : Fin D_out, bitsToNat (fun b : Fin B_pos => goodSrc (.vNumChk i d b)) = numChkOut i d := fun d =>
      (divCeil_iff_mul_bounds hw).mp ⟨(hGoodSrc.1 i d).2.1, (hGoodSrc.1 i d).2.2⟩
    simp only [hnum] at htg
    constructor
    · dsimp only [actOut, inp]; rw [(hB_src i k).1]; change goodSrc (.vActChk i k) = true ↔ k.1 < totChkOut i
      by_cases hlt : k.1 < totChkOut i
      · rw [if_pos hlt] at hpk; simp [hlt, hpk.1]
      · rw [if_neg hlt] at hpk; simp [hlt, hpk.1]
    · intro d hd1 hd2
      have hlt : k.1 < totChkOut i := lt_of_lt_of_le hd2 (prefSum_add_le_tot (numChkOut i) d)
      rw [if_pos hlt] at hpk htg
      obtain ⟨_, _, hru⟩ := (hSrcSlot i).2 k hlt
      obtain ⟨_, d1, hd1a, hd1b, _, hcidx, hpay⟩ := hpk
      obtain ⟨_, d2, hd2a, hd2b, heid, hln, _⟩ := htg
      have heq1 : d1 = d := (hru d1 ⟨hd1a, hd1b⟩).trans (hru d ⟨hd1, hd2⟩).symm
      have heq2 : d2 = d := (hru d2 ⟨hd2a, hd2b⟩).trans (hru d ⟨hd1, hd2⟩).symm
      rw [heq1] at hcidx hpay; rw [heq2] at heid hln
      refine ⟨hlt, ?_, ?_⟩
      · dsimp only [keyOut, inp]; rw [(hB_src i k).2.1]
        change bitsToNat (fun b => goodSrc (.vEidChk i k b)) +
          2 ^ B_e * (bitsToNat (fun b => goodSrc (.vLenChk i k b)) +
            2 ^ B_pos * bitsToNat (fun b => goodSrc (.vCidxChk i k b))) = _
        rw [heid, hln, hcidx]
      · intro q; dsimp only [payOut, inp]; rw [(hB_src i k).2.2 q]; change goodSrc (.vPayChk i k q) = _
        have hpq := hpay q
        by_cases hj : (k.1 - prefChkOut i d) * w_chk + q.1 < lenOut i d
        · rw [dif_pos hj] at hpq; rw [dif_pos hj]
          obtain ⟨hpos, hveq⟩ := hpq; rw [dif_pos hpos]; exact hveq
        · rw [dif_neg hj] at hpq; rw [dif_neg hj]; exact hpq
  have hDstChkInfo : ∀ (j : Fin S_dst) (k : Fin (K_in j)),
      (actIn (eDst ⟨j, k⟩) = true ↔ k.1 < totChkIn j) ∧
      (∀ (d : Fin D_in), prefChkIn j d ≤ k.1 → k.1 < prefChkIn j d + numChkIn j d →
        k.1 < totChkIn j ∧
        bitsToNat (keyIn (eDst ⟨j, k⟩)) =
          edgeIdIn j d + 2 ^ B_e * (lenIn j d + 2 ^ B_pos * (k.1 - prefChkIn j d)) ∧
        ∀ q : Fin w_chk,
          payIn (eDst ⟨j, k⟩) q =
            if _hq : (k.1 - prefChkIn j d) * w_chk + q.1 < lenIn j d then
              if hp : prefIn j d + ((k.1 - prefChkIn j d) * w_chk + q.1) < cap_dst j then
                valBitIn j ⟨prefIn j d + ((k.1 - prefChkIn j d) * w_chk + q.1), hp⟩
              else false
            else false) := fun j k => by
    have hpk := (hGoodDst.2.1 j).2.2 k
    have htg := (hGoodDst.2.2 j).2 k
    have hnum : ∀ d : Fin D_in, bitsToNat (fun b : Fin B_pos => goodDst (.vNumChk j d b)) = numChkIn j d := fun d =>
      (divCeil_iff_mul_bounds hw).mp ⟨(hGoodDst.1 j d).2.1, (hGoodDst.1 j d).2.2⟩
    simp only [hnum] at htg
    constructor
    · dsimp only [actIn, inp]; rw [(hB_dst j k).1]; change goodDst (.vActChk j k) = true ↔ k.1 < totChkIn j
      by_cases hlt : k.1 < totChkIn j
      · rw [if_pos hlt] at hpk; simp [hlt, hpk.1]
      · rw [if_neg hlt] at hpk; simp [hlt, hpk.1]
    · intro d hd1 hd2
      have hlt : k.1 < totChkIn j := lt_of_lt_of_le hd2 (prefSum_add_le_tot (numChkIn j) d)
      rw [if_pos hlt] at hpk htg
      obtain ⟨_, _, hru⟩ := (hDstSlot j).2 k hlt
      obtain ⟨_, d1, hd1a, hd1b, _, hcidx, hpay⟩ := hpk
      obtain ⟨_, d2, hd2a, hd2b, heid, hln, _⟩ := htg
      have heq1 : d1 = d := (hru d1 ⟨hd1a, hd1b⟩).trans (hru d ⟨hd1, hd2⟩).symm
      have heq2 : d2 = d := (hru d2 ⟨hd2a, hd2b⟩).trans (hru d ⟨hd1, hd2⟩).symm
      rw [heq1] at hcidx hpay; rw [heq2] at heid hln
      refine ⟨hlt, ?_, ?_⟩
      · dsimp only [keyIn, inp]; rw [(hB_dst j k).2.1]
        change bitsToNat (fun b => goodDst (.vEidChk j k b)) +
          2 ^ B_e * (bitsToNat (fun b => goodDst (.vLenChk j k b)) +
            2 ^ B_pos * bitsToNat (fun b => goodDst (.vCidxChk j k b))) = _
        rw [heid, hln, hcidx]
      · intro q; dsimp only [payIn, inp]; rw [(hB_dst j k).2.2 q]; change goodDst (.vPayChk j k q) = _
        have hpq := hpay q
        by_cases hj : (k.1 - prefChkIn j d) * w_chk + q.1 < lenIn j d
        · rw [dif_pos hj] at hpq; rw [dif_pos hj]
          obtain ⟨hpos, hveq⟩ := hpq; rw [dif_pos hpos]; exact hveq
        · rw [dif_neg hj] at hpq; rw [dif_neg hj]; exact hpq
  have hOutKeyInj : ∀ u₁ u₂ : Fin N_src_chk, actOut u₁ = true → actOut u₂ = true →
      bitsToNat (keyOut u₁) = bitsToNat (keyOut u₂) → u₁ = u₂ := by
    intro u₁ u₂ ha₁ ha₂ hk
    rcases eSrc.surjective u₁ with ⟨⟨i₁, k₁⟩, rfl⟩
    rcases eSrc.surjective u₂ with ⟨⟨i₂, k₂⟩, rfl⟩
    have hlt₁ := (hSrcChkInfo i₁ k₁).1.mp ha₁
    have hlt₂ := (hSrcChkInfo i₂ k₂).1.mp ha₂
    obtain ⟨d₁, ⟨h1a, h1b⟩, _⟩ := (hSrcSlot i₁).2 k₁ hlt₁
    obtain ⟨d₂, ⟨h2a, h2b⟩, _⟩ := (hSrcSlot i₂).2 k₂ hlt₂
    rw [((hSrcChkInfo i₁ k₁).2 d₁ h1a h1b).2.1, ((hSrcChkInfo i₂ k₂).2 d₂ h2a h2b).2.1] at hk
    have hp1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hk
    have hp2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp1.2
    have hpos1 : 0 < lenOut i₁ d₁ := by
      by_contra h0; have hz : lenOut i₁ d₁ = 0 := by omega
      have hnc : numChkOut i₁ d₁ = 0 := by dsimp only [numChkOut]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
      omega
    have hpos2 : 0 < lenOut i₂ d₂ := by
      by_contra h0; have hz : lenOut i₂ d₂ = 0 := by omega
      have hnc : numChkOut i₂ d₂ = 0 := by dsimp only [numChkOut]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
      omega
    obtain ⟨hi, hd⟩ := hSrcDist i₁ d₁ i₂ d₂ hpos1 hpos2 hp1.1
    subst hi; subst hd
    have hkEq : k₁ = k₂ := Fin.ext (by omega)
    rw [hkEq]
  have hKeyIff := hKeyEquiv N_src_chk N_dst_chk (B_e + 2 * B_pos) w_chk
    actOut keyOut payOut actIn keyIn payIn hOutKeyInj
  have hRawBijIff : (∃ e : { i : Fin N_src_chk // actOut i = true } ≃ { j : Fin N_dst_chk // actIn j = true },
      ∀ i, (fun t : Fin w => inp ⟨(N_src_chk + (e i).1.1) * (w + 1) + 1 + t.1, by
          have := (e i).1.2
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + (e i).1.1 + 1 ≤ N_src_chk + N_dst_chk)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩) =
           (fun t : Fin w => inp ⟨i.1.1 * (w + 1) + 1 + t.1, by
          have := i.1.2
          have h1 := Nat.mul_le_mul_right (w + 1) (by omega : i.1.1 + 1 ≤ N_src_chk + N_dst_chk)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [N_src_chk, N_dst_chk, K_out, K_in, w] at h1 ⊢; omega⟩)) ↔
    (∃ e : { i : Fin N_src_chk // actOut i = true } ≃ { j : Fin N_dst_chk // actIn j = true },
      ∀ i, (fun t : Fin (B_e + 2 * B_pos + w_chk) =>
            if ht : t.1 < B_e + 2 * B_pos then keyIn (e i).1 ⟨t.1, ht⟩
            else payIn (e i).1 ⟨t.1 - (B_e + 2 * B_pos), by omega⟩) =
           (fun t : Fin (B_e + 2 * B_pos + w_chk) =>
            if ht : t.1 < B_e + 2 * B_pos then keyOut i.1 ⟨t.1, ht⟩
            else payOut i.1 ⟨t.1 - (B_e + 2 * B_pos), by omega⟩)) := by
    constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i => funext fun t => ?_⟩
    · have hti := congrFun (he i) t
      by_cases ht : t.1 < B_e + 2 * B_pos
      · simp only [ht, ↓reduceDIte]; exact hti
      · simp only [ht, ↓reduceDIte]; dsimp only [payIn, payOut]
        convert hti using 2 <;> exact Fin.ext (by dsimp only [w]; omega)
    · have hti := congrFun (he i) t
      by_cases ht : t.1 < B_e + 2 * B_pos
      · simp only [ht, ↓reduceDIte] at hti; exact hti
      · simp only [ht, ↓reduceDIte] at hti; dsimp only [payIn, payOut] at hti
        convert hti using 2 <;> exact Fin.ext (by dsimp only [w]; omega)
  dsimp only at hKeyIff
  rw [hRawBijIff, hKeyIff]
  constructor
  · rintro ⟨hInInj, hAB, hBA⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j₁ d₁ j₂ d₂ hpos1 hpos2 heid
      have hnc1 : 0 < numChkIn j₁ d₁ := Nat.div_pos (by omega) (by omega)
      have hnc2 : 0 < numChkIn j₂ d₂ := Nat.div_pos (by omega) (by omega)
      have htot1 := (hDstSlot j₁).1
      have htot2 := (hDstSlot j₂).1
      let k₁ : Fin (K_in j₁) := ⟨prefChkIn j₁ d₁, lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j₁) d₁; change prefChkIn j₁ d₁ + numChkIn j₁ d₁ ≤ totChkIn j₁ at this; omega) htot1⟩
      let k₂ : Fin (K_in j₂) := ⟨prefChkIn j₂ d₂, lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j₂) d₂; change prefChkIn j₂ d₂ + numChkIn j₂ d₂ ≤ totChkIn j₂ at this; omega) htot2⟩
      have hi1 := (hDstChkInfo j₁ k₁).2 d₁ (le_refl _) (by dsimp only [k₁]; omega)
      have hi2 := (hDstChkInfo j₂ k₂).2 d₂ (le_refl _) (by dsimp only [k₂]; omega)
      obtain ⟨u₁, hu1A, hu1K, _⟩ := hBA (eDst ⟨j₁, k₁⟩) ((hDstChkInfo j₁ k₁).1.mpr hi1.1)
      obtain ⟨u₂, hu2A, hu2K, _⟩ := hBA (eDst ⟨j₂, k₂⟩) ((hDstChkInfo j₂ k₂).1.mpr hi2.1)
      rcases eSrc.surjective u₁ with ⟨⟨i₁, ks₁⟩, rfl⟩
      rcases eSrc.surjective u₂ with ⟨⟨i₂, ks₂⟩, rfl⟩
      obtain ⟨ds₁, ⟨hs1a, hs1b⟩, _⟩ := (hSrcSlot i₁).2 ks₁ ((hSrcChkInfo i₁ ks₁).1.mp hu1A)
      obtain ⟨ds₂, ⟨hs2a, hs2b⟩, _⟩ := (hSrcSlot i₂).2 ks₂ ((hSrcChkInfo i₂ ks₂).1.mp hu2A)
      rw [((hSrcChkInfo i₁ ks₁).2 ds₁ hs1a hs1b).2.1, hi1.2.1] at hu1K
      rw [((hSrcChkInfo i₂ ks₂).2 ds₂ hs2a hs2b).2.1, hi2.2.1] at hu2K
      have hp1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hu1K
      have hp2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hu2K
      have hq1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp1.2
      have hq2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp2.2
      have hl1eq : lenOut i₁ ds₁ = lenIn j₁ d₁ := hq1.1
      have hl2eq : lenOut i₂ ds₂ = lenIn j₂ d₂ := hq2.1
      have hspos1 : 0 < lenOut i₁ ds₁ := by omega
      have hspos2 : 0 < lenOut i₂ ds₂ := by omega
      obtain ⟨hieq, hdeq⟩ := hSrcDist i₁ ds₁ i₂ ds₂ hspos1 hspos2 (hp1.1.trans (heid.trans hp2.1.symm))
      subst hieq; subst hdeq
      have hlnEq : lenIn j₁ d₁ = lenIn j₂ d₂ := hq1.1.symm.trans hq2.1
      have hkEq : bitsToNat (keyIn (eDst ⟨j₁, k₁⟩)) = bitsToNat (keyIn (eDst ⟨j₂, k₂⟩)) := by
        rw [hi1.2.1, hi2.2.1, heid, hlnEq]; dsimp only [k₁, k₂]; simp
      have hvEq := hInInj (eDst ⟨j₁, k₁⟩) (eDst ⟨j₂, k₂⟩) ((hDstChkInfo j₁ k₁).1.mpr hi1.1) ((hDstChkInfo j₂ k₂).1.mpr hi2.1) hkEq
      have hsig := eDst.injective hvEq
      have hjEq : j₁ = j₂ := congrArg Sigma.fst hsig
      subst hjEq
      have hkVal : k₁.1 = k₂.1 := congrArg (fun p : Σ j, Fin (K_in j) => p.2.1) hsig
      dsimp only [k₁, k₂] at hkVal
      have hdEq : d₁ = d₂ := by
        rcases lt_trichotomy d₁.1 d₂.1 with hlt | heq | hgt
        · have hm := prefSum_mono (numChkIn j₁) hlt; dsimp only [prefChkIn] at hkVal; omega
        · exact Fin.ext heq
        · have hm := prefSum_mono (numChkIn j₁) hgt; dsimp only [prefChkIn] at hkVal; omega
      exact ⟨rfl, hdEq⟩
    · intro i d hpos
      have hnc : 0 < numChkOut i d := Nat.div_pos (by omega) (by omega)
      have htot := (hSrcSlot i).1
      let k0 : Fin (K_out i) := ⟨prefChkOut i d, lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkOut i) d; change prefChkOut i d + numChkOut i d ≤ totChkOut i at this; omega) htot⟩
      have hi0 := (hSrcChkInfo i k0).2 d (le_refl _) (by dsimp only [k0]; omega)
      obtain ⟨v0, hv0A, hv0K, _⟩ := hAB (eSrc ⟨i, k0⟩) ((hSrcChkInfo i k0).1.mpr hi0.1)
      rcases eDst.surjective v0 with ⟨⟨j, kd0⟩, rfl⟩
      obtain ⟨d', ⟨hd'a, hd'b⟩, _⟩ := (hDstSlot j).2 kd0 ((hDstChkInfo j kd0).1.mp hv0A)
      rw [((hDstChkInfo j kd0).2 d' hd'a hd'b).2.1, hi0.2.1] at hv0K
      have hp1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hv0K
      have hp2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp1.2
      have hlnEq0 : lenIn j d' = lenOut i d := hp2.1
      have hposIn : 0 < lenIn j d' := by omega
      refine ⟨j, d', hposIn, hp1.1, hlnEq0, fun q hq => ?_⟩
      have h1 : prefIn j d' + q < cap_dst j :=
        lt_of_lt_of_le (Nat.add_lt_add_left (by omega) (prefIn j d')) (le_trans (prefSum_add_le_tot (lenIn j) d') (hDB j).1)
      have h2 : prefOut i d + q < cap_src i :=
        lt_of_lt_of_le (Nat.add_lt_add_left hq (prefOut i d)) (le_trans (prefSum_add_le_tot (lenOut i) d) (hSB i).1)
      refine ⟨h1, h2, ?_⟩
      let cidx := q / w_chk
      let rem : Fin w_chk := ⟨q % w_chk, Nat.mod_lt q (by omega)⟩
      have hqr : cidx * w_chk + rem.1 = q := by dsimp only [cidx, rem]; rw [mul_comm (q / w_chk) w_chk, Nat.div_add_mod]
      have hcidxLt : cidx < numChkOut i d := by
        have hdiv := Nat.div_add_mod (lenOut i d + w_chk - 1) w_chk
        have hmod := Nat.mod_lt (lenOut i d + w_chk - 1) (by omega : 0 < w_chk)
        dsimp only [cidx, numChkOut]
        exact Nat.div_lt_of_lt_mul (by omega)
      let kq : Fin (K_out i) := ⟨prefChkOut i d + cidx,
        lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkOut i) d; change prefChkOut i d + numChkOut i d ≤ totChkOut i at this; omega) htot⟩
      have hiq := (hSrcChkInfo i kq).2 d (Nat.le_add_right _ _) (Nat.add_lt_add_left hcidxLt _)
      obtain ⟨vq, hvqA, hvqK, hvqP⟩ := hAB (eSrc ⟨i, kq⟩) ((hSrcChkInfo i kq).1.mpr hiq.1)
      rcases eDst.surjective vq with ⟨⟨j2, kd2⟩, rfl⟩
      obtain ⟨d2, ⟨hd2a, hd2b⟩, _⟩ := (hDstSlot j2).2 kd2 ((hDstChkInfo j2 kd2).1.mp hvqA)
      have hid2 := (hDstChkInfo j2 kd2).2 d2 hd2a hd2b
      rw [hid2.2.1, hiq.2.1] at hvqK
      have hq1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hvqK
      have hq2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hq1.2
      have hln2Eq : lenIn j2 d2 = lenOut i d := hq2.1
      have hpos2 : 0 < lenIn j2 d2 := by omega
      have hjd2Eq : j2 = j ∧ d2 = d' := by
        have hnc2 : 0 < numChkIn j2 d2 := Nat.div_pos (by omega) (by omega)
        have htot2 := (hDstSlot j2).1
        let k20 : Fin (K_in j2) := ⟨prefChkIn j2 d2, lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j2) d2; change prefChkIn j2 d2 + numChkIn j2 d2 ≤ totChkIn j2 at this; omega) htot2⟩
        have hi20 := (hDstChkInfo j2 k20).2 d2 (le_refl _) (by dsimp only [k20]; omega)
        have htot1 := (hDstSlot j).1
        have hnc1 : 0 < numChkIn j d' := Nat.div_pos (by omega) (by omega)
        let k10 : Fin (K_in j) := ⟨prefChkIn j d', lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j) d'; change prefChkIn j d' + numChkIn j d' ≤ totChkIn j at this; omega) htot1⟩
        have hi10 := (hDstChkInfo j k10).2 d' (le_refl _) (by dsimp only [k10]; omega)
        have hkeyEq : bitsToNat (keyIn (eDst ⟨j2, k20⟩)) = bitsToNat (keyIn (eDst ⟨j, k10⟩)) := by
          have he2 : edgeIdIn j2 d2 = edgeIdOut i d := hq1.1
          have he1 : edgeIdIn j d' = edgeIdOut i d := hp1.1
          rw [hi20.2.1, hi10.2.1, he2, he1, hln2Eq, hlnEq0]; dsimp only [k20, k10]; simp
        have hveq := hInInj (eDst ⟨j2, k20⟩) (eDst ⟨j, k10⟩) ((hDstChkInfo j2 k20).1.mpr hi20.1) ((hDstChkInfo j k10).1.mpr hi10.1) hkeyEq
        have hsig := eDst.injective hveq
        have hjE : j2 = j := congrArg Sigma.fst hsig
        subst hjE
        have hkVal : k20.1 = k10.1 := congrArg (fun p : Σ j, Fin (K_in j) => p.2.1) hsig
        dsimp only [k20, k10] at hkVal
        refine ⟨rfl, ?_⟩
        rcases lt_trichotomy d2.1 d'.1 with hlt | heq | hgt
        · have hm := prefSum_mono (numChkIn j2) hlt; dsimp only [prefChkIn] at hkVal; omega
        · exact Fin.ext heq
        · have hm := prefSum_mono (numChkIn j2) hgt; dsimp only [prefChkIn] at hkVal; omega
      rcases hjd2Eq with ⟨rfl, rfl⟩
      have hpr := congrFun hvqP rem
      rw [hid2.2.2 rem, hiq.2.2 rem] at hpr
      have hcEq : kd2.1 - prefChkIn j2 d2 = cidx := by
        have hsub : kd2.1 - prefChkIn j2 d2 = kq.1 - prefChkOut i d := hq2.2
        have hkqs : kq.1 - prefChkOut i d = cidx := Nat.add_sub_cancel_left (prefChkOut i d) cidx
        exact hsub.trans hkqs
      have hkqSub : kq.1 - prefChkOut i d = cidx := Nat.add_sub_cancel_left (prefChkOut i d) cidx
      simp only [hcEq, hkqSub, hqr] at hpr
      have hqIn : q < lenIn j2 d2 := by omega
      rw [dif_pos hqIn, dif_pos h1, dif_pos hq, dif_pos h2] at hpr
      exact hpr
    · intro j d' hpos
      have hnc : 0 < numChkIn j d' := Nat.div_pos (by omega) (by omega)
      have htot := (hDstSlot j).1
      let k0 : Fin (K_in j) := ⟨prefChkIn j d', lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j) d'; change prefChkIn j d' + numChkIn j d' ≤ totChkIn j at this; omega) htot⟩
      have hi0 := (hDstChkInfo j k0).2 d' (le_refl _) (by dsimp only [k0]; omega)
      obtain ⟨u0, hu0A, hu0K, _⟩ := hBA (eDst ⟨j, k0⟩) ((hDstChkInfo j k0).1.mpr hi0.1)
      rcases eSrc.surjective u0 with ⟨⟨i, ks0⟩, rfl⟩
      obtain ⟨d, ⟨hda, hdb⟩, _⟩ := (hSrcSlot i).2 ks0 ((hSrcChkInfo i ks0).1.mp hu0A)
      rw [((hSrcChkInfo i ks0).2 d hda hdb).2.1, hi0.2.1] at hu0K
      have hp1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hu0K
      have hp2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp1.2
      have hlnEq : lenOut i d = lenIn j d' := hp2.1
      exact ⟨i, d, by omega, hp1.1, hlnEq⟩
  · rintro ⟨hDstDist, hFwd, hBwd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v₁ v₂ ha₁ ha₂ hk
      rcases eDst.surjective v₁ with ⟨⟨j₁, k₁⟩, rfl⟩
      rcases eDst.surjective v₂ with ⟨⟨j₂, k₂⟩, rfl⟩
      obtain ⟨d₁, ⟨h1a, h1b⟩, _⟩ := (hDstSlot j₁).2 k₁ ((hDstChkInfo j₁ k₁).1.mp ha₁)
      obtain ⟨d₂, ⟨h2a, h2b⟩, _⟩ := (hDstSlot j₂).2 k₂ ((hDstChkInfo j₂ k₂).1.mp ha₂)
      rw [((hDstChkInfo j₁ k₁).2 d₁ h1a h1b).2.1, ((hDstChkInfo j₂ k₂).2 d₂ h2a h2b).2.1] at hk
      have hp1 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hk
      have hp2 := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hp1.2
      have hpos1 : 0 < lenIn j₁ d₁ := by
        by_contra h0; have hz : lenIn j₁ d₁ = 0 := by omega
        have hnc : numChkIn j₁ d₁ = 0 := by dsimp only [numChkIn]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
        omega
      have hpos2 : 0 < lenIn j₂ d₂ := by
        by_contra h0; have hz : lenIn j₂ d₂ = 0 := by omega
        have hnc : numChkIn j₂ d₂ = 0 := by dsimp only [numChkIn]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
        omega
      obtain ⟨hj, hd⟩ := hDstDist j₁ d₁ j₂ d₂ hpos1 hpos2 hp1.1
      subst hj; subst hd
      have hkEq : k₁ = k₂ := Fin.ext (by omega)
      rw [hkEq]
    · intro u huA
      rcases eSrc.surjective u with ⟨⟨i, k⟩, rfl⟩
      obtain ⟨d, ⟨hda, hdb⟩, _⟩ := (hSrcSlot i).2 k ((hSrcChkInfo i k).1.mp huA)
      have hpos : 0 < lenOut i d := by
        by_contra h0; have hz : lenOut i d = 0 := by omega
        have hnc : numChkOut i d = 0 := by dsimp only [numChkOut]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
        omega
      obtain ⟨j, d', hposIn, heid, hln, hbits⟩ := hFwd i d hpos
      have hncEq : numChkIn j d' = numChkOut i d := by dsimp only [numChkIn, numChkOut]; rw [hln]
      have htot := (hDstSlot j).1
      let k' : Fin (K_in j) := ⟨prefChkIn j d' + (k.1 - prefChkOut i d),
        lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkIn j) d'; change prefChkIn j d' + numChkIn j d' ≤ totChkIn j at this; omega) htot⟩
      have hi1 := (hSrcChkInfo i k).2 d hda hdb
      have hi2 := (hDstChkInfo j k').2 d' (by dsimp only [k']; omega) (by dsimp only [k']; omega)
      refine ⟨eDst ⟨j, k'⟩, (hDstChkInfo j k').1.mpr hi2.1, ?_, ?_⟩
      · rw [hi2.2.1, hi1.2.1, heid, hln]; dsimp only [k']; simp
      · funext q; rw [hi2.2.2 q, hi1.2.2 q]
        have hsub : k'.1 - prefChkIn j d' = k.1 - prefChkOut i d := by dsimp only [k']; omega
        simp only [hsub, hln]
        by_cases hq : (k.1 - prefChkOut i d) * w_chk + q.1 < lenOut i d
        · obtain ⟨h1, h2, hveq⟩ := hbits ((k.1 - prefChkOut i d) * w_chk + q.1) hq
          rw [dif_pos hq, dif_pos h1, dif_pos hq, dif_pos h2]; exact hveq
        · rw [dif_neg hq, dif_neg hq]
    · intro v hvA
      rcases eDst.surjective v with ⟨⟨j, k'⟩, rfl⟩
      obtain ⟨d', ⟨hd'a, hd'b⟩, _⟩ := (hDstSlot j).2 k' ((hDstChkInfo j k').1.mp hvA)
      have hposIn : 0 < lenIn j d' := by
        by_contra h0; have hz : lenIn j d' = 0 := by omega
        have hnc : numChkIn j d' = 0 := by dsimp only [numChkIn]; rw [hz]; exact Nat.div_eq_of_lt (by omega)
        omega
      obtain ⟨i, d, hposOut, heid, hln⟩ := hBwd j d' hposIn
      obtain ⟨j2, d2, hpos2, heid2, hln2, hbits⟩ := hFwd i d hposOut
      obtain ⟨hjEq, hdEq⟩ := hDstDist j2 d2 j d' hpos2 hposIn (heid2.trans heid)
      subst hjEq; subst hdEq
      have hncEq : numChkOut i d = numChkIn j2 d2 := by dsimp only [numChkOut, numChkIn]; rw [hln]
      have htot := (hSrcSlot i).1
      let k : Fin (K_out i) := ⟨prefChkOut i d + (k'.1 - prefChkIn j2 d2),
        lt_of_lt_of_le (by have := prefSum_add_le_tot (numChkOut i) d; change prefChkOut i d + numChkOut i d ≤ totChkOut i at this; omega) htot⟩
      have hi1 := (hSrcChkInfo i k).2 d (by dsimp only [k]; omega) (by dsimp only [k]; omega)
      have hi2 := (hDstChkInfo j2 k').2 d2 hd'a hd'b
      refine ⟨eSrc ⟨i, k⟩, (hSrcChkInfo i k).1.mpr hi1.1, ?_, ?_⟩
      · rw [hi1.2.1, hi2.2.1, heid, hln]; dsimp only [k]; simp
      · funext q; rw [hi1.2.2 q, hi2.2.2 q]
        have hsub : k.1 - prefChkOut i d = k'.1 - prefChkIn j2 d2 := by dsimp only [k]; omega
        simp only [hsub, hln]
        by_cases hq : (k'.1 - prefChkIn j2 d2) * w_chk + q.1 < lenIn j2 d2
        · obtain ⟨h1, h2, hveq⟩ := hbits ((k'.1 - prefChkIn j2 d2) * w_chk + q.1) (by omega)
          rw [dif_pos hq, dif_pos h2, dif_pos hq, dif_pos h1]; exact hveq.symm
        · rw [dif_neg hq, dif_neg hq]

private lemma dyadicStreamTransport_exists {K : Type} [Field K] (a : ℕ) (C_rt ζ : ℝ)
    (hCrt : 0 < C_rt) (hζ : 0 < ζ)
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
        if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
      (netVol K activeBijFun : ℝ) ≤
        C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ)
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hBsOut : D_out ≤ 2 ^ B_s_out) (hBsIn : D_in ≤ 2 ^ B_s_in)
    (hBpSrc : ∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos)
    (hBpDst : ∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos)
    (hWide : (max 1 (Nat.clog 2 (max 1 (max (∑ i : Fin S_src, stK (cap_src i) w_chk D_out)
      (∑ j : Fin S_dst, stK (cap_dst j) w_chk D_in))))) ^ a ≤ B_e + 2 * B_pos + w_chk + 1) :
    let C_arith := Classical.choose SimpleOmega94.compression_prep.2.2.2.1
    let C_sp := Classical.choose SimpleOmega94.compression_stream_pack
    let K_out (i : Fin S_src) := stK (cap_src i) w_chk D_out
    let K_in (j : Fin S_dst) := stK (cap_dst j) w_chk D_in
    let N_src_chk := ∑ i : Fin S_src, K_out i
    let N_dst_chk := ∑ j : Fin S_dst, K_in j
    let M_st := max 1 (max N_src_chk N_dst_chk)
    let h_st := max 1 (Nat.clog 2 M_st)
    let bitRecOutW := 1 + B_s_out + B_pos + 1
    let bitRecInW := 1 + B_s_in + B_pos + 1
    let totSrcW := ∑ i : Fin S_src, stSlotW D_out B_s_out B_e B_pos (cap_src i)
    let totDstW := ∑ j : Fin S_dst, stSlotW D_in B_s_in B_e B_pos (cap_dst j)
    let totIn := totSrcW + totDstW
    let k_src (i : Fin S_src) := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
    let k_dst (j : Fin S_dst) := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
    let k_chk_out (i : Fin S_src) := max 1 (Nat.clog 2 (D_out + K_out i))
    let k_chk_in (j : Fin S_dst) := max 1 (Nat.clog 2 (D_in + K_in j))
    ∃ N : TensorNet K totIn,
      (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
      (∀ x : Fin totIn → Bool,
        let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ := bitsToNat fun b : Fin B_e =>
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + d.1 * (B_e + B_pos) + b.1, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW] at ho ⊢; omega⟩
        let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ := bitsToNat fun b : Fin B_pos =>
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + d.1 * (B_e + B_pos) + B_e + b.1, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW] at ho ⊢; omega⟩
        let actBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
        let strBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ := bitsToNat fun b : Fin B_s_out =>
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
        let offBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ := bitsToNat fun b : Fin B_pos =>
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
        let valBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
          x ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
        let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ := bitsToNat fun b : Fin B_e =>
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + b.1, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW] at ho ⊢; omega⟩
        let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ := bitsToNat fun b : Fin B_pos =>
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + B_e + b.1, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW] at ho ⊢; omega⟩
        let actBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
        let strBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ := bitsToNat fun b : Fin B_s_in =>
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
        let offBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ := bitsToNat fun b : Fin B_pos =>
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
        let valBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
          x ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW, bitRecInW] at ho h1 ⊢; omega⟩
        let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
        let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
        let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
        let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
        (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
          edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
        N.eval x =
          if (∀ i : Fin S_src,
                totLenOut i ≤ cap_src i ∧
                ∀ pos : Fin (cap_src i),
                  if pos.1 < totLenOut i then
                    actBitOut i pos = true ∧
                    ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                      strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
                  else
                    actBitOut i pos = false ∧ strBitOut i pos = 0 ∧
                    offBitOut i pos = 0 ∧ valBitOut i pos = false) ∧
             (∀ j : Fin S_dst,
                totLenIn j ≤ cap_dst j ∧
                ∀ pos : Fin (cap_dst j),
                  if pos.1 < totLenIn j then
                    actBitIn j pos = true ∧
                    ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                      strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
                  else
                    actBitIn j pos = false ∧ strBitIn j pos = 0 ∧
                    offBitIn j pos = 0 ∧ valBitIn j pos = false) ∧
             (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
             (∀ i d, 0 < lenOut i d →
                ∃ j d', 0 < lenIn j d' ∧
                  edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
                  ∀ q : ℕ, q < lenOut i d →
                    ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                      valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
             (∀ j d', 0 < lenIn j d' →
                ∃ i d, 0 < lenOut i d ∧
                  edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
          then 1 else 0) ∧
      (N.size : ℝ) ≤
        ((50 * C_arith + 12 * C_sp + 500 : ℕ) : ℝ) *
          (((∑ i : Fin S_src,
              (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
               2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
               (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
            ∑ j : Fin S_dst,
              (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
               2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
               (D_in + K_in j + 1) * (B_pos + 1) ^ 2) +
            totIn + 1 : ℕ) : ℝ) +
           C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  intro C_arith C_sp K_out K_in N_src_chk N_dst_chk M_st h_st bitRecOutW bitRecInW totSrcW totDstW totIn k_src k_dst k_chk_out k_chk_in
  have hArithSpec := Classical.choose_spec SimpleOmega94.compression_prep.2.2.2.1
  have hCarith : 1 ≤ C_arith := hArithSpec.1
  have hAdd := (hArithSpec.2 K).1
  have hLe := (hArithSpec.2 K).2.1
  have hCsp : 1 ≤ C_sp := (Classical.choose_spec SimpleOmega94.compression_stream_pack).1
  obtain ⟨N_dc, hDCT, hDCE, hDCSz⟩ := divCeilConstNet_exists (K := K) C_arith hAdd hLe B_pos w_chk hw
  obtain ⟨hPkOut_ex, hTgOut_ex⟩ := st_side_nets (K := K) cap_src D_out w_chk B_s_out B_e B_pos hw hBsOut hBpSrc
  obtain ⟨hPkIn_ex, hTgIn_ex⟩ := st_side_nets (K := K) cap_dst D_in w_chk B_s_in B_e B_pos hw hBsIn hBpDst
  let N_pkOut (i : Fin S_src) := Classical.choose (hPkOut_ex i)
  have hPkOut_spec (i : Fin S_src) := Classical.choose_spec (hPkOut_ex i)
  let N_tgOut (i : Fin S_src) := Classical.choose (hTgOut_ex i)
  have hTgOut_spec (i : Fin S_src) := Classical.choose_spec (hTgOut_ex i)
  let N_pkIn (j : Fin S_dst) := Classical.choose (hPkIn_ex j)
  have hPkIn_spec (j : Fin S_dst) := Classical.choose_spec (hPkIn_ex j)
  let N_tgIn (j : Fin S_dst) := Classical.choose (hTgIn_ex j)
  have hTgIn_spec (j : Fin S_dst) := Classical.choose_spec (hTgIn_ex j)
  let w := B_e + 2 * B_pos + w_chk
  let bijFun : (Fin ((N_src_chk + N_dst_chk) * (w + 1)) → Bool) → K := fun input =>
    let act_out (i : Fin N_src_chk) : Bool :=
      input ⟨i.1 * (w + 1), by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : i.1 + 1 ≤ N_src_chk + N_dst_chk)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let pay_out (i : Fin N_src_chk) (b : Fin w) : Bool :=
      input ⟨i.1 * (w + 1) + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : i.1 + 1 ≤ N_src_chk + N_dst_chk)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let act_in (j : Fin N_dst_chk) : Bool :=
      input ⟨(N_src_chk + j.1) * (w + 1), by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + j.1 + 1 ≤ N_src_chk + N_dst_chk)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let pay_in (j : Fin N_dst_chk) (b : Fin w) : Bool :=
      input ⟨(N_src_chk + j.1) * (w + 1) + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right (w + 1) (by omega : N_src_chk + j.1 + 1 ≤ N_src_chk + N_dst_chk)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    if ∃ e : { i : Fin N_src_chk // act_out i = true } ≃ { j : Fin N_dst_chk // act_in j = true },
        ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
  have hBijVol : (netVol K bijFun : ℝ) ≤ C_rt * (M_st : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ :=
    hBij N_src_chk N_dst_chk w hWide
  obtain ⟨N_bij, hBijT, hBijE, hBijSzEq⟩ := netVol_exists_optimal bijFun
  have hBijSz : (N_bij.size : ℝ) ≤ C_rt * (M_st : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ := by
    rw [hBijSzEq]; exact hBijVol
  let IntVar :=
    StSideVar cap_src D_out w_chk B_s_out B_e B_pos ⊕
    StSideVar cap_dst D_in w_chk B_s_in B_e B_pos
  let Mod :=
    (Fin S_src × Fin D_out) ⊕ Fin S_src ⊕ Fin S_src ⊕
    (Fin S_dst × Fin D_in) ⊕ Fin S_dst ⊕ Fin S_dst ⊕ Unit
  let chkRecOutW := 1 + B_s_out + B_pos + w_chk
  let chkRecInW := 1 + B_s_in + B_pos + w_chk
  let runW := B_pos + (B_e + B_pos)
  let bufW := 1 + (B_e + B_pos) + B_pos
  let arity : Mod → ℕ
    | Sum.inl _ => 2 * B_pos
    | Sum.inr (Sum.inl i) => D_out * B_pos + cap_src i * bitRecOutW + K_out i * chkRecOutW
    | Sum.inr (Sum.inr (Sum.inl i)) => D_out * runW + K_out i * bufW
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2 * B_pos
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =>
        D_in * B_pos + cap_dst j * bitRecInW + K_in j * chkRecInW
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => D_in * runW + K_in j * bufW
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => (N_src_chk + N_dst_chk) * (w + 1)
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl _ => N_dc
    | Sum.inr (Sum.inl i) => N_pkOut i
    | Sum.inr (Sum.inr (Sum.inl i)) => N_tgOut i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => N_dc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => N_pkIn j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => N_tgIn j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => N_bij
  let liftSrc : StSideVar cap_src D_out w_chk B_s_out B_e B_pos ⊕ Fin totSrcW → IntVar ⊕ Fin totIn :=
    Sum.map Sum.inl (fun p => ⟨p.1, by dsimp only [totIn]; omega⟩)
  let liftDst : StSideVar cap_dst D_in w_chk B_s_in B_e B_pos ⊕ Fin totDstW → IntVar ⊕ Fin totIn :=
    Sum.map Sum.inr (fun p => ⟨totSrcW + p.1, by dsimp only [totIn]; omega⟩)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin totIn
    | Sum.inl (i, d) => fun q =>
        if hq : q.1 < B_pos then
          Sum.inr ⟨stSlotOff cap_src D_out B_s_out B_e B_pos i + d.1 * (B_e + B_pos) + B_e + q.1, by
            have ho := stSlotOff_add_le cap_src D_out B_s_out B_e B_pos i
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrcW, stSlotW] at ho ⊢; omega⟩
        else
          Sum.inl (Sum.inl (.vNumChk i d ⟨q.1 - B_pos, by have := q.2; dsimp only [arity] at this; omega⟩))
    | Sum.inr (Sum.inl i) => fun p => liftSrc (stPackWire cap_src D_out w_chk B_s_out B_e B_pos i p)
    | Sum.inr (Sum.inr (Sum.inl i)) => fun p => liftSrc (stTagWire cap_src D_out w_chk B_s_out B_e B_pos i p)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d)))) => fun q =>
        if hq : q.1 < B_pos then
          Sum.inr ⟨totSrcW + stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + B_e + q.1, by
            have ho := stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j
            have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDstW, stSlotW] at ho ⊢; omega⟩
        else
          Sum.inl (Sum.inr (.vNumChk j d ⟨q.1 - B_pos, by have := q.2; dsimp only [arity] at this; omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => fun p =>
        liftDst (stPackWire cap_dst D_in w_chk B_s_in B_e B_pos j p)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => fun p =>
        liftDst (stTagWire cap_dst D_in w_chk B_s_in B_e B_pos j p)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =>
        stBijWire cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨i, d⟩ | i | i | ⟨j, d⟩ | j | j | ⟨⟩
    · exact hDCT
    · exact (hPkOut_spec i).1
    · exact (hTgOut_spec i).1
    · exact hDCT
    · exact (hPkIn_spec j).1
    · exact (hTgIn_spec j).1
    · exact hBijT
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x edgeIdOut lenOut actBitOut strBitOut offBitOut valBitOut
      edgeIdIn lenIn actBitIn strBitIn offBitIn valBitIn prefOut totLenOut prefIn totLenIn hSrcDist
    rw [hE x]
    let xSrc (p : Fin totSrcW) : Bool := x ⟨p.1, by dsimp only [totIn]; omega⟩
    let xDst (p : Fin totDstW) : Bool := x ⟨totSrcW + p.1, by dsimp only [totIn]; omega⟩
    have hLiftSrc : ∀ (assign : IntVar → Bool) u,
        Sum.elim assign x (liftSrc u) = Sum.elim (fun v => assign (Sum.inl v)) xSrc u := by
      intro assign u; cases u <;> rfl
    have hLiftDst : ∀ (assign : IntVar → Bool) u,
        Sum.elim assign x (liftDst u) = Sum.elim (fun v => assign (Sum.inr v)) xDst u := by
      intro assign u; cases u <;> rfl
    have hite1 : ∀ (Q : Prop) [Decidable Q], ((if Q then (1 : K) else 0) = 1) ↔ Q := fun Q _ => by
      by_cases hQ : Q <;> simp [hQ]
    let srcBufsOk : Prop :=
      ∀ i : Fin S_src,
        totLenOut i ≤ cap_src i ∧
        ∀ pos : Fin (cap_src i),
          if pos.1 < totLenOut i then
            actBitOut i pos = true ∧
            ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
              strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
          else
            actBitOut i pos = false ∧ strBitOut i pos = 0 ∧
            offBitOut i pos = 0 ∧ valBitOut i pos = false
    let dstBufsOk : Prop :=
      ∀ j : Fin S_dst,
        totLenIn j ≤ cap_dst j ∧
        ∀ pos : Fin (cap_dst j),
          if pos.1 < totLenIn j then
            actBitIn j pos = true ∧
            ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
              strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
          else
            actBitIn j pos = false ∧ strBitIn j pos = 0 ∧
            offBitIn j pos = 0 ∧ valBitIn j pos = false
    let chanOk : Prop :=
      (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
        edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
      (∀ i d, 0 < lenOut i d →
        ∃ j d', 0 < lenIn j d' ∧
          edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
          ∀ q : ℕ, q < lenOut i d →
            ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
              valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
      (∀ j d', 0 < lenIn j d' →
        ∃ i d, 0 < lenOut i d ∧
          edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
    let goodSrc := stMkGoodSide cap_src D_out w_chk B_s_out B_e B_pos xSrc
    let goodDst := stMkGoodSide cap_dst D_in w_chk B_s_in B_e B_pos xDst
    let good : IntVar → Bool := Sum.elim goodSrc goodDst
    -- Align `xDst` slot views with `edgeIdIn / lenIn / actBitIn / strBitIn / offBitIn / valBitIn`
    have hEidDst : ∀ (j : Fin S_dst) (d : Fin D_in),
        (bitsToNat fun b : Fin B_e =>
          xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + b.1,
            lt_of_lt_of_le (by
              have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW]; omega)
              (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩) = edgeIdIn j d :=
      fun j d => congrArg bitsToNat (funext fun b => congrArg x (Fin.ext (by dsimp only [stSlotOff]; omega)))
    have hLenDst : ∀ (j : Fin S_dst) (d : Fin D_in),
        (bitsToNat fun b : Fin B_pos =>
          xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + d.1 * (B_e + B_pos) + B_e + b.1,
            lt_of_lt_of_le (by
              have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW]; omega)
              (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩) = lenIn j d :=
      fun j d => congrArg bitsToNat (funext fun b => congrArg x (Fin.ext (by dsimp only [stSlotOff]; omega)))
    have hAbDst : ∀ (j : Fin S_dst) (pos : Fin (cap_dst j)),
        xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW,
          lt_of_lt_of_le (by
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at h1 ⊢; omega)
            (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩ = actBitIn j pos :=
      fun j pos => congrArg x (Fin.ext (by dsimp only [stSlotOff, bitRecInW]; omega))
    have hSbDst : ∀ (j : Fin S_dst) (pos : Fin (cap_dst j)),
        (bitsToNat fun b : Fin B_s_in =>
          xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1,
            lt_of_lt_of_le (by
              have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at h1 ⊢; omega)
              (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩) = strBitIn j pos :=
      fun j pos => congrArg bitsToNat (funext fun b => congrArg x (Fin.ext (by dsimp only [stSlotOff, bitRecInW]; omega)))
    have hObDst : ∀ (j : Fin S_dst) (pos : Fin (cap_dst j)),
        (bitsToNat fun b : Fin B_pos =>
          xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1,
            lt_of_lt_of_le (by
              have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at h1 ⊢; omega)
              (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩) = offBitIn j pos :=
      fun j pos => congrArg bitsToNat (funext fun b => congrArg x (Fin.ext (by dsimp only [stSlotOff, bitRecInW]; omega)))
    have hVbDst : ∀ (j : Fin S_dst) (pos : Fin (cap_dst j)),
        xDst ⟨stSlotOff cap_dst D_in B_s_in B_e B_pos j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos,
          lt_of_lt_of_le (by
            have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [stSlotW, bitRecInW] at h1 ⊢; omega)
            (stSlotOff_add_le cap_dst D_in B_s_in B_e B_pos j)⟩ = valBitIn j pos :=
      fun j pos => congrArg x (Fin.ext (by dsimp only [stSlotOff, bitRecInW]; omega))
    have h01 : ∀ (assign : IntVar → Bool) (m : Mod),
        (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
        (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun assign m => by
      rcases m with ⟨i, d⟩ | i | i | ⟨j, d⟩ | j | j | ⟨⟩
      · change N_dc.eval _ = 0 ∨ _; rw [hDCE]; split_ifs <;> simp
      · change (N_pkOut i).eval _ = 0 ∨ _; rw [(hPkOut_spec i).2.1]; dsimp only; split_ifs <;> simp
      · change (N_tgOut i).eval _ = 0 ∨ _; rw [(hTgOut_spec i).2.1]; dsimp only; split_ifs <;> simp
      · change N_dc.eval _ = 0 ∨ _; rw [hDCE]; split_ifs <;> simp
      · change (N_pkIn j).eval _ = 0 ∨ _; rw [(hPkIn_spec j).2.1]; dsimp only; split_ifs <;> simp
      · change (N_tgIn j).eval _ = 0 ∨ _; rw [(hTgIn_spec j).2.1]; dsimp only; split_ifs <;> simp
      · change N_bij.eval _ = 0 ∨ _; rw [hBijE]; dsimp only [bijFun]; split_ifs <;> simp
    have hNonBijIff : ∀ assign : IntVar → Bool,
        ((∀ i d, (net (Sum.inl (i, d))).eval (fun p => Sum.elim assign x (wire (Sum.inl (i, d)) p)) = 1) ∧
         (∀ i, (net (Sum.inr (Sum.inl i))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p)) = 1) ∧
         (∀ i, (net (Sum.inr (Sum.inr (Sum.inl i)))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl i))) p)) = 1) ∧
         (∀ j d, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d)))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d))))) p)) = 1) ∧
         (∀ j, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) p)) = 1) ∧
         (∀ j, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) p)) = 1)) ↔
        (assign = good ∧ srcBufsOk ∧ dstBufsOk) := by
      intro assign
      let aSrc := fun v => assign (Sum.inl v)
      let aDst := fun v => assign (Sum.inr v)
      have hSrcDC : (∀ i d, (net (Sum.inl (i, d))).eval (fun p => Sum.elim assign x (wire (Sum.inl (i, d)) p)) = 1) ↔
          (∀ (i : Fin S_src) (d : Fin D_out),
            let q := bitsToNat (fun b : Fin B_pos => aSrc (.vNumChk i d b))
            q * w_chk < 2 ^ B_pos ∧ lenOut i d ≤ q * w_chk ∧ q * w_chk < lenOut i d + w_chk) := by
        refine forall₂_congr fun i d => ?_
        change N_dc.eval _ = 1 ↔ _; rw [hDCE, hite1]
        have hL : bitsToNat (fun b : Fin B_pos => Sum.elim assign x (wire (Sum.inl (i, d)) ⟨b.1, by dsimp only [arity]; omega⟩)) = lenOut i d := by
          congr 1; funext b; dsimp only [wire]; simp [b.2]
        have hQ : bitsToNat (fun b : Fin B_pos => Sum.elim assign x (wire (Sum.inl (i, d)) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
            bitsToNat (fun b : Fin B_pos => aSrc (.vNumChk i d b)) := by
          congr 1; funext b; dsimp only [wire]
          have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, aSrc]
        dsimp only; rw [hL, hQ]
      have hDstDC : (∀ j d, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d)))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d))))) p)) = 1) ↔
          (∀ (j : Fin S_dst) (d : Fin D_in),
            let q := bitsToNat (fun b : Fin B_pos => aDst (.vNumChk j d b))
            q * w_chk < 2 ^ B_pos ∧ lenIn j d ≤ q * w_chk ∧ q * w_chk < lenIn j d + w_chk) := by
        refine forall₂_congr fun j d => ?_
        change N_dc.eval _ = 1 ↔ _; rw [hDCE, hite1]
        have hL : bitsToNat (fun b : Fin B_pos => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d))))) ⟨b.1, by dsimp only [arity]; omega⟩)) = lenIn j d := by
          congr 1; funext b; dsimp only [wire]; simp [b.2]
        have hQ : bitsToNat (fun b : Fin B_pos => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d))))) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
            bitsToNat (fun b : Fin B_pos => aDst (.vNumChk j d b)) := by
          congr 1; funext b; dsimp only [wire]
          have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, aDst]
        dsimp only; rw [hL, hQ]
      obtain ⟨hSrcPK0, hSrcTG0⟩ := st_side_pack_tag_iff cap_src D_out w_chk B_s_out B_e B_pos
        N_pkOut (fun i => (hPkOut_spec i).2.1) N_tgOut (fun i => (hTgOut_spec i).2.1) xSrc aSrc
      obtain ⟨hDstPK0, hDstTG0⟩ := st_side_pack_tag_iff cap_dst D_in w_chk B_s_in B_e B_pos
        N_pkIn (fun j => (hPkIn_spec j).2.1) N_tgIn (fun j => (hTgIn_spec j).2.1) xDst aDst
      have hSrcAll := st_side_mod_iff cap_src D_out w_chk B_s_out B_e B_pos hw hBsOut hBpSrc xSrc aSrc
      have hDstAll := st_side_mod_iff cap_dst D_in w_chk B_s_in B_e B_pos hw hBsIn hBpDst xDst aDst
      have hSrcPK : (∀ i, (net (Sum.inr (Sum.inl i))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p)) = 1) ↔
          (∀ i, (N_pkOut i).eval (fun p => Sum.elim aSrc xSrc (stPackWire cap_src D_out w_chk B_s_out B_e B_pos i p)) = 1) :=
        forall_congr' fun i => by
          have : (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p)) =
              (fun p => Sum.elim aSrc xSrc (stPackWire cap_src D_out w_chk B_s_out B_e B_pos i p)) :=
            funext fun p => hLiftSrc assign _
          change (N_pkOut i).eval _ = 1 ↔ _; rw [this]
      have hSrcTG : (∀ i, (net (Sum.inr (Sum.inr (Sum.inl i)))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl i))) p)) = 1) ↔
          (∀ i, (N_tgOut i).eval (fun p => Sum.elim aSrc xSrc (stTagWire cap_src D_out w_chk B_s_out B_e B_pos i p)) = 1) :=
        forall_congr' fun i => by
          have : (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl i))) p)) =
              (fun p => Sum.elim aSrc xSrc (stTagWire cap_src D_out w_chk B_s_out B_e B_pos i p)) :=
            funext fun p => hLiftSrc assign _
          change (N_tgOut i).eval _ = 1 ↔ _; rw [this]
      have hDstPK : (∀ j, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) p)) = 1) ↔
          (∀ j, (N_pkIn j).eval (fun p => Sum.elim aDst xDst (stPackWire cap_dst D_in w_chk B_s_in B_e B_pos j p)) = 1) :=
        forall_congr' fun j => by
          have : (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) p)) =
              (fun p => Sum.elim aDst xDst (stPackWire cap_dst D_in w_chk B_s_in B_e B_pos j p)) :=
            funext fun p => hLiftDst assign _
          change (N_pkIn j).eval _ = 1 ↔ _; rw [this]
      have hDstTG : (∀ j, (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) p)) = 1) ↔
          (∀ j, (N_tgIn j).eval (fun p => Sum.elim aDst xDst (stTagWire cap_dst D_in w_chk B_s_in B_e B_pos j p)) = 1) :=
        forall_congr' fun j => by
          have : (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) p)) =
              (fun p => Sum.elim aDst xDst (stTagWire cap_dst D_in w_chk B_s_in B_e B_pos j p)) :=
            funext fun p => hLiftDst assign _
          change (N_tgIn j).eval _ = 1 ↔ _; rw [this]
      rw [hSrcDC, hSrcPK, hSrcTG, hDstDC, hDstPK, hDstTG, hSrcPK0, hSrcTG0, hDstPK0, hDstTG0]
      dsimp only [bitRecInW] at hAbDst hSbDst hObDst hVbDst
      simp only [hEidDst, hLenDst, hAbDst, hSbDst, hObDst, hVbDst] at hDstAll ⊢
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hs := hSrcAll.mp ⟨h1, h2, h3⟩
        have hd := hDstAll.mp ⟨h4, h5, h6⟩
        have hAss : assign = good := by
          funext v; rcases v with v | v
          · exact congrFun hs.1 v
          · exact congrFun hd.1 v
        exact ⟨hAss, hs.2, hd.2⟩
      · rintro ⟨rfl, hsB, hdB⟩
        have hs := hSrcAll.mpr ⟨rfl, hsB⟩
        have hd := hDstAll.mpr ⟨rfl, hdB⟩
        exact ⟨hs.1, hs.2.1, hs.2.2, hd.1, hd.2.1, hd.2.2⟩
    have hBijIff : srcBufsOk → dstBufsOk →
        (N_bij.eval (fun p => Sum.elim good x (stBijWire cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos p)) = 1 ↔
         chanOk) := by
      intro hS hD
      have h0 := st_bij_iff cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos
        hw hBsOut hBsIn hBpSrc hBpDst N_bij (fun input => congrFun hBijE input) x
      dsimp only [xDst, totSrcW, bitRecInW] at hEidDst hLenDst hAbDst hSbDst hObDst hVbDst
      refine (h0 hSrcDist hS ?_).trans ?_
      · intro j; obtain ⟨h1, h2⟩ := hD j
        refine ⟨by simp only [hLenDst]; exact h1, fun pos => ?_⟩
        have hp := h2 pos
        simp only [hLenDst]
        split_ifs at hp ⊢ with hlt
        · exact ⟨(hAbDst j pos).trans hp.1, by
            obtain ⟨d, hda, hdb, hds, hdo⟩ := hp.2
            exact ⟨d, hda, hdb, (hSbDst j pos).trans hds, (hObDst j pos).trans hdo⟩⟩
        · exact ⟨(hAbDst j pos).trans hp.1, (hSbDst j pos).trans hp.2.1,
            (hObDst j pos).trans hp.2.2.1, (hVbDst j pos).trans hp.2.2.2⟩
      · dsimp only [chanOk, prefIn, prefOut]
        refine and_congr ?_ (and_congr ?_ ?_)
        · simp only [hEidDst, hLenDst]
        · refine forall₂_congr fun i d => imp_congr_right fun _ => exists₂_congr fun j d' => ?_
          simp only [hEidDst, hLenDst]
          refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            forall₂_congr fun q _ => exists₂_congr fun h1 h2 => ?_
          have hv := hVbDst j ⟨∑ d'' ∈ Finset.univ.filter (fun d'' : Fin D_in => d''.1 < d'.1), lenIn j d'' + q, h1⟩
          rw [hv]
        · simp only [hEidDst, hLenDst]; rfl
    -- Sum over `assign : IntVar → Bool`
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if srcBufsOk ∧ dstBufsOk ∧ chanOk then 1 else 0
        else 0 := fun assign => by
      rw [prod_eq_ite_of_zero_or_one _ (h01 assign)]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ srcBufsOk ∧ dstBufsOk ∧ chanOk) := by
        constructor
        · intro hall
          have hNB : assign = good ∧ srcBufsOk ∧ dstBufsOk := (hNonBijIff assign).mp
            ⟨fun i d => hall (Sum.inl (i, d)),
             fun i => hall (Sum.inr (Sum.inl i)),
             fun i => hall (Sum.inr (Sum.inr (Sum.inl i))),
             fun j d => hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d))))),
             fun j => hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))),
             fun j => hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))⟩
          obtain ⟨rfl, hSB, hDB⟩ := hNB
          have hB := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
          exact ⟨rfl, hSB, hDB, (hBijIff hSB hDB).mp hB⟩
        · rintro ⟨rfl, hSB, hDB, hCh⟩ m
          have hNB := (hNonBijIff good).mpr ⟨rfl, hSB, hDB⟩
          rcases m with ⟨i, d⟩ | i | i | ⟨j, d⟩ | j | j | ⟨⟩
          · exact hNB.1 i d
          · exact hNB.2.1 i
          · exact hNB.2.2.1 i
          · exact hNB.2.2.2.1 j d
          · exact hNB.2.2.2.2.1 j
          · exact hNB.2.2.2.2.2 j
          · exact (hBijIff hSB hDB).mpr hCh
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : srcBufsOk ∧ dstBufsOk ∧ chanOk
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · -- Size bound
    have hModSum : (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + totIn ≤
        (∑ i : Fin S_src, (D_out * (3 * N_dc.size) + 3 * (N_pkOut i).size + 3 * (N_tgOut i).size +
          D_out * B_pos + K_out i * (2 + B_s_out + B_e + 3 * B_pos + w_chk))) +
        (∑ j : Fin S_dst, (D_in * (3 * N_dc.size) + 3 * (N_pkIn j).size + 3 * (N_tgIn j).size +
          D_in * B_pos + K_in j * (2 + B_s_in + B_e + 3 * B_pos + w_chk))) +
        3 * N_bij.size + totIn := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have s1 : (∑ p : Fin S_src × Fin D_out, 3 * (net (Sum.inl p)).size) =
          ∑ _i : Fin S_src, D_out * (3 * N_dc.size) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ d : Fin D_out, 3 * (net (Sum.inl (i, d))).size = 3 * N_dc.size := fun _ => rfl
        simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have s2 : (∑ i : Fin S_src, 3 * (net (Sum.inr (Sum.inl i))).size) =
          ∑ i : Fin S_src, 3 * (N_pkOut i).size := rfl
      have s3 : (∑ i : Fin S_src, 3 * (net (Sum.inr (Sum.inr (Sum.inl i)))).size) =
          ∑ i : Fin S_src, 3 * (N_tgOut i).size := rfl
      have s4 : (∑ p : Fin S_dst × Fin D_in, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))).size) =
          ∑ _j : Fin S_dst, D_in * (3 * N_dc.size) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ∀ d : Fin D_in,
            3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, d)))))).size = 3 * N_dc.size := fun _ => rfl
        simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have s5 : (∑ j : Fin S_dst, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))).size) =
          ∑ j : Fin S_dst, 3 * (N_pkIn j).size := rfl
      have s6 : (∑ j : Fin S_dst, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))).size) =
          ∑ j : Fin S_dst, 3 * (N_tgIn j).size := rfl
      have s7 : (∑ u : Unit, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))))).size) =
          3 * N_bij.size := by rw [Fintype.sum_unique]
      have hcard : Fintype.card IntVar =
          (∑ i : Fin S_src, (D_out * B_pos + K_out i * (2 + B_s_out + B_e + 3 * B_pos + w_chk))) +
          (∑ j : Fin S_dst, (D_in * B_pos + K_in j * (2 + B_s_in + B_e + 3 * B_pos + w_chk))) := by
        dsimp only [IntVar, K_out, K_in]
        rw [Fintype.card_sum, card_stSideVar, card_stSideVar]
      rw [s1, s2, s3, s4, s5, s6, s7, hcard]
      have hCombSrc :
          (∑ _i : Fin S_src, D_out * (3 * N_dc.size)) +
          (∑ i : Fin S_src, 3 * (N_pkOut i).size) +
          (∑ i : Fin S_src, 3 * (N_tgOut i).size) +
          (∑ i : Fin S_src, (D_out * B_pos + K_out i * (2 + B_s_out + B_e + 3 * B_pos + w_chk))) =
          ∑ i : Fin S_src, (D_out * (3 * N_dc.size) + 3 * (N_pkOut i).size + 3 * (N_tgOut i).size +
            D_out * B_pos + K_out i * (2 + B_s_out + B_e + 3 * B_pos + w_chk)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by omega
      have hCombDst :
          (∑ _j : Fin S_dst, D_in * (3 * N_dc.size)) +
          (∑ j : Fin S_dst, 3 * (N_pkIn j).size) +
          (∑ j : Fin S_dst, 3 * (N_tgIn j).size) +
          (∑ j : Fin S_dst, (D_in * B_pos + K_in j * (2 + B_s_in + B_e + 3 * B_pos + w_chk))) =
          ∑ j : Fin S_dst, (D_in * (3 * N_dc.size) + 3 * (N_pkIn j).size + 3 * (N_tgIn j).size +
            D_in * B_pos + K_in j * (2 + B_s_in + B_e + 3 * B_pos + w_chk)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by omega
      omega
    exact st_size_arith C_arith C_sp C_rt S_src S_dst cap_src cap_dst
      D_out D_in w_chk B_s_out B_s_in B_e B_pos hw hCsp hCarith hCrt
      N_dc.size (fun i => (N_pkOut i).size) (fun i => (N_tgOut i).size)
      (fun j => (N_pkIn j).size) (fun j => (N_tgIn j).size)
      N_bij.size N.size M_st h_st ζ hζ
      hDCSz (fun i => (hPkOut_spec i).2.2) (fun i => (hTgOut_spec i).2.2)
      (fun j => (hPkIn_spec j).2.2) (fun j => (hTgIn_spec j).2.2)
      hBijSz (le_trans hS hModSum)


end SimpleOmega94.Step2SharpTransport

open SimpleOmega94

theorem solution :
    ∃ C_tr : ℕ, 1 ≤ C_tr ∧
      ∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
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
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
          1 ≤ w_chk →
          D_out ≤ 2 ^ B_s_out → D_in ≤ 2 ^ B_s_in →
          (∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos) →
          (∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos) →
          let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
          let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
          let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
          let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1 →
          let bitRecOutW : ℕ := 1 + B_s_out + B_pos + 1
          let bitRecInW : ℕ := 1 + B_s_in + B_pos + 1
          let srcSlotW (i : Fin S_src) : ℕ := D_out * (B_e + B_pos) + cap_src i * bitRecOutW
          let dstSlotW (j : Fin S_dst) : ℕ := D_in * (B_e + B_pos) + cap_dst j * bitRecInW
          let srcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i'
          let dstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j'
          let totSrcW : ℕ := ∑ i : Fin S_src, srcSlotW i
          let totDstW : ℕ := ∑ j : Fin S_dst, dstSlotW j
          let totIn : ℕ := totSrcW + totDstW
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
          let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hSrcOff : ∀ i : Fin S_src, srcOff i + srcSlotW i ≤ totSrcW := fun i => by
                have hsplit : totSrcW =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i') := by
                  dsimp only [totSrcW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : srcSlotW i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
                dsimp only [srcOff]; omega
              let hDstOff : ∀ j : Fin S_dst, dstOff j + dstSlotW j ≤ totDstW := fun j => by
                have hsplit : totDstW =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j') := by
                  dsimp only [totDstW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : dstSlotW j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
                dsimp only [dstOff]; omega
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let actBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let strBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_s_out =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let offBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let valBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let actBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let strBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_s_in =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let offBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let valBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
              N.eval x =
                if (∀ i : Fin S_src,
                      totLenOut i ≤ cap_src i ∧
                      ∀ pos : Fin (cap_src i),
                        if pos.1 < totLenOut i then
                          actBitOut i pos = true ∧
                          ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                            strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
                        else
                          actBitOut i pos = false ∧ strBitOut i pos = 0 ∧
                          offBitOut i pos = 0 ∧ valBitOut i pos = false) ∧
                   (∀ j : Fin S_dst,
                      totLenIn j ≤ cap_dst j ∧
                      ∀ pos : Fin (cap_dst j),
                        if pos.1 < totLenIn j then
                          actBitIn j pos = true ∧
                          ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                            strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
                        else
                          actBitIn j pos = false ∧ strBitIn j pos = 0 ∧
                          offBitIn j pos = 0 ∧ valBitIn j pos = false) ∧
                   (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                      edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                   (∀ i d, 0 < lenOut i d →
                      ∃ j d', 0 < lenIn j d' ∧
                        edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
                        ∀ q : ℕ, q < lenOut i d →
                          ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                            valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
                   (∀ j d', 0 < lenIn j d' →
                      ∃ i d, 0 < lenOut i d ∧
                        edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_tr : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
                     2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
                     2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  let C_arith : ℕ := Classical.choose SimpleOmega94.compression_prep.2.2.2.1
  let C_sp : ℕ := Classical.choose SimpleOmega94.compression_stream_pack
  refine ⟨50 * C_arith + 12 * C_sp + 500, by omega, ?_⟩
  intro K _ a C_rt ζ _ hCrt hζ hBij S_src S_dst cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos
    hw hBsOut hBsIn hBpSrc hBpDst K_out K_in N_src_chk N_dst_chk M_st h_st hWide
    bitRecOutW bitRecInW srcSlotW dstSlotW srcOff dstOff totSrcW totDstW totIn k_src k_dst k_chk_out k_chk_in
  have hBij' : ∀ (N_src N_dst w : ℕ),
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
        if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
      (netVol K activeBijFun : ℝ) ≤
        C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ := fun N_src N_dst w hW => by
    have h := hBij N_src N_dst w hW
    refine le_trans (le_of_eq ?_) h
    congr 2; funext input; dsimp only; split_ifs <;> rfl
  exact Step2SharpTransport.dyadicStreamTransport_exists (K := K) a C_rt ζ hCrt hζ hBij'
    S_src S_dst cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos
    hw hBsOut hBsIn hBpSrc hBpDst hWide
