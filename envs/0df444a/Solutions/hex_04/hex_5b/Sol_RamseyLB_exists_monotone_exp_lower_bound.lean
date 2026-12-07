-- Prove2me | solution 1 for RamseyLB.exists_monotone_exp_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T16:10:24.884325+00:00
-- url     : https://prove2.me/submissions/5c39c520-b631-46ba-b323-b904661e4637

import Mathlib
import Definitions.hex_24.hex_08.Def_ramsey_lb_core

set_option autoImplicit false

namespace RamseyLBMonoLowerBound

open NaturalProofs

/-- A normalized wire for a circuit of size at most `s`: only gate indices `< s` appear. -/
private inductive NormWire (n s : ℕ) where
  | input (a : Fin n)
  | const (b : Bool)
  | gate (i : Fin s)
  deriving DecidableEq

private def NormWire.toWire {n s : ℕ} : NormWire n s → Wire (Fin n)
  | .input a => .input a
  | .const b => .const b
  | .gate i => .gate i.val

private def normWire {n : ℕ} (s : ℕ) : Wire (Fin n) → NormWire n s
  | .input a => .input a
  | .const b => .const b
  | .gate i => if h : i < s then .gate ⟨i, h⟩ else .const false

private theorem eval_normWire {n : ℕ} (s : ℕ) (x : Fin n → Bool) (vals : List Bool)
    (hlen : vals.length ≤ s) (w : Wire (Fin n)) :
    (normWire s w).toWire.eval x vals = w.eval x vals := by
  cases w with
  | input a => rfl
  | const b => rfl
  | gate i =>
      dsimp only [normWire]
      split_ifs with h
      · rfl
      · have hge : vals.length ≤ i := le_trans hlen (Nat.le_of_not_lt h)
        simp [NormWire.toWire, Wire.eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hge]

/-- A normalized monotone gate for a circuit of size at most `s`. -/
private inductive NormMonoGate (n s : ℕ) where
  | and (w₁ w₂ : NormWire n s)
  | or (w₁ w₂ : NormWire n s)
  deriving DecidableEq

private def NormMonoGate.toGate {n s : ℕ} : NormMonoGate n s → Gate (Fin n)
  | .and w₁ w₂ => .and w₁.toWire w₂.toWire
  | .or w₁ w₂ => .or w₁.toWire w₂.toWire

private def normGate {n : ℕ} (s : ℕ) : Gate (Fin n) → NormMonoGate n s
  | .and w₁ w₂ => .and (normWire s w₁) (normWire s w₂)
  | .or w₁ w₂ => .or (normWire s w₁) (normWire s w₂)
  | .not _ => .and (.const false) (.const false)

private theorem eval_normGate {n : ℕ} (s : ℕ) (x : Fin n → Bool) (vals : List Bool)
    (hlen : vals.length ≤ s) {g : Gate (Fin n)} (hg : RamseyLB.IsMonoGate g) :
    (normGate s g).toGate.eval x vals = g.eval x vals := by
  cases g with
  | not _ => exact False.elim hg
  | and w₁ w₂ =>
      simp only [normGate, NormMonoGate.toGate, Gate.eval,
        eval_normWire s x vals hlen w₁, eval_normWire s x vals hlen w₂]
  | or w₁ w₂ =>
      simp only [normGate, NormMonoGate.toGate, Gate.eval,
        eval_normWire s x vals hlen w₁, eval_normWire s x vals hlen w₂]

/-- A normalized monotone circuit of fixed gate count `s`. -/
private structure NormMonoCircuit (n s : ℕ) where
  gates : Fin s → NormMonoGate n s
  output : NormWire n s
  deriving DecidableEq

private def NormMonoCircuit.toCircuit {n s : ℕ} (C : NormMonoCircuit n s) : Circuit (Fin n) :=
  ⟨(List.ofFn C.gates).map NormMonoGate.toGate, C.output.toWire⟩

private theorem evalGates_foldl_eq {n : ℕ} (s : ℕ) (x : Fin n → Bool) :
    ∀ (gs : List (Gate (Fin n))) (acc : List Bool),
      acc.length + gs.length ≤ s →
      (∀ g ∈ gs, RamseyLB.IsMonoGate g) →
      (gs.map (fun g => (normGate s g).toGate)).foldl (fun vals g => vals ++ [g.eval x vals]) acc =
      gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc
  | [], acc, _, _ => rfl
  | g :: gs, acc, hlen, hmono => by
      simp only [List.map_cons, List.foldl_cons]
      have hacc : acc.length ≤ s := by simp at hlen; omega
      have hg : RamseyLB.IsMonoGate g := hmono g (by simp)
      rw [eval_normGate s x acc hacc hg]
      apply evalGates_foldl_eq s x gs (acc ++ [g.eval x acc])
      · simp at hlen ⊢; omega
      · intro g' hg'; exact hmono g' (by simp [hg'])

private theorem evalGates_length {α : Type} (x : α → Bool) :
    ∀ (gs : List (Gate α)) (acc : List Bool),
      (gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons]
      rw [evalGates_length x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem exists_normMonoCircuit {n : ℕ} (C : Circuit (Fin n)) (hmono : RamseyLB.IsMonoCircuit C) :
    ∃ D : NormMonoCircuit n C.size, ∀ x, D.toCircuit.eval x = C.eval x := by
  let s := C.size
  let D : NormMonoCircuit n s :=
    ⟨fun i => normGate s (C.gates[i.val]'(i.isLt)), normWire s C.output⟩
  refine ⟨D, fun x => ?_⟩
  have hgates_eq : (List.ofFn D.gates).map NormMonoGate.toGate =
      C.gates.map (fun g => (normGate s g).toGate) := by
    apply List.ext_getElem
    · simp [D, s, Circuit.size]
    · intro i h1 h2
      simp [D]
      rfl
  have heval_gates : evalGates x ((List.ofFn D.gates).map NormMonoGate.toGate) =
      evalGates x C.gates := by
    rw [hgates_eq]
    exact evalGates_foldl_eq s x C.gates [] (by simp [s, Circuit.size]) hmono
  simp only [NormMonoCircuit.toCircuit, Circuit.eval, heval_gates]
  have hlen : (evalGates x C.gates).length ≤ s := by
    dsimp only [evalGates]
    rw [evalGates_length x C.gates []]
    simp [s, Circuit.size]
  exact eval_normWire s x (evalGates x C.gates) hlen C.output

/-! ### Cardinality bounds for normalized monotone circuits -/

private def normWireEquiv (n s : ℕ) : NormWire n s ≃ (Fin n ⊕ Bool) ⊕ Fin s where
  toFun
    | .input a => Sum.inl (Sum.inl a)
    | .const b => Sum.inl (Sum.inr b)
    | .gate i => Sum.inr i
  invFun
    | Sum.inl (Sum.inl a) => .input a
    | Sum.inl (Sum.inr b) => .const b
    | Sum.inr i => .gate i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

private instance instFintypeNormWire (n s : ℕ) : Fintype (NormWire n s) :=
  Fintype.ofEquiv _ (normWireEquiv n s).symm

private theorem card_normWire (n s : ℕ) : Fintype.card (NormWire n s) = n + 2 + s := by
  rw [Fintype.card_congr (normWireEquiv n s)]
  simp [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

private def normMonoGateEquiv (n s : ℕ) :
    NormMonoGate n s ≃ Bool × (NormWire n s × NormWire n s) where
  toFun
    | .and w₁ w₂ => (false, (w₁, w₂))
    | .or w₁ w₂ => (true, (w₁, w₂))
  invFun
    | (false, (w₁, w₂)) => .and w₁ w₂
    | (true, (w₁, w₂)) => .or w₁ w₂
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _, _⟩ <;> rfl

private instance instFintypeNormMonoGate (n s : ℕ) : Fintype (NormMonoGate n s) :=
  Fintype.ofEquiv _ (normMonoGateEquiv n s).symm

private theorem card_normMonoGate (n s : ℕ) :
    Fintype.card (NormMonoGate n s) = 2 * (n + 2 + s) ^ 2 := by
  rw [Fintype.card_congr (normMonoGateEquiv n s)]
  simp [Fintype.card_prod, Fintype.card_bool, card_normWire, sq]

private def normMonoCircuitEquiv (n s : ℕ) :
    NormMonoCircuit n s ≃ (Fin s → NormMonoGate n s) × NormWire n s where
  toFun C := (C.gates, C.output)
  invFun p := ⟨p.1, p.2⟩
  left_inv := by rintro ⟨_, _⟩; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private instance instFintypeNormMonoCircuit (n s : ℕ) : Fintype (NormMonoCircuit n s) :=
  Fintype.ofEquiv _ (normMonoCircuitEquiv n s).symm

private theorem card_normMonoCircuit (n s : ℕ) :
    Fintype.card (NormMonoCircuit n s) = (2 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s) := by
  rw [Fintype.card_congr (normMonoCircuitEquiv n s)]
  simp [Fintype.card_prod, Fintype.card_fin, card_normMonoGate, card_normWire]

/-! ### Middle-layer monotone functions -/

private def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private theorem weight_mono {n : ℕ} {x y : Fin n → Bool}
    (h : ∀ i, x i = true → y i = true) : weight x ≤ weight y :=
  Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi)

private theorem weight_lt_of_ne {n : ℕ} {x y : Fin n → Bool}
    (h : ∀ i, x i = true → y i = true) (hne : x ≠ y) : weight x < weight y := by
  have hsub : Finset.univ.filter (fun i => x i = true) ⊆
      Finset.univ.filter (fun i => y i = true) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi
  have hssub : Finset.univ.filter (fun i => x i = true) ⊂
      Finset.univ.filter (fun i => y i = true) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    apply hne
    funext i
    have hmem : (x i = true) ↔ (y i = true) := by
      have := Finset.ext_iff.mp heq i
      simpa [Finset.mem_filter] using this
    cases hx : x i <;> cases hy : y i <;> simp_all
  exact Finset.card_lt_card hssub

private def midLayer (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => weight x = n / 2)

private theorem card_midLayer (n : ℕ) : (midLayer n).card = n.choose (n / 2) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => by funext i; simp
      right_inv := fun S => by ext i; simp }
  have himg : (midLayer n).image e = Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      have hcard_eq : (e (e.symm S)).card = S.card := congrArg Finset.card (e.apply_symm_apply S)
      exact hcard_eq.trans hS
  rw [← Finset.card_image_of_injective (midLayer n) e.injective, himg,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def midFunc {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) : Bool :=
  if n / 2 < weight x then true
  else if weight x = n / 2 then decide (x ∈ S)
  else false

private theorem midFunc_mono {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∀ ⦃x y : Fin n → Bool⦄, (∀ i, x i = true → y i = true) →
      midFunc S x = true → midFunc S y = true := by
  intro x y hxy hx
  by_cases hEq : x = y
  · subst hEq; exact hx
  · have hlt : weight x < weight y := weight_lt_of_ne hxy hEq
    dsimp only [midFunc] at hx ⊢
    split_ifs at hx with h1 h2
    · have : n / 2 < weight y := lt_trans h1 hlt
      rw [if_pos this]
    · have : n / 2 < weight y := by omega
      rw [if_pos this]

private theorem midFunc_inj {n : ℕ} :
    Set.InjOn (midFunc (n := n)) ((midLayer n).powerset : Set (Finset (Fin n → Bool))) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  have h1 : S₁ ⊆ midLayer n := Finset.mem_powerset.mp hS₁
  have h2 : S₂ ⊆ midLayer n := Finset.mem_powerset.mp hS₂
  ext x
  by_cases hx : x ∈ midLayer n
  · have hw : weight x = n / 2 := (Finset.mem_filter.mp hx).2
    have hfx := congrFun hEq x
    simp only [midFunc, hw, lt_irrefl, ↓reduceIte, decide_eq_decide] at hfx
    exact hfx
  · constructor
    · intro h; exact absurd (h1 h) hx
    · intro h; exact absurd (h2 h) hx

/-! ### Elementary arithmetic inequality for `n ≥ 100` -/

private theorem two_pow_le_choose_mul (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  calc 2 ^ n
      = ∑ k ∈ Finset.range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _k ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum (fun k _ => Nat.choose_le_middle k n)
    _ = (n + 1) * n.choose (n / 2) := by simp

private theorem four_mul_le_two_pow : ∀ m : ℕ, 5 ≤ m → 4 * (m + 2) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      omega

private theorem count_bound (n : ℕ) (hn : 100 ≤ n) :
    let S := 2 ^ (n / 3)
    ∑ s ∈ Finset.range S, Fintype.card (NormMonoCircuit n s) < 2 ^ n.choose (n / 2) := by
  intro S
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have hlin : n + 2 ≤ S := by
    have hm : 5 ≤ n / 4 := by omega
    have h1 := four_mul_le_two_pow (n / 4) hm
    have h2 : n + 2 ≤ 4 * (n / 4 + 2) := by omega
    have h3 : 2 ^ (n / 4) ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h2 (le_trans h1 h3)
  have hterm : ∀ s ∈ Finset.range S,
      Fintype.card (NormMonoCircuit n s) ≤ (2 ^ n) ^ S := by
    intro s hs
    have hslt : s < S := Finset.mem_range.mp hs
    rw [card_normMonoCircuit]
    have hw : n + 2 + s ≤ 2 * S := by omega
    have hbase : 2 * (n + 2 + s) ^ 2 ≤ 2 ^ n := by
      have h1 : 2 * (n + 2 + s) ^ 2 ≤ 2 * (2 * S) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hw 2)
      have h2 : 2 * (2 * S) ^ 2 = 2 ^ (2 * (n / 3) + 3) := by
        dsimp only [S]
        calc 2 * (2 * 2 ^ (n / 3)) ^ 2
            = 2 * (4 * (2 ^ (n / 3)) ^ 2) := by ring
          _ = 2 ^ 3 * 2 ^ (2 * (n / 3)) := by rw [← pow_mul, mul_comm (n / 3) 2]; ring
          _ = 2 ^ (2 * (n / 3) + 3) := by rw [← pow_add, add_comm]
      have h3 : 2 ^ (2 * (n / 3) + 3) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    have hpow : (2 * (n + 2 + s) ^ 2) ^ s ≤ (2 ^ n) ^ (S - 1) := by
      calc (2 * (n + 2 + s) ^ 2) ^ s
          ≤ (2 ^ n) ^ s := Nat.pow_le_pow_left hbase s
        _ ≤ (2 ^ n) ^ (S - 1) := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)
    have hlast : n + 2 + s ≤ 2 ^ n := by
      have h1 : 2 * S = 2 ^ (n / 3 + 1) := by dsimp only [S]; rw [pow_succ, mul_comm]
      have h2 : 2 ^ (n / 3 + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans hw (le_trans (le_of_eq h1) h2)
    calc (2 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s)
        ≤ (2 ^ n) ^ (S - 1) * 2 ^ n := Nat.mul_le_mul hpow hlast
      _ = (2 ^ n) ^ S := by
          rw [← pow_succ]
          congr 1
          omega
  have hsum_le : ∑ s ∈ Finset.range S, Fintype.card (NormMonoCircuit n s) ≤
      2 ^ (n * (S + 1)) := by
    calc ∑ s ∈ Finset.range S, Fintype.card (NormMonoCircuit n s)
        ≤ ∑ _s ∈ Finset.range S, (2 ^ n) ^ S := Finset.sum_le_sum hterm
      _ = S * (2 ^ n) ^ S := by simp
      _ ≤ 2 ^ n * (2 ^ n) ^ S :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (2 ^ n) ^ (S + 1) := by rw [pow_succ, mul_comm]
      _ = 2 ^ (n * (S + 1)) := by rw [← pow_mul]
  have hexp : n * (S + 1) < n.choose (n / 2) := by
    have hq : n + 1 ≤ 2 ^ (n / 4) := by
      have h1 := four_mul_le_two_pow (n / 4) (by omega)
      omega
    have hprod : (n + 1) * (n * (S + 1)) < 2 ^ n := by
      have hS1 : S + 1 ≤ 2 ^ (n / 3 + 1) := by
        dsimp only [S]; rw [pow_succ]; omega
      have hmul1 : (n + 1) * n ≤ 2 ^ (n / 4) * 2 ^ (n / 4) :=
        Nat.mul_le_mul hq (le_trans (Nat.le_succ n) hq)
      have hmul2 : (n + 1) * (n * (S + 1)) ≤ 2 ^ (n / 4 + n / 4 + (n / 3 + 1)) := by
        calc (n + 1) * (n * (S + 1))
            = ((n + 1) * n) * (S + 1) := by ring
          _ ≤ (2 ^ (n / 4) * 2 ^ (n / 4)) * 2 ^ (n / 3 + 1) := Nat.mul_le_mul hmul1 hS1
          _ = 2 ^ (n / 4 + n / 4 + (n / 3 + 1)) := by rw [← pow_add, ← pow_add]
      have hlt : 2 ^ (n / 4 + n / 4 + (n / 3 + 1)) < 2 ^ n :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      exact lt_of_le_of_lt hmul2 hlt
    have hch := two_pow_le_choose_mul n
    nlinarith
  exact lt_of_le_of_lt hsum_le (Nat.pow_lt_pow_right (by omega) hexp)

theorem exists_monotone_exp_lower_bound (n : ℕ) (hn : 100 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      (∀ ⦃x y : Fin n → Bool⦄, (∀ i, x i = true → y i = true) → f x = true → f y = true) ∧
      ∀ (C : Circuit (Fin n)), RamseyLB.IsMonoCircuit C →
        (∀ x : Fin n → Bool, C.eval x = f x) → 2 ^ (n / 3) ≤ C.size := by
  classical
  let S := 2 ^ (n / 3)
  let monoFns : Finset ((Fin n → Bool) → Bool) := (midLayer n).powerset.image midFunc
  let smallFns : Finset ((Fin n → Bool) → Bool) :=
    (Finset.range S).biUnion (fun s =>
      (Finset.univ : Finset (NormMonoCircuit n s)).image (fun D => D.toCircuit.eval))
  have hmono_card : monoFns.card = 2 ^ n.choose (n / 2) := by
    rw [Finset.card_image_of_injOn midFunc_inj, Finset.card_powerset, card_midLayer]
  have hsmall_card : smallFns.card ≤ ∑ s ∈ Finset.range S, Fintype.card (NormMonoCircuit n s) := by
    calc smallFns.card
        ≤ ∑ s ∈ Finset.range S,
            ((Finset.univ : Finset (NormMonoCircuit n s)).image (fun D => D.toCircuit.eval)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.range S, (Finset.univ : Finset (NormMonoCircuit n s)).card :=
          Finset.sum_le_sum (fun s _ => Finset.card_image_le)
      _ = ∑ s ∈ Finset.range S, Fintype.card (NormMonoCircuit n s) := by simp
  have hlt : smallFns.card < monoFns.card := by
    rw [hmono_card]
    exact lt_of_le_of_lt hsmall_card (count_bound n hn)
  have hnot_sub : ¬ monoFns ⊆ smallFns := fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hlt
  obtain ⟨f, hf_mono, hf_not_small⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hf_mono
  refine ⟨midFunc T, midFunc_mono T, ?_⟩
  intro C hmono heval
  by_contra hlt_size
  have hs_lt : C.size < S := Nat.lt_of_not_ge hlt_size
  obtain ⟨D, hD⟩ := exists_normMonoCircuit C hmono
  have hDeval : D.toCircuit.eval = midFunc T := funext (fun x => (hD x).trans (heval x))
  apply hf_not_small
  refine Finset.mem_biUnion.mpr ⟨C.size, Finset.mem_range.mpr hs_lt, ?_⟩
  exact Finset.mem_image.mpr ⟨D, Finset.mem_univ D, hDeval⟩

end RamseyLBMonoLowerBound

theorem solution (n : ℕ) (hn : 100 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      (∀ ⦃x y : Fin n → Bool⦄, (∀ i, x i = true → y i = true) → f x = true → f y = true) ∧
      ∀ (C : NaturalProofs.Circuit (Fin n)), RamseyLB.IsMonoCircuit C →
        (∀ x : Fin n → Bool, C.eval x = f x) → 2 ^ (n / 3) ≤ C.size :=
  RamseyLBMonoLowerBound.exists_monotone_exp_lower_bound n hn
