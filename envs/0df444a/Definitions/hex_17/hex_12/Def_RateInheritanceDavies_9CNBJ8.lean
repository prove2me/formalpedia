-- Prove2me | Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8
-- name    : RateInheritanceDavies_9CNBJ8
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T03:31:13.834612+00:00
-- url     : https://prove2.me/theorems/171228aa-b344-5203-a788-ff1134ce144e
-- title:
--   Core Lean 4 Definitions for Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linea
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons** (`ARR-2025-1D8QJ84MY09CNBJ8`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/RateInheritanceDavies.lean` ([AIRR.SCIENCE record `ARR-2025-1D8QJ84MY09CNBJ8`](https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons", AIRR.SCIENCE record ARR-2025-1D8QJ84MY09CNBJ8, https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/ — lean/RateInheritanceDavies.lean (definitions)

/-
  RateInheritanceDavies.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2025-1D8QJ84MY09CNBJ8 (v2):
  "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes,
   Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons"

  Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
  All axioms strictly within [propext, Classical.choice, Quot.sound].
-/

namespace Airr_9CNBJ8

namespace RateInheritanceDavies

/-! ## Part 1: Exact Ordered Rational Field `RatQ` and Finite Sums -/

structure RawQ where
  num : Int
  den : Int
  hpos : 0 < den

def rawEquiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

theorem rawEquiv_refl (a : RawQ) : rawEquiv a a := rfl
theorem rawEquiv_symm {a b : RawQ} (h : rawEquiv a b) : rawEquiv b a := h.symm

theorem rawEquiv_trans {a b c : RawQ} (hab : rawEquiv a b) (hbc : rawEquiv b c) :
    rawEquiv a c := by
  unfold rawEquiv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.hpos) h1

instance rawSetoid : Setoid RawQ where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

instance (a b : RawQ) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def RatQ : Type := Quotient rawSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk rawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hpos⟩
def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩
def rawAbs (a : RawQ) : RawQ :=
  if a.num < 0 then ⟨-a.num, a.den, a.hpos⟩ else a

theorem rawAdd_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold rawEquiv rawAdd at *
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem rawNeg_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawNeg a) (rawNeg b) := by
  unfold rawEquiv rawNeg at *; rw [Int.neg_mul, Int.neg_mul, h]

theorem rawMul_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold rawEquiv rawMul at *
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

theorem rawInv_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawInv a) (rawInv b) := by
  unfold rawEquiv rawInv at *
  have ha_pos := a.hpos
  have hb_pos := b.hpos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hp : 0 < b.num * a.den := by rw [← h]; exact Int.mul_pos ha1 hb_pos
      cases Int.lt_trichotomy 0 b.num with
      | inl hlt => exact hlt
      | inr hge =>
        have hle : b.num ≤ 0 := by omega
        have hnp : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [ha1, hb1, ↓reduceDIte]
    rw [Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := by
        intro hp
        have hpos : 0 < b.num * a.den := Int.mul_pos hp ha_pos
        have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 hb_pos
        cases Int.lt_trichotomy b.num 0 with
        | inl hlt => exact hlt
        | inr hge =>
          have hnn : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h0 | h0
        · exact h0
        · omega
      simp only [ha0, hb0, Int.lt_irrefl, ↓reduceDIte]

theorem rawAbs_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawAbs a) (rawAbs b) := by
  unfold rawEquiv rawAbs at *
  have ha_pos := a.hpos
  have hb_pos := b.hpos
  by_cases ha : a.num < 0
  · have hb : b.num < 0 := by
      have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha hb_pos
      cases Int.lt_trichotomy b.num 0 with
      | inl hlt => exact hlt
      | inr hge =>
        have hnn : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
        omega
    simp only [ha, hb, ↓reduceIte]
    rw [Int.neg_mul, Int.neg_mul, h]
  · have hb : ¬ (b.num < 0) := by
      intro hlt
      have hneg : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hlt ha_pos
      have hnn : 0 ≤ a.num * b.den := Int.mul_nonneg (by omega) (by omega)
      omega
    simp only [ha, hb, ↓reduceIte]
    exact h

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawAdd a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawAdd_wd a₁ a₂ b₁ b₂ ha hb))
def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawNeg a))
    (fun a b h => Quotient.sound (rawNeg_wd a b h))
def sub (x y : RatQ) : RatQ := add x (neg y)
def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawMul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawMul_wd a₁ a₂ b₁ b₂ ha hb))
def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawInv a))
    (fun a b h => Quotient.sound (rawInv_wd a b h))
def div (x y : RatQ) : RatQ := mul x (inv y)
def abs : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawAbs a))
    (fun a b h => Quotient.sound (rawAbs_wd a b h))

def rawLe (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

theorem rawLe_wd (a₁ b₁ a₂ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  unfold rawLe rawEquiv at *
  apply propext
  have hpos1 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.hpos b₂.hpos
  have hpos2 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.hpos b₁.hpos
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₂.den * b₂.den by omega)
    have hl : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
    have hr : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₁.den * b₁.den by omega)
    have hl : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [← ha]
        _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
    have hr : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [← hb]
        _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

def le : RatQ → RatQ → Prop := Quotient.lift₂ rawLe rawLe_wd
def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  induction z using Quotient.inductionOn with | h c =>
    have hmul1 := Int.mul_le_mul_of_nonneg_right hxy (show 0 ≤ c.den by have := c.hpos; omega)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hyz (show 0 ≤ a.den by have := a.hpos; omega)
    have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
      calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
        _ ≤ (b.num * a.den) * c.den := hmul1
        _ = (b.num * c.den) * a.den := by ac_rfl
        _ ≤ (c.num * b.den) * a.den := hmul2
        _ = (c.num * a.den) * b.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right h3 b.hpos

instance : Trans (· ≤ · : RatQ → RatQ → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

end RatQ

/-! ### Finite sums `finSum` over `Fin n` -/

def finSum : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-! ## Part 2: Finite-Dimensional Real Matrices, KMS Inner Product, and Strict-Secular Davies Form -/

abbrev Mat (d : Nat) := Fin d → Fin d → RatQ

def halfQ : RatQ := RatQ.mk 1 2 (by omega)

def mAdd {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j
def mSub {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j - B i j
def mSmul {d : Nat} (c : RatQ) (A : Mat d) : Mat d := fun i j => c * A i j
def mMul {d : Nat} (A B : Mat d) : Mat d := fun i j => finSum fun k => A i k * B k j
def mTrans {d : Nat} (A : Mat d) : Mat d := fun i j => A j i
def mComm {d : Nat} (A B : Mat d) : Mat d := mSub (mMul A B) (mMul B A)
def mId (d : Nat) : Mat d := fun i j => if i = j then 1 else 0
def mDiag {d : Nat} (v : Fin d → RatQ) : Mat d := fun i j => if i.val = j.val then v i else 0
def mPinch {d : Nat} (A : Mat d) : Mat d := fun i j => if i.val = j.val then A i j else 0
def mOff {d : Nat} (A : Mat d) : Mat d := fun i j => if i.val = j.val then 0 else A i j

def kmsInner {d : Nat} (s : Fin d → RatQ) (A B : Mat d) : RatQ :=
  finSum fun i => finSum fun j => (s i * s j) * (A i j * B i j)

def kmsNormSq {d : Nat} (s : Fin d → RatQ) (A : Mat d) : RatQ :=
  kmsInner s A A

def weightedDirichlet {d m : Nat} (s : Fin d → RatQ) (w : Fin m → RatQ)
    (S : Fin m → Mat d) (O : Mat d) : RatQ :=
  halfQ * finSum fun a => w a * kmsNormSq s (mComm (S a) O)

def lindbladHeis {d : Nat} (L O : Mat d) : Mat d :=
  let Lt := mTrans L
  let LtL := mMul Lt L
  mSub (mMul (mMul Lt O) L) (mSmul halfQ (mAdd (mMul LtL O) (mMul O LtL)))

def lindbladSchr {d : Nat} (L rho : Mat d) : Mat d :=
  let Lt := mTrans L
  let LtL := mMul Lt L
  mSub (mMul (mMul L rho) Lt) (mSmul halfQ (mAdd (mMul LtL rho) (mMul rho LtL)))

def mat2 (a b c d : RatQ) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

def vec2 (a b : RatQ) : Fin 2 → RatQ :=
  fun i => match i.val with | 0 => a | _ => b

def L2_lower : Mat 2 := mat2 0 1 0 0
def L2_raise : Mat 2 := mat2 0 0 1 0

def D2_heis (gp gm : RatQ) (O : Mat 2) : Mat 2 :=
  mAdd (mSmul gp (lindbladHeis L2_lower O)) (mSmul gm (lindbladHeis L2_raise O))

def D2_schr (gp gm : RatQ) (rho : Mat 2) : Mat 2 :=
  mAdd (mSmul gp (lindbladSchr L2_lower rho)) (mSmul gm (lindbladSchr L2_raise rho))

/-! ## Part 3: Finite-Δω Coarse-Graining Defect Theorem (3-Level Exact Rational Witness) -/

def L3_ladder : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 2 => 1
    | _, _ => 0

def L3_fork : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 0, 2 => 1
    | _, _ => 0

def D3_heis (L : Mat 3) (gp gm : RatQ) (O : Mat 3) : Mat 3 :=
  mAdd (mSmul gp (lindbladHeis L O)) (mSmul gm (lindbladHeis (mTrans L) O))

def D3_schr (L : Mat 3) (gp gm : RatQ) (rho : Mat 3) : Mat 3 :=
  mAdd (mSmul gp (lindbladSchr L rho)) (mSmul gm (lindbladSchr (mTrans L) rho))

def s3_witness : Fin 3 → RatQ :=
  fun i => match i.val with
    | 0 => 3
    | 1 => 2
    | _ => 1

def p3_sq : Fin 3 → RatQ := fun i => s3_witness i * s3_witness i

def E3_00 : Mat 3 := fun i j => match i.val, j.val with | 0, 0 => 1 | _, _ => 0
def E3_11 : Mat 3 := fun i j => match i.val, j.val with | 1, 1 => 1 | _, _ => 0
def E3_22 : Mat 3 := fun i j => match i.val, j.val with | 2, 2 => 1 | _, _ => 0

/-! ## Part 4: Variational Monotonicity, Global-Kernel Projection, and Resolution of v1 Table 1 -/

/-! ## Part 5: Exact Free-Fermion Bogoliubov 1/N Dilution, ℓ₁ Sum Rule, Parity, and Delocalization -/

/-! ## Part 6: Refutation of v1 Prop. 8.4, Coherent-Subspace KMS–BKM Bridge, & Resource Horizon -/

end RateInheritanceDavies

end Airr_9CNBJ8


