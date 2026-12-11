-- Prove2me | Definitions.hex_d7.hex_d6.Def_ZF192Chunk08
-- name    : ZF192Chunk08
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T22:54:42.169834+00:00
-- url     : https://prove2.me/theorems/d7d6a85e-b514-51a2-94a7-8ea05d3e6ebf
-- title:
--   ZF192 chunk 08
-- statement:
--   Chunk 08 of the ZF192 definition chain, after ZF192Chunk07. Predecessor job a4d141cf PUBLISHED theorem 4b13c089-8cb8-5f8e-a295-7cb445cffde2 this run (run95 COMPILING); metadata sha==gate recomputed, publishable true PASS; L1 module, public import Def_ZF192Chunk07; 0 bans; stripped name ZF192Chunk08.
-- source:
--   Local v4.33.1 port; see zf192/ZF192Chunk08/chunk.lean (gate run96).

module

public import Definitions.hex_4b.hex_13.Def_ZF192Chunk07
public import Mathlib.Algebra.Prime.Lemmas

set_option autoImplicit false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Arithmetic.PeanoMinus.Functions (from Foundation/FirstOrder/Arithmetic/PeanoMinus/Functions.lean) -/


section
/-!
# Functions and relations defined in $\mathsf{PA^-}$

This file provides functions and relations defined in $\mathsf{PA^-}

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

variable {a b c : V}

/-! ### (Modified) Subtraction -/

section sub

lemma sub_existsUnique (a b : V) : ∃! c, (a ≥ b → a = b + c) ∧ (a < b → c = 0) := by
  have : b ≤ a ∨ a < b := le_or_gt b a
  rcases this with (hxy | hxy)
  · have : ∃ c, a = b + c := exists_add_of_le hxy
    rcases this with ⟨c, rfl⟩
    simp [hxy]
  · simp [hxy]

noncomputable def sub (a b : V) : V := Classical.choose! (sub_existsUnique a b)

noncomputable scoped instance : Sub V := ⟨sub⟩

lemma sub_spec_of_ge (h : a ≥ b) : a = b + (a - b) :=
  (Classical.choose!_spec (sub_existsUnique a b)).1 h

lemma sub_spec_of_lt (h : a < b) : a - b = 0 := (Classical.choose!_spec (sub_existsUnique a b)).2 h

lemma sub_eq_iff : c = a - b ↔ ((a ≥ b → a = b + c) ∧ (a < b → c = 0)) :=
  Classical.choose!_eq_iff_right (sub_existsUnique a b)

@[simp] lemma sub_le_self (a b : V) : a - b ≤ a := by
  have : b ≤ a ∨ a < b := le_or_gt b a
  rcases this with (hxy | hxy) <;> simp
  · simpa [← sub_spec_of_ge hxy] using show a - b ≤ b + (a - b) from le_add_self
  · simp [sub_spec_of_lt hxy]

open FirstOrder.Bounding.HierarchySymbol.Definable

def _root_.FFL.FirstOrder.Arithmetic.subDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 2, Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 2, Semiterm.bvar 0])])))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.bvar 1, Semiterm.bvar 2])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])))))

instance sub_defined : 𝚺ᴬ₀-Function₂ ((· - ·) : V → V → V) via subDef :=
  .mk <| by intro v; simp [FirstOrder.Arithmetic.subDef, sub_eq_iff]

instance sub_definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ.DefinableFunction₂ ((· - ·) : V → V → V) :=
  sub_defined.to_definable₀

instance sub_polybounded : Bounded₂ ((· - ·) : V → V → V) := ⟨#0, fun _ ↦ by simp⟩

@[simp] lemma sub_self (a : V) : a - a = 0 :=
  add_eq_left.mp (sub_spec_of_ge (a := a) (b := a) (by rfl)).symm

lemma sub_spec_of_le (h : a ≤ b) : a - b = 0 := by
  rcases lt_or_eq_of_le h with (lt | rfl) <;> simp [sub_spec_of_lt, *]

lemma sub_add_self_of_le (h : b ≤ a) : a - b + b = a := by
  symm; rw [add_comm]; exact sub_spec_of_ge h

lemma add_tsub_self_of_le (h : b ≤ a) : b + (a - b) = a := by symm; exact sub_spec_of_ge h

@[simp] lemma add_sub_self : (a + b) - b = a := by
  symm; simpa [add_comm b] using sub_spec_of_ge (show b ≤ a + b from le_add_self)

@[simp] lemma add_sub_self' : (b + a) - b = a := by simp [add_comm]

@[simp] lemma zero_sub (a : V) : 0 - a = 0 := sub_spec_of_le (by simp)

@[simp] lemma sub_zero (a : V) : a - 0 = a := by
  simpa using sub_add_self_of_le (show 0 ≤ a from Arithmetic.zero_le a)

lemma sub_remove_left (e : a = b + c) : a - c = b := by simp [e]

lemma sub_sub : a - b - c = a - (b + c) := by
  by_cases ha : b + c ≤ a
  · exact sub_remove_left <| sub_remove_left <| by
      simp [add_assoc, show c + b = b + c from add_comm _ _, sub_add_self_of_le, ha]
  · suffices a - b - c = 0 by simpa [sub_spec_of_lt (show a < b + c from not_le.mp ha)]
    by_cases hc : c ≤ a - b
    · by_cases hb : b ≤ a
      · have : a < a := calc
          a < b + c       := not_le.mp ha
          _ ≤ b + (a - b) := by simp [hc]
          _ = a           := add_tsub_self_of_le hb
        simp at this
      · simp [show a - b = 0 from sub_spec_of_lt (not_le.mp hb)]
    · exact sub_spec_of_lt (not_le.mp hc)

@[simp] lemma pos_sub_iff_lt : 0 < a - b ↔ b < a :=
  ⟨by contrapose; simpa using sub_spec_of_le,
   by intro h; by_contra hs
      have : a = b := by
        simpa [show a - b = 0 by simpa using hs] using sub_spec_of_ge (show b ≤ a from LT.lt.le h)
      simp [this] at h⟩

@[simp] lemma sub_eq_zero_iff_le : a - b = 0 ↔ a ≤ b :=
  not_iff_not.mp (by simp [←pos_iff_ne_zero])

instance : OrderedSub V where
  tsub_le_iff_right := by
    intro a b c
    by_cases h : b ≤ a
    · calc
        a - b ≤ c ↔ (a - b) + b ≤ c + b := by simp
        _         ↔ a ≤ c + b           := by rw [sub_add_self_of_le h]
    · suffices a ≤ c + b by simpa [sub_spec_of_lt (show a < b from by simpa using h)]
      exact le_trans (le_of_lt <| show a < b from by simpa using h) (by simp)

lemma pred_lt_self_of_pos (h : 0 < a) : a - 1 < a := by
  rcases zero_or_succ a with (rfl | ⟨a, rfl⟩)
  · simp_all
  · simp

protected lemma tsub_lt_iff_left (h : b ≤ a) : a - b < c ↔ a < c + b :=
  AddLECancellable.tsub_lt_iff_right (add_le_cancel b) h

lemma sub_mul (h : b ≤ a) : (a - b) * c = a * c - b * c := by
  have : a = (a - b) + b := (tsub_eq_iff_eq_add_of_le h).mp rfl
  calc
    (a - b) * c = (a - b) * c + b * c - b * c := by simp
    _           = (a - b + b) * c - b * c     := by simp [add_mul]
    _           = a * c - b * c               := by simp [sub_add_self_of_le h]

lemma mul_sub (h : b ≤ a) : c * (a - b) = c * a - c * b := by simp [mul_comm c, sub_mul, h]

lemma add_sub_of_le (h : c ≤ b) (a : V) : a + b - c = a + (b - c) :=
  add_tsub_assoc_of_le h a

lemma sub_succ_add_succ {x y : V} (h : y < x) (z) : x - (y + 1) + (z + 1) = x - y + z := calc
  x - (y + 1) + (z + 1) = x - (y + 1) + 1 + z := by simp [add_assoc, add_comm]
  _                     = x - y - 1 + 1 + z   := by simp [sub_sub]
  _                     = x - y + z           := by
    simp [show x - y - 1 + 1 = x - y from
      sub_add_self_of_le <| one_le_of_zero_lt _ <| pos_sub_iff_lt.mpr h]

lemma le_sub_one_of_lt {a b : V} (h : a < b) : a ≤ b - 1 := by
  have : 1 ≤ b := one_le_of_zero_lt _ (pos_of_gt h)
  simp [le_iff_lt_succ, sub_add_self_of_le this, h]

instance : AddCancelCommMonoid V where
 add_left_cancel x y z e := by simpa using congr_arg (· - x) e

end sub

/-! ### Divisibility -/

section Dvd

lemma le_mul_self_of_pos_left (hy : 0 < b) : a ≤ b * a := by
  have : 1 * a ≤ b * a := mul_le_mul_of_nonneg_right (one_le_of_zero_lt b hy) (by simp)
  simpa using this

lemma le_mul_self_of_pos_right (hy : 0 < b) : a ≤ a * b := by
  simpa [mul_comm a b] using le_mul_self_of_pos_left hy

lemma dvd_iff_bounded {a b : V} : a ∣ b ↔ ∃ c ≤ b, b = a * c := by
  classical
  by_cases hx : a = 0
  · simp [hx, show ∃ x, x ≤ b from ⟨0, by simp⟩]
  · constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, le_mul_self_of_pos_left (pos_iff_ne_zero.mpr hx), rfl⟩
    · rintro ⟨c, hz, rfl⟩; exact dvd_mul_right a c

def _root_.FFL.FirstOrder.Arithmetic.dvd : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, (Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 1, Semiterm.bvar 0])]))

instance dvd_defined : 𝚺ᴬ₀-Relation (fun a b : V ↦ a ∣ b) via dvd :=
  .mk fun v ↦ by simp [dvd_iff_bounded, dvd]

instance dvd_definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ.DefinableRel ((· ∣ ·) : V → V → Prop) :=
  dvd_defined.to_definable₀

section



end

end Dvd

lemma le_of_dvd (h : 0 < b) : a ∣ b → a ≤ b := by
  rintro ⟨c, rfl⟩
  exact le_mul_self_of_pos_right
    (pos_iff_ne_zero.mpr (show c ≠ 0 from by rintro rfl; simp at h))

lemma not_dvd_of_lt (pos : 0 < b) : b < a → ¬a ∣ b := by
  intro hb h; exact not_le.mpr hb (le_of_dvd pos h)

lemma dvd_antisymm : a ∣ b → b ∣ a → a = b := by
  intro hx hy
  rcases show a = 0 ∨ 0 < a from eq_zero_or_pos a with (rfl | ltx)
  · simp [show b = 0 from by simpa using hx]
  · rcases show b = 0 ∨ 0 < b from eq_zero_or_pos b with (rfl | lty)
    · simp [show a = 0 from by simpa using hy]
    · exact le_antisymm (le_of_dvd lty hx) (le_of_dvd ltx hy)

lemma dvd_one_iff : a ∣ 1 ↔ a = 1 :=
  ⟨by { intro hx; exact dvd_antisymm hx (by simp) }, by rintro rfl; simp⟩

theorem units_eq_one (u : Vˣ) : u = 1 :=
  Units.ext <| dvd_one_iff.mp ⟨u.inv, u.val_inv.symm⟩

@[simp] lemma unit_iff_eq_one {a : V} : IsUnit a ↔ a = 1 :=
  ⟨by rintro ⟨u, rfl⟩; simp [units_eq_one u], by rintro rfl; simp⟩

/-! ### Prime number -/

section Prime

instance : CommMonoidWithZero V where

instance : IsCancelMulZero V where

open Classical in
lemma eq_one_or_eq_of_dvd_of_prime {p a : V} (pp : Prime p) (hxp : a ∣ p) : a = 1 ∨ a = p := by
  have : p ∣ a ∨ a ∣ 1 :=
    Prime.left_dvd_or_dvd_right_of_dvd_mul pp (show a ∣ p * 1 from by simpa using hxp)
  rcases this with (hx | hx)
  · right; exact dvd_antisymm hxp hx
  · left; exact dvd_one_iff.mp hx

def IsPrime (a : V) : Prop := 1 < a ∧ ∀ b ≤ a, b ∣ a → b = 1 ∨ b = a
-- TODO: prove IsPrime a ↔ Prime a

def _root_.FFL.FirstOrder.Arithmetic.isPrime : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.numeral 1, Semiterm.bvar 0])) ((Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow ((dvd.val ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 1])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 1]))))))))

instance isPrime_defined : 𝚺ᴬ₀-Predicate (fun a : V ↦ IsPrime a) via isPrime :=
  .mk fun v ↦ by
  simp [Semiformula.eval_substs, IsPrime, isPrime]

end Prime

/-! ### Minimum -/

section min

def min.dfn : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 1, Semiterm.bvar 2])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 1])))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 2, Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 2])))))

set_option linter.flexible false in
instance min_defined : 𝚺ᴬ₀-Function₂[V] min via min.dfn := .mk fun v ↦ by
  simp [min.dfn]; grind

instance min_definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂[V] min := min_defined.to_definable₀

instance min_polybounded : Bounded₂ (min : V → V → V) := ⟨#0, fun _ ↦ by simp⟩

end min

/-! ### Maximum -/

section max

def max.dfn : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 2, Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 1])))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 1, Semiterm.bvar 2])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 2])))))

set_option linter.flexible false in
instance max_defined : 𝚺ᴬ₀-Function₂[V] max via max.dfn :=
  .mk fun v ↦ by simp [max.dfn]; grind

instance max_definable (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₂[V] max := max_defined.to_definable₀

instance max_polybounded : Bounded₂ (max : V → V → V) :=
  ⟨(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.bvar 1]), fun v ↦ by simp⟩

end max

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.TA.Basic (from Foundation/FirstOrder/Arithmetic/TA/Basic.lean) -/


section
namespace FFL.FirstOrder.Arithmetic

abbrev FirstOrderTrueArith : ArithmeticTheory := Tarski.Structure.theory ℒₒᵣ ℕ

notation "𝗧𝗔" => FirstOrderTrueArith

namespace TA

instance : ℕ↓[ℒₒᵣ] ⊧* 𝗧𝗔 :=
  models_theory_iff.mpr fun {φ} ↦ by simp

lemma provable_iff {φ : ArithmeticSentence} :
    𝗧𝗔 ⊢ φ ↔ ℕ↓[ℒₒᵣ] ⊧ φ :=
  ⟨fun h ↦ consequence_iff'.mp (Theory.Proof.sound h) ℕ, fun h ↦ Entailment.by_axm h⟩

instance (T : ArithmeticTheory) [ℕ↓[ℒₒᵣ] ⊧* T] : T ⪯ 𝗧𝗔 := ⟨by
  rintro φ h
  have : ℕ↓[ℒₒᵣ] ⊧ φ := consequence_iff'.mp (Theory.Proof.sound h) ℕ
  exact provable_iff.mpr this⟩

end TA

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Schemata (from Foundation/FirstOrder/Arithmetic/Schemata.lean) -/


/-!
# Induction and least number schemata of Arithmetic

The plain schemata are taken over prenex formulas `ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s`, the `⁺` ones
over the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ s`.

## References

- [HP98, §I.2(a), I.2.3]
- [Bus98, p. 85]
-/

section
set_option autoImplicit true

namespace FFL.FirstOrder.Arithmetic

open Bounding (HierarchySymbol)
open scoped FFL.FirstOrder.Arithmetic

variable {Γ : Polarity} {i k m n : ℕ}

section axioms

/-! ### Axiom formulas -/

variable {L : Language} [L.ORing] {ξ : Type*} [DecidableEq ξ]

def succInd {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow ((φ ⇜ (Semiterm.numeral 0 :> ![]))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((φ ⇜ (Semiterm.bvar 0 :> ![]))) ((φ ⇜ ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1]) :> ![])))))) ((∀¹ (φ ⇜ (Semiterm.bvar 0 :> ![])))))))

def orderInd {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.ballLT (Semiterm.bvar 0) (φ ⇜ (Semiterm.bvar 0 :> ![])))) ((φ ⇜ (Semiterm.bvar 0 :> ![])))))) ((∀¹ (φ ⇜ (Semiterm.bvar 0 :> ![])))))

def leastNumber {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow ((∃¹ (φ ⇜ (Semiterm.bvar 0 :> ![])))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((φ ⇜ (Semiterm.bvar 0 :> ![]))) ((Semiformula.ballLT (Semiterm.bvar 0) (@HTilde.hTilde _ _ Tilde.instHTilde ((φ ⇜ (Semiterm.bvar 0 :> ![]))))))))))

def collectionAxiom {ξ} (φ : Semiformula L ξ 2) : Formula L ξ :=
  (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (φ ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))) ((∃¹ (Semiformula.ballLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 1) (φ ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))))))

/-! ### Induction schemata -/

variable (L)

def InductionScheme (Γ : Semiformula L ℕ 1 → Prop) : Theory L :=
  { ψ | ∃ φ : Semiformula L ℕ 1, Γ φ ∧ ψ = .univCl (succInd φ) }

abbrev IOpen : ArithmeticTheory := 𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ Semiformula.Open

notation "𝗜𝗢𝗽𝗲𝗻" => IOpen

abbrev InductionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s)

prefix:max "𝗜𝗡𝗗 " => InductionOnPrenexHierarchy

abbrev ISigma (s : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗 𝚺 s

prefix:max "𝗜𝚺" => ISigma

notation "𝗜𝚺₀" => ISigma 0

notation "𝗜𝚺₁" => ISigma 1

abbrev IPi (s : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗 𝚷 s

prefix:max "𝗜𝚷" => IPi

notation "𝗜𝚷₀" => IPi 0

notation "𝗜𝚷₁" => IPi 1

/-- The induction scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ s`, i.e. Buss's `IΓ_s⁺`. -/
abbrev InductionOnHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ s)

prefix:max "𝗜𝗡𝗗⁺ " => InductionOnHierarchy

abbrev IBroadSigma (s : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗⁺ 𝚺 s

prefix:max "𝗜𝚺⁺" => IBroadSigma

notation "𝗜𝚺⁺₀" => IBroadSigma 0

notation "𝗜𝚺⁺₁" => IBroadSigma 1

abbrev IBroadPi (s : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗⁺ 𝚷 s

prefix:max "𝗜𝚷⁺" => IBroadPi

notation "𝗜𝚷⁺₀" => IBroadPi 0

notation "𝗜𝚷⁺₁" => IBroadPi 1

abbrev Peano : ArithmeticTheory := 𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ Set.univ

notation "𝗣𝗔" => Peano

variable {L}

/-! ### Least number schemata -/

def LeastNumberScheme (Γ : ArithmeticSemiformula ℕ 1 → Prop) : ArithmeticTheory :=
  { ψ | ∃ φ : ArithmeticSemiformula ℕ 1, Γ φ ∧ ψ = .univCl (leastNumber φ) }

abbrev LeastNumberOnPrenexHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s)

prefix:max "𝗟 " => LeastNumberOnPrenexHierarchy

abbrev LSigma (s : ℕ) : ArithmeticTheory := 𝗟 𝚺 s

prefix:max "𝗟𝚺" => LSigma

abbrev LPi (s : ℕ) : ArithmeticTheory := 𝗟 𝚷 s

prefix:max "𝗟𝚷" => LPi

/-- The least number scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ s`. -/
abbrev LeastNumberOnHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s)

prefix:max "𝗟⁺ " => LeastNumberOnHierarchy

abbrev LBroadSigma (s : ℕ) : ArithmeticTheory := 𝗟⁺ 𝚺 s

prefix:max "𝗟𝚺⁺" => LBroadSigma

abbrev LBroadPi (s : ℕ) : ArithmeticTheory := 𝗟⁺ 𝚷 s

prefix:max "𝗟𝚷⁺" => LBroadPi

/-! ### Collection schemata -/

def CollectionScheme (Γ : Set (ArithmeticSemiformula ℕ 2)) : Set ArithmeticSentence :=
  (fun φ => .univCl (collectionAxiom φ)) '' Γ

abbrev CollectionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s)

prefix:max "𝗕 " => CollectionOnPrenexHierarchy

abbrev BSigma (s : ℕ) : ArithmeticTheory := 𝗕 𝚺 s

prefix:max "𝗕𝚺" => BSigma

notation "𝗕𝚺₁" => BSigma 1

abbrev BPi (s : ℕ) : ArithmeticTheory := 𝗕 𝚷 s

prefix:max "𝗕𝚷" => BPi

/-- The collection scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ s`, i.e. Buss's `BΓ_s⁺`. -/
abbrev CollectionOnHierarchy (Γ : Polarity) (s : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ CollectionScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s)

prefix:max "𝗕⁺ " => CollectionOnHierarchy

/-! ### Induction scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma InductionScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 1}, C φ → C' φ) :
    InductionScheme ℒₒᵣ C ⊆ InductionScheme ℒₒᵣ C' := by
  intro _; simp only [InductionScheme, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  rintro φ hp rfl; exact ⟨φ, h hp, rfl⟩

lemma mem_InductionScheme_of_mem {φ : ArithmeticSemiformula ℕ 1} (hp : C φ) :
    .univCl (succInd φ) ∈ InductionScheme ℒₒᵣ C := by
  simpa [InductionScheme] using ⟨φ, hp, rfl⟩

lemma mem_IOpen_of_qfree {φ : ArithmeticSemiformula ℕ 1} (hp : φ.Open) :
    .univCl (succInd φ) ∈ InductionScheme ℒₒᵣ Semiformula.Open := by
  exact ⟨φ, hp, rfl⟩

lemma IBroadSigma_subset_mono {s₁ s₂} (h : s₁ ≤ s₂) : 𝗜𝚺⁺ s₁ ⊆ 𝗜𝚺⁺ s₂ :=
  Set.union_subset_union_right _ (InductionScheme_subset (fun H ↦ H.mono h))

lemma IBroadSigma_weakerThan_of_le {s₁ s₂} (h : s₁ ≤ s₂) : 𝗜𝚺⁺ s₁ ⪯ 𝗜𝚺⁺ s₂ :=
  Entailment.WeakerThan.ofSubset (IBroadSigma_subset_mono h)

lemma IBroadSigma_weakerThan_of_le_trans {T : ArithmeticTheory} {s₁ s₂} (h : s₁ ≤ s₂)
    (hT : 𝗜𝚺⁺s₂ ⪯ T) :
    𝗜𝚺⁺ s₁ ⪯ T :=
  Entailment.WeakerThan.trans (IBroadSigma_weakerThan_of_le h) hT

lemma InductionOnPrenexHierarchy_subset_InductionOnHierarchy {Γ : Polarity} {s : ℕ} :
    𝗜𝗡𝗗 Γ s ⊆ 𝗜𝗡𝗗⁺ Γ s :=
  Set.union_subset_union_right _ (InductionScheme_subset (·.hierarchy))

lemma InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero (Γ Γ' : Polarity) :
    𝗜𝗡𝗗 Γ 0 = 𝗜𝗡𝗗⁺ Γ' 0 :=
  Set.Subset.antisymm
    (Set.union_subset_union_right _
      (InductionScheme_subset fun H ↦ (Bounding.PrenexHierarchy.zero_iff.mp H).of_zero))
    (Set.union_subset_union_right _
      (InductionScheme_subset fun H ↦ Bounding.PrenexHierarchy.zero_iff.mpr H.of_zero))

lemma ISigmaZero_eq_IBroadSigmaZero : 𝗜𝚺₀ = 𝗜𝚺⁺₀ :=
  InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺

lemma ISigmaZero_subset_IBroadSigma {s : ℕ} : 𝗜𝚺₀ ⊆ 𝗜𝚺⁺ s :=
  Set.union_subset_union_right _
    (InductionScheme_subset fun H ↦ (Bounding.PrenexHierarchy.zero_iff.mp H).of_zero)

lemma IBroadSigmaZero_subset_ISigmaZero : 𝗜𝚺⁺₀ ⊆ 𝗜𝚺₀ :=
  le_of_eq ISigmaZero_eq_IBroadSigmaZero.symm

end

/-! ### Least number scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma LeastNumberScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 1}, C φ → C' φ) :
    LeastNumberScheme C ⊆ LeastNumberScheme C' := by
  rintro _ ⟨φ, hφ, rfl⟩; exact ⟨φ, h hφ, rfl⟩;

lemma mem_LeastNumberScheme_of_mem {φ : ArithmeticSemiformula ℕ 1} (hφ : C φ) :
    .univCl (leastNumber φ) ∈ LeastNumberScheme C := ⟨φ, hφ, rfl⟩

lemma LeastNumberOnHierarchy_subset_mono {s₁ s₂} (h : s₁ ≤ s₂) : 𝗟⁺ Γ s₁ ⊆ 𝗟⁺ Γ s₂ :=
  Set.union_subset_union_right _ (LeastNumberScheme_subset (fun H ↦ H.mono h))

lemma LeastNumberOnHierarchy_weakerThan_of_le {s₁ s₂} (h : s₁ ≤ s₂) : 𝗟⁺ Γ s₁ ⪯ 𝗟⁺ Γ s₂ :=
  Entailment.WeakerThan.ofSubset (LeastNumberOnHierarchy_subset_mono h)

lemma LeastNumberOnPrenexHierarchy_subset_LeastNumberOnHierarchy {Γ : Polarity} {s : ℕ} :
    𝗟 Γ s ⊆ 𝗟⁺ Γ s :=
  Set.union_subset_union_right _ (LeastNumberScheme_subset (·.hierarchy))

end

/-! ### Collection scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 2 → Prop}

lemma CollectionScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 2}, C φ → C' φ) :
    CollectionScheme C ⊆ CollectionScheme C' := by
  rintro _ ⟨φ, hφ, rfl⟩; exact ⟨φ, h hφ, rfl⟩

lemma mem_CollectionScheme_of_mem {φ : ArithmeticSemiformula ℕ 2} (hφ : C φ) :
    .univCl (collectionAxiom φ) ∈ CollectionScheme C := ⟨φ, hφ, rfl⟩

variable {Γ : Polarity}

lemma CollectionOnPrenexHierarchy_subset_CollectionOnHierarchy {Γ : Polarity} {s : ℕ} :
    𝗕 Γ s ⊆ 𝗕⁺ Γ s :=
  Set.union_subset_union_right _ (CollectionScheme_subset (·.hierarchy))

end

/-! ### Relations between the theories -/

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗡𝗗 Γ s :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗡𝗗⁺ Γ s :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗢𝗽𝗲𝗻 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝗡𝗗⁺ Γ s :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset Bounding.Hierarchy.of_open

instance InductionOnPrenexHierarchy_weakerThan_InductionOnHierarchy (Γ : Polarity) (s : ℕ) :
    𝗜𝗡𝗗 Γ s ⪯ 𝗜𝗡𝗗⁺ Γ s :=
  Entailment.WeakerThan.ofSubset InductionOnPrenexHierarchy_subset_InductionOnHierarchy

instance : 𝗜𝚺⁺₀ ⪯ 𝗜𝚺⁺₁ := IBroadSigma_weakerThan_of_le (by decide)

instance : 𝗜𝚺₀ ⪯ 𝗜𝚺⁺ s :=
  Entailment.WeakerThan.ofSubset ISigmaZero_subset_IBroadSigma

instance : 𝗜𝚺₁ ⪯ 𝗜𝚺⁺₁ := InductionOnPrenexHierarchy_weakerThan_InductionOnHierarchy 𝚺 1

instance : 𝗜𝚺s ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset (by intros; trivial)

instance : 𝗜𝚺⁺s ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset (by intros; trivial)

instance : 𝗣𝗔⁻ ⪯ 𝗜𝗢𝗽𝗲𝗻 := inferInstance

instance : 𝗜𝚺₁ ⪯ 𝗣𝗔 := inferInstance

instance : 𝗜𝚺⁺₁ ⪯ 𝗣𝗔 := inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (Γ : Polarity) (s : ℕ) : 𝗣𝗔⁻ ⪯ 𝗟 Γ s :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (s : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗟 Γ s :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

instance (Γ : Polarity) (s : ℕ) : 𝗣𝗔⁻ ⪯ 𝗟⁺ Γ s :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (s : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗟⁺ Γ s :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

instance LeastNumberOnPrenexHierarchy_weakerThan_LeastNumberOnHierarchy (Γ : Polarity) (s : ℕ) :
    𝗟 Γ s ⪯ 𝗟⁺ Γ s :=
  Entailment.WeakerThan.ofSubset LeastNumberOnPrenexHierarchy_subset_LeastNumberOnHierarchy

instance (Γ : Polarity) (s : ℕ) : 𝗜𝚺₀ ⪯ 𝗕 Γ s :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (s : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗕 Γ s :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance CollectionOnPrenexHierarchy_weakerThan_CollectionOnHierarchy (Γ : Polarity) (s : ℕ) :
    𝗕 Γ s ⪯ 𝗕⁺ Γ s :=
  Entailment.WeakerThan.ofSubset CollectionOnPrenexHierarchy_subset_CollectionOnHierarchy

-- This is stated as a `lemma`, not an `instance`, since `s` does not occur in the conclusion
-- `𝗘𝗤 ℒₒᵣ ⪯ T`, so instance search cannot infer it.
lemma eq_weakerThan_of_ISigma {T : ArithmeticTheory} {s : ℕ} [𝗜𝚺s ⪯ T] : 𝗘𝗤 ℒₒᵣ ⪯ T :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺 s) ‹𝗜𝚺 s ⪯ T›

-- This is stated as a `lemma`, not an `instance`, since `s` does not occur in the conclusion
-- `𝗘𝗤 ℒₒᵣ ⪯ T`, so instance search cannot infer it.
lemma eq_weakerThan_of_IBroadSigma {T : ArithmeticTheory} {s : ℕ} [𝗜𝚺⁺s ⪯ T] : 𝗘𝗤 ℒₒᵣ ⪯ T :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺⁺₀)
    (IBroadSigma_weakerThan_of_le_trans (by omega) ‹𝗜𝚺⁺ s ⪯ T›)

-- This is stated as a `lemma`, not an `instance`, since `s` does not occur in the conclusion
-- `𝗘𝗤 ℒₒᵣ ⪯ T`, so instance search cannot infer it.
lemma eq_weakerThan_of_BSigma {T : ArithmeticTheory} {s : ℕ} [𝗕𝚺s ⪯ T] : 𝗘𝗤 ℒₒᵣ ⪯ T :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗕𝚺 s) ‹𝗕𝚺 s ⪯ T›

end axioms

section models

variable {V : Type*} [ORingStructure V]

namespace InductionScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C]

private lemma induction_eval {φ : ArithmeticSemiformula ℕ 1} (hp : C φ) (v : ℕ → V) :
    φ.Eval ![0] v →
    (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
    ∀ x, φ.Eval ![x] v := by
  have : V↓[ℒₒᵣ] ⊧ .univCl (succInd φ) :=
    Theory.models (T := InductionScheme _ C) V (by simpa using mem_InductionScheme_of_mem hp)
  revert v
  simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this


lemma succ_induction {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧ ∀ x, P x ↔ φ.Eval ![x] e) :
    P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x := by
  rcases hP with ⟨e, φ, Cp, hp⟩; simpa [←hp] using induction_eval (V := V) Cp e

end InductionScheme

namespace InductionOnPrenexHierarchy

/-! ### Induction over prenex formulas -/

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s]

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s := inferInstance
  models_of_subtheory this


lemma succ_induction {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1,
      ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ ∧ ∀ x, P x ↔ φ.Eval ![x] e)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) hP zero succ

end InductionOnPrenexHierarchy

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma InductionScheme.models_of_exists_eval_iff [V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 1 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  have : V↓[ℒₒᵣ] ⊧ .univCl (succInd ψ) :=
    Theory.models (T := InductionScheme _ C') V (mem_InductionScheme_of_mem hψ);
  simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs, H] using this;

lemma LeastNumberScheme.models_of_exists_eval_iff [V↓[ℒₒᵣ] ⊧* LeastNumberScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 1 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* LeastNumberScheme C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  have : V↓[ℒₒᵣ] ⊧ .univCl (leastNumber ψ) :=
    Theory.models (T := LeastNumberScheme C') V (mem_LeastNumberScheme_of_mem hψ);
  simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs, H] using this;

end

lemma CollectionScheme.models_of_exists_eval_iff {C C' : ArithmeticSemiformula ℕ 2 → Prop}
    [V↓[ℒₒᵣ] ⊧* CollectionScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 2 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* CollectionScheme C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  have : V↓[ℒₒᵣ] ⊧ .univCl (collectionAxiom ψ) :=
    Theory.models (T := CollectionScheme C') V (mem_CollectionScheme_of_mem hψ);
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
    Semiformula.eval_bexsLT, Semiformula.eval_substs, H] using this;

/-! ### Monotonicity of the prenex schemata in models -/

section

variable {Γ Γ' : Polarity} {s s' : ℕ}

lemma models_InductionOnPrenexHierarchy_of_le (hs : s ≤ s') [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s'] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_InductionOnPrenexHierarchy_of_lt (hs : s < s') [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ' s'] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_lt Γ' hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_ISigmaZero_of_models_InductionOnPrenexHierarchy (V : Type*) [ORingStructure V]
    (Γ : Polarity) (s : ℕ) [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (Bounding.PrenexHierarchy.exists_eval_iff_of_deltaZero
        (Bounding.PrenexHierarchy.zero_iff.mp hφ) Γ s).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_IOpen_of_models_InductionOnPrenexHierarchy [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (Bounding.PrenexHierarchy.exists_eval_iff_of_deltaZero (ℬ := ℬ[<, ℒₒᵣ])
        (Bounding.Hierarchy.of_open hφ) Γ s).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_LeastNumberOnPrenexHierarchy_of_le (hs : s ≤ s') [h : V↓[ℒₒᵣ] ⊧* 𝗟 Γ s'] :
    V↓[ℒₒᵣ] ⊧* 𝗟 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s') :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    LeastNumberScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_CollectionOnPrenexHierarchy_of_le (hs : s ≤ s') [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s'] :
    V↓[ℒₒᵣ] ⊧* 𝗕 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s') :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_CollectionOnPrenexHierarchy_of_lt (hs : s < s') [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s'] :
    V↓[ℒₒᵣ] ⊧* 𝗕 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' s') :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_lt Γ' hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

end

lemma mod_ISigma_of_le {s₁ s₂} (h : s₁ ≤ s₂) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s₂] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 s₁ :=
  models_InductionOnPrenexHierarchy_of_le h

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₀ :=
  models_of_ss inferInstance IBroadSigmaZero_subset_ISigmaZero

-- This is stated as a `lemma`, not an `instance`: together with the bridge above, instance search
-- would cycle between `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀` and `V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₀`.
lemma mod_ISigma_of_IBroadSigma {s} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 s :=
  models_of_ss inferInstance InductionOnPrenexHierarchy_subset_InductionOnHierarchy

namespace InductionOnHierarchy

/-! ### Induction over the broad hierarchy -/

section

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s]

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ s) :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  models_of_subtheory this

lemma succ_induction {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  InductionScheme.succ_induction (P := P) (C := ℬ[<, ℒₒᵣ].Hierarchy Γ s) (by
    rcases hP with ⟨φ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨φ.val.enumerateFVar, (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val, by simp,
      by intro x; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩)
    zero succ

lemma order_induction {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  suffices ∀ x, ∀ y < x, P y by
    intro x; exact this (x + 1) x (by simp only [lt_add_iff_pos_right, lt_one_iff_eq_zero])
  intro x; induction x using succ_induction
  · exact Γ
  · exact s
  · suffices Γᴬ_[s].DefinablePred fun x ↦ ∀ y < x, P y by exact this
    exact HierarchySymbol.Definable.arithmetic_ball_blt
      (by simp) (hP.retraction ![0])
  case zero => simp
  case succ x IH =>
    intro y hxy
    rcases show y < x ∨ y = x from lt_or_eq_of_le (le_iff_lt_succ.mpr hxy) with (lt | rfl)
    · exact IH y lt
    · exact ind y IH
  case inst => infer_instance

private lemma neg_succ_induction {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    (nzero : ¬P 0) (nsucc : ∀ x, ¬P x → ¬P (x + 1)) : ∀ x, ¬P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  by_contra A
  have : ∃ x, P x := by simpa using A
  rcases this with ⟨a, ha⟩
  have : ∀ x ≤ a, P (a - x) := by
    intro x; induction x using succ_induction
    · exact Γ
    · exact s
    · suffices Γᴬ_[s].DefinablePred fun x ↦ x ≤ a → P (a - x) by exact this
      apply HierarchySymbol.Definable.imp
      · apply HierarchySymbol.Definable.arithmetic_bounded_comp₂
          (by aesop (config := { terminal := true })) (by aesop (config := { terminal := true }))
      · apply HierarchySymbol.Definable.arithmetic_bounded_comp₁ (by aesop (config := { terminal := true }))
    case zero =>
      intro _; simpa using ha
    case succ x IH =>
      intro hx
      have : P (a - x) := IH (le_of_add_le_left hx)
      exact (not_imp_not.mp <| nsucc (a - (x + 1))) (by
        rw [←Arithmetic.sub_sub, sub_add_self_of_le]
        · exact this
        · exact le_tsub_of_add_le_left hx)
    case inst => infer_instance
  have : P 0 := by simpa using this a (by rfl)
  contradiction

instance models_InductionScheme_alt :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ.alt s) := by
  suffices
      ∀ (φ : ArithmeticSemiformula ℕ 1), ℬ[<, ℒₒᵣ].Hierarchy Γ.alt s φ →
      ∀ (f : ℕ → V),
        φ.Eval ![0] f →
        (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f by
    simp only [InductionScheme]
    refine Semantics.ModelsSet.setOf_iff.mpr ?_
    rintro _ ⟨φ, hφ, rfl⟩
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_rew_q,
        Semiformula.eval_substs, Function.comp, Matrix.constant_eq_singleton]
    using this φ hφ
  intro φ hp v
  simpa using
    neg_succ_induction Γ s (P := fun x ↦ ¬φ.Eval ![x] v)
      (.mkPolarity (∼(Rew.rewriteMap v ▹ φ)) (by simpa using hp)
      (by intro x; simp [←Matrix.fun_eq_vec_one, Semiformula.eval_rewriteMap]))

instance models_alt : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ.alt s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  simp only [InductionOnHierarchy, Semantics.ModelsSet.union_iff]
  constructor <;> infer_instance

lemma least_number {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  by_contra A
  have A : ∀ z, P z → ∃ w < z, P w := by simpa using A
  have : ∀ z, ∀ w < z, ¬P w := by
    intro z
    induction z using succ_induction
    · exact Γ.alt
    · exact s
    · suffices Γ.altᴬ_[s].DefinablePred fun z ↦ ∀ w < z, ¬P w by exact this
      apply HierarchySymbol.Definable.arithmetic_ball_blt (by aesop (config := { terminal := true }))
      apply HierarchySymbol.Definable.not
      apply HierarchySymbol.Definable.arithmetic_bounded_comp₁
        (hP := by simpa using hP) (by aesop (config := { terminal := true }))
    case zero => simp
    case succ x IH =>
      intro w hx hw
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hx) with (hx | rfl)
      · exact IH w hx hw
      · have : ∃ v < w, P v := A w hw
        rcases this with ⟨v, hvw, hv⟩
        exact IH v hvw hv
    case inst => infer_instance
  exact this (x + 1) x (by simp) h

end

section

variable (Γ : SigmaPiDelta) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 s]

lemma succ_induction_sigma {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  match Γ with
  | 𝚺 => succ_induction 𝚺 s hP zero succ
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 s := models_alt 𝚺 s
    succ_induction 𝚷 s hP zero succ
  | 𝚫 => succ_induction 𝚺 s hP.of_delta zero succ

lemma order_induction_sigma {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  match Γ with
  | 𝚺 => order_induction 𝚺 s hP ind
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 s := models_alt 𝚺 s
    order_induction 𝚷 s hP ind
  | 𝚫 => order_induction 𝚺 s hP.of_delta ind

lemma least_number_sigma {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z :=
  match Γ with
  | 𝚺 => least_number 𝚺 s hP h
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 s := models_alt 𝚺 s
    least_number 𝚷 s hP h
  | 𝚫 => least_number 𝚺 s hP.of_delta h

end

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := by
  rcases Γ
  · infer_instance
  · exact models_alt 𝚺 s

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := by
  rcases Γ
  · exact models_alt 𝚷 s
  · infer_instance

lemma mod_IBroadSigma_of_le {s₁ s₂} (h : s₁ ≤ s₂) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s₂] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s₁ :=
  models_of_ss inferInstance (IBroadSigma_subset_mono h)

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  models_of_ss inferInstance (ISigmaZero_subset_IBroadSigma (s := 1))

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺s := inferInstance

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := inferInstance

lemma models_IBroadSigma_iff_models_IBroadPi {s} : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺ s :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s :=
  match Γ with
  | 𝚺 => inferInstance
  | 𝚷 => inferInstance

end InductionOnHierarchy

lemma ISigma0.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 0 hP zero succ

lemma ISigma1.sigma1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 1 hP zero succ

lemma ISigma1.pi1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚷 1 hP zero succ

lemma ISigma0.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 0 hP ind

lemma ISigma1.sigma1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 1 hP ind

lemma ISigma1.pi1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚷 1 hP ind

lemma ISigma0.least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : 𝚺ᴬ₀.DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z :=
  InductionOnHierarchy.least_number 𝚺 0 hP h

lemma ISigma1.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
    {P : V → Prop} (hP : Γᴬ_[1].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction_sigma Γ 1 hP zero succ

lemma ISigma1.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
    {P : V → Prop} (hP : Γᴬ_[1].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction_sigma Γ 1 hP ind

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 :=
  models_IOpen_of_models_InductionOnPrenexHierarchy (Γ := 𝚺) (s := 0)

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := mod_ISigma_of_le (show 0 ≤ 1 from by simp)

abbrev mod_IBroadSigma_of_le {s₁ s₂} (h : s₁ ≤ s₂) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s₂] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s₁ :=
  models_of_ss inferInstance (IBroadSigma_subset_mono h)

abbrev mod_BSigma_of_le {s₁ s₂} (h : s₁ ≤ s₂) [V↓[ℒₒᵣ] ⊧* 𝗕𝚺s₂] : V↓[ℒₒᵣ] ⊧* 𝗕𝚺s₁ :=
  models_CollectionOnPrenexHierarchy_of_le h

-- This is stated as a `lemma`, not an `instance`, since `s` does not occur in the conclusion
-- `V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻`, so instance search cannot infer it.
lemma mod_paMinus_of_ISigma {s} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := mod_ISigma_of_le (Nat.zero_le s)
  inferInstance

-- This is stated as a `lemma`, not an `instance`, since `s` does not occur in the conclusion
-- `V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻`, so instance search cannot infer it.
lemma mod_paMinus_of_IBroadSigma {s} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₀ := mod_IBroadSigma_of_le (Nat.zero_le s)
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_ss inferInstance (ISigmaZero_subset_IBroadSigma (s := 0))
  inferInstance

instance [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  models_of_subtheory this

instance [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  models_of_subtheory this

end models

/-! ### Monotonicity of the prenex schemata -/

section

variable {Γ Γ' : Polarity} {s s' : ℕ}

lemma ISigma_weakerThan_of_le {s₁ s₂} (h : s₁ ≤ s₂) : 𝗜𝚺 s₁ ⪯ 𝗜𝚺 s₂ :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ mod_ISigma_of_le h

lemma ISigma_weakerThan_of_le_trans {T : ArithmeticTheory} {s₁ s₂} (h : s₁ ≤ s₂) (hT : 𝗜𝚺s₂ ⪯ T) :
    𝗜𝚺 s₁ ⪯ T :=
  Entailment.WeakerThan.trans (ISigma_weakerThan_of_le h) hT

lemma InductionOnPrenexHierarchy_weakerThan_of_lt (h : s < s') : 𝗜𝗡𝗗 Γ s ⪯ 𝗜𝗡𝗗 Γ' s' :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_InductionOnPrenexHierarchy_of_lt (Γ' := Γ') h

lemma LeastNumberOnPrenexHierarchy_weakerThan_of_le (h : s ≤ s') : 𝗟 Γ s ⪯ 𝗟 Γ s' :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_LeastNumberOnPrenexHierarchy_of_le h

lemma CollectionOnPrenexHierarchy_weakerThan_of_le (h : s ≤ s') : 𝗕 Γ s ⪯ 𝗕 Γ s' :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_CollectionOnPrenexHierarchy_of_le h

lemma CollectionOnPrenexHierarchy_weakerThan_of_lt (h : s < s') : 𝗕 Γ s ⪯ 𝗕 Γ' s' :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_CollectionOnPrenexHierarchy_of_lt (Γ' := Γ') h

lemma CollectionOnPrenexHierarchy_zero_eq (Γ Γ' : Polarity) : 𝗕 Γ 0 = 𝗕 Γ' 0 := by
  have : ℬ[<, ℒₒᵣ].PrenexHierarchy (ξ := ℕ) (n := 2) Γ 0 = ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' 0 :=
    funext fun _ ↦ propext <|
      Bounding.PrenexHierarchy.zero_iff_bounded.trans Bounding.PrenexHierarchy.zero_iff_bounded.symm
  simp [CollectionOnPrenexHierarchy, this]

lemma BSigmaZero_eq_BPiZero : 𝗕𝚺 0 = 𝗕𝚷 0 :=
  CollectionOnPrenexHierarchy_zero_eq 𝚺 𝚷

lemma CollectionOnPrenexHierarchy_weakerThan_BSigma_succ (Γ : Polarity) (s : ℕ) :
    𝗕 Γ s ⪯ 𝗕𝚺 (s + 1) :=
  CollectionOnPrenexHierarchy_weakerThan_of_lt (Nat.lt_succ_self s)

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝗡𝗗 Γ s :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦
    models_IOpen_of_models_InductionOnPrenexHierarchy (Γ := Γ) (s := s)

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝚺₀ := inferInstance

instance : 𝗜𝚺₀ ⪯ 𝗜𝚺₁ := ISigma_weakerThan_of_le (by decide)

instance : 𝗜𝚺⁺₀ ⪯ 𝗜𝚺 s :=
  (Entailment.WeakerThan.ofSubset IBroadSigmaZero_subset_ISigmaZero).trans
    (ISigma_weakerThan_of_le (Nat.zero_le s))

instance ISigmaZero_equiv_IBroadSigmaZero : 𝗜𝚺₀ ≊ 𝗜𝚺⁺₀ :=
  Entailment.Equiv.antisymm ⟨inferInstance, inferInstance⟩

end

lemma models_succInd (φ : ArithmeticSemiformula ℕ 1) : ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := by
  suffices
    ∀ f : ℕ → ℕ,
    φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) → ∀ x, φ.Eval ![x] f by
    simpa [Semiformula.eval_univCl, succInd, models_iff, Matrix.constant_eq_singleton,
        Semiformula.eval_substs]
  intro e hzero hsucc x; induction x with
  | zero => exact hzero
  | succ x ih => exact hsucc x ih

instance models_ISigma (Γ s) : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Semantics.ModelsSet.union_iff, PeanoMinus.instModelsSetStrucORingSentenceStrNat,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, _, hψ⟩ => hψ ▸ this φ)

instance models_IBroadSigma (Γ s) : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Semantics.ModelsSet.union_iff, PeanoMinus.instModelsSetStrucORingSentenceStrNat,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, _, hψ⟩ => hψ ▸ this φ)

instance models_ISigmaZero : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := inferInstance

instance models_ISigmaOne : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance

instance models_IBroadSigmaOne : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁ := inferInstance

instance models_Peano : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Peano, Semantics.ModelsSet.union_iff, PeanoMinus.instModelsSetStrucORingSentenceStrNat,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, _, hψ⟩ => hψ ▸ this φ)

instance sigmaOneSound_IBroadSigmaOne : 𝗜𝚺⁺₁.SoundOnHierarchy 𝚺 1 := inferInstance

instance sigmaOneSound_Peano : 𝗣𝗔.SoundOnHierarchy 𝚺 1 := inferInstance

instance : Entailment.Consistent (𝗜𝗡𝗗 Γ s) := (𝗜𝗡𝗗 Γ s).consistent_of_sound (Eq ⊥) rfl

instance : Entailment.Consistent (𝗜𝗡𝗗⁺ Γ s) := (𝗜𝗡𝗗⁺ Γ s).consistent_of_sound (Eq ⊥) rfl

instance : Entailment.Consistent 𝗣𝗔 := 𝗣𝗔.consistent_of_sound (Eq ⊥) rfl

instance : 𝗣𝗔 ⪯ 𝗧𝗔 := inferInstance

instance (T : ArithmeticTheory) [𝗣𝗔⁻ ⪯ T] : 𝗥₀ ⪯ T :=
  have : 𝗥₀ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺₀ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺₀ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺⁺₁ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺⁺₁ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗣𝗔 := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T U : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] : 𝗜𝚺₁ ⪯ T ∪ U :=
  Entailment.WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ T) inferInstance

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Collection.Basic (from Foundation/FirstOrder/Arithmetic/Collection/Basic.lean) -/


/-!
# Collection in models, and `𝗕𝚺 (s + 1)` below `𝗜𝚺⁺ (s + 1)`

Collection for a definable relation in a model of a collection scheme, the converse passage from
collection to a model of the scheme, and the collection available in a model of `𝗜𝚺⁺ (s + 1)`.

## References

- [HP98]
- [Bus98]
-/

section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {R : V → V → Prop}
         {Γ : Polarity} {s : ℕ}

namespace CollectionScheme

variable {C : ArithmeticSemiformula ℕ 2 → Prop} [V↓[ℒₒᵣ] ⊧* CollectionScheme C]

private lemma collection_eval {φ : ArithmeticSemiformula ℕ 2} (hφ : C φ) (e : ℕ → V) (a : V) :
    (∀ x < a, ∃ y, φ.Eval ![x, y] e) → ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x, y] e := by
  have h : V↓[ℒₒᵣ] ⊧ .univCl (collectionAxiom φ) :=
    Theory.models (T := CollectionScheme C) V (by simpa using mem_CollectionScheme_of_mem hφ);
  revert e a;
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
    Semiformula.eval_bexsLT, Semiformula.eval_substs] using h;

lemma collection {R : V → V → Prop}
    (hR : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 2, C φ ∧ ∀ x y, R x y ↔ φ.Eval ![x, y] e)
    (a : V) (h : ∀ x < a, ∃ y, R x y) : ∃ b, ∀ x < a, ∃ y < b, R x y := by
  obtain ⟨e, φ, hφ, hiff⟩ := hR;
  apply collection_eval hφ e a ?_ |>.imp;
  · grind;
  · grind;

end CollectionScheme

lemma CollectionScheme.models_of_collection
  (H : ∀ {R : V → V → Prop}, Γᴬ_[s].DefinableRel R →
      ∀ a, (∀ x < a, ∃ y, R x y) → ∃ b, ∀ x < a, ∃ y < b, R x y) :
  V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s) := by
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ e : ℕ → V, ∀ a : V,
      (∀ x < a, ∃ y, φ.Eval ![x, y] e) → ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x, y] e by
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
      Semiformula.eval_bexsLT, Semiformula.eval_substs] using this;
  intro e a;
  exact H (Bounding.definableRel_of_hierarchy hφ e) a;

namespace CollectionOnPrenexHierarchy

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s]

instance models_CollectionScheme : V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) :=
  models_of_subtheory ‹_›

lemma collection (hR : PrenexDefinableRel Γ s R) (a : V)
    (h : ∀ x < a, ∃ y, R x y) : ∃ b, ∀ x < a, ∃ y < b, R x y := by
  obtain ⟨e, φ, hφ, hiff⟩ := hR.exists_eval_iff;
  apply CollectionScheme.collection ⟨e, φ, hφ, fun x y ↦ by simpa using hiff ![x, y]⟩ a h;

end CollectionOnPrenexHierarchy

section standardModel

/-! ### The standard model -/

instance models_CollectionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) : ℕ↓[ℒₒᵣ] ⊧* 𝗕 Γ s := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · infer_instance;
  · apply models_of_ss
      (CollectionScheme.models_of_collection ?_)
      (CollectionScheme_subset (·.hierarchy));
    intro R _ a h;
    choose! g hg using h;
    use (Finset.range a).sup g + 1;
    intro x hx;
    use g x;
    and_intros;
    · exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hx));
    · exact hg x hx;

instance {Γ : Polarity} {s : ℕ} : Consistent (𝗕 Γ s) := (𝗕 Γ s).consistent_of_sound (Eq ⊥) rfl

end standardModel

section BSigma_ISigma

/-! ### `𝗕𝚺 (s + 1)` below `𝗜𝚺⁺ (s + 1)` -/

variable {s : ℕ}

lemma IBroadSigma.collection [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(s + 1)] {R : V → V → Prop}
    (hR : 𝚺ᴬ_[s + 1].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (s := s + 1);
  have key : ∀ y : V, ∃ b, ∀ x < y, x < a → ∃ u < b, R x u := by
    apply InductionOnHierarchy.succ_induction_sigma 𝚺 (s + 1)
      (P := fun y ↦ ∃ b, ∀ x < y, x < a → ∃ u < b, R x u)
      (hP := by aesop (config := { terminal := true }));
    · use 0;
      simp;
    · rintro y ⟨b, hb⟩;
      rcases lt_or_ge y a with hya | hya;
      · obtain ⟨u₀, hu₀⟩ := h y hya;
        use max b (u₀ + 1);
        intro x hx _;
        rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
        · obtain ⟨u, hu, hRu⟩ := hb x hx (lt_trans hx hya);
          exact ⟨u, lt_of_lt_of_le hu (le_max_left b (u₀ + 1)), hRu⟩;
        · exact ⟨u₀, lt_of_lt_of_le (lt_add_one u₀) (le_max_right b (u₀ + 1)), hu₀⟩;
      · use b;
        intro x hx hxa;
        rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
        · exact hb x hx hxa;
        · exact absurd hxa (not_lt.mpr hya);
  obtain ⟨b, hb⟩ := key (a + 1);
  use b;
  intro x hx;
  exact hb x (lt_trans hx (lt_add_one a)) hx;

instance IBroadSigma.models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(s + 1)] : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (s + 1) := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · exact models_of_ss inferInstance (ISigmaZero_subset_IBroadSigma (s := s + 1));
  · exact models_of_ss
      (CollectionScheme.models_of_collection (Γ := 𝚺) IBroadSigma.collection)
      (CollectionScheme_subset (·.hierarchy));

@[instance]
theorem BSigma_weakerThan_IBroadSigma : 𝗕𝚺 (s + 1) ⪯ 𝗜𝚺⁺ (s + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

@[instance]
theorem BSigma_weakerThan_IBroadSigma_succ : 𝗕𝚺 s ⪯ 𝗜𝚺⁺ (s + 1) :=
  WeakerThan.trans (CollectionOnPrenexHierarchy_weakerThan_of_le (by omega))
    BSigma_weakerThan_IBroadSigma

@[instance]
theorem BSigma_weakerThan_Peano : 𝗕𝚺 s ⪯ 𝗣𝗔 :=
  WeakerThan.trans BSigma_weakerThan_IBroadSigma_succ (inferInstance : 𝗜𝚺⁺ (s + 1) ⪯ 𝗣𝗔)

end BSigma_ISigma

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Prenex (from Foundation/FirstOrder/Arithmetic/Prenex.lean) -/


/-!
# Prenex normal form for the arithmetical hierarchy

For `𝗕𝚺 s ⪯ T`, every `ℬ[<, ℒₒᵣ].Hierarchy Γ s` formula `φ` is `T`-provably
equivalent to `φ₀.toPrenex Γ s` for some `φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s)`.

## References

- [HP98]
-/

section

open FFL

namespace FFL.FirstOrder

namespace Arithmetic

private abbrev PrenexBase : ℕ → ArithmeticTheory
  | 0     => 𝗜𝚺₀
  | s + 1 => 𝗕𝚷 s

private lemma models_PrenexBase_of_models_CollectionOnPrenexHierarchy {V : Type*} [ORingStructure V]
    (Γ : Polarity) (s : ℕ) [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s] : V↓[ℒₒᵣ] ⊧* PrenexBase s :=
  match s, h with
  | 0, h => models_of_ss h Set.subset_union_left
  | s + 1, h => models_CollectionOnPrenexHierarchy_of_lt (h := h) (Nat.lt_succ_self s)

end Arithmetic

namespace Bounding.Prenex

open Arithmetic

variable {Γ : Polarity} {s : ℕ} {ξ : Type*} {n : ℕ}
variable {V : Type*} [ORingStructure V] {f : ξ → V}

mutual

def ball : {Γ : Polarity} → {s n : ℕ} →
    ArithmeticSemiterm ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .ball rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (ball (Rew.bShift u)
        (bexs (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1]) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(bexs u (∼φ))
termination_by Γ s n _u _φ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def bexs : {Γ : Polarity} → {s n : ℕ} →
    ArithmeticSemiterm ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .bexs rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (bexs (Rew.bShift u) (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(ball u (∼φ))
termination_by Γ s n _u _φ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end


@[simp]
lemma ball_zero {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 1)} :
  (Prenex.ball (u) φ) = ⟨⟨_, .ball rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩ := by
  simp [ball]

lemma ball_succ_sigma {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)} :
  (Prenex.ball (u) φ) =
    (Prenex.ball (Rew.bShift u) (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma := by
  rw [ball]

lemma ball_succ_pi {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)} :
  (Prenex.ball (u) φ) = ∼(Prenex.bexs (u) (∼φ)) := by
  rw [ball]


@[simp]
lemma bexs_zero {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 1)} :
  (Prenex.bexs (u) φ) = ⟨⟨_, .bexs rfl (Rew.bShift_positive u) φ.matrix.bounded⟩⟩ := by
  simp [bexs]

lemma bexs_succ_sigma {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)} :
  (Prenex.bexs (u) φ) =
    (Prenex.bexs (Rew.bShift u) (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ))))).sigma := by
  rw [bexs]

lemma bexs_succ_pi {u : ArithmeticSemiterm ξ n} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)} :
  (Prenex.bexs (u) φ) = ∼(Prenex.ball (u) (∼φ)) := by
  rw [bexs]


mutual

def and : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .and φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ =>
      (and (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))
           (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (ψ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(or (∼φ) (∼ψ))
termination_by Γ s n φ ψ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def or : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .or φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ => (or φ.sigmaInv ψ.sigmaInv).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(and (∼φ) (∼ψ))
termination_by Γ s n φ ψ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

instance : HWedge (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n)
    (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) := ⟨and⟩
instance : HVee (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n)
    (ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) := ⟨or⟩

@[simp]
lemma and_zero {φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ n} :
    (φ ⋏ ψ) = ⟨⟨_, .and φ.matrix.bounded ψ.matrix.bounded⟩⟩ := by
  change and φ ψ = _
  simp [and]

lemma and_succ_sigma {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n} :
  (φ ⋏ ψ) = ((Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ))))) ⋏
    (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (ψ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))).sigma := by
  change and φ ψ = _
  rw [and]; rfl

lemma and_succ_pi {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n} : (φ ⋏ ψ) = ∼(∼φ ⋎ ∼ψ) := by
  change and φ ψ = _
  rw [and]; rfl


@[simp]
lemma or_zero {φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ n} :
    (φ ⋎ ψ) = ⟨⟨_, .or φ.matrix.bounded ψ.matrix.bounded⟩⟩ := by
  change or φ ψ = _
  simp [or]

lemma or_succ_sigma {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n} :
    (φ ⋎ ψ) = (φ.sigmaInv ⋎ ψ.sigmaInv).sigma := by
  change or φ ψ = _
  rw [or]; rfl

lemma or_succ_pi {φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n} : (φ ⋎ ψ) = ∼(∼φ ⋏ ∼ψ) := by
  change or φ ψ = _
  rw [or]; rfl

private lemma models_bexs_witness [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (hb : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
      (e : Fin m → V),
      Semiformula.Eval e f (Prenex.bexs (u) φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val)
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) (x w : V) (e : Fin n → V) :
    Semiformula.Eval (x :> w :> e) f
        (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ))))).val
      ↔ ∃ y ≤ w, Semiformula.Eval (y :> x :> e) f φ.sigmaInv.val := by
  simp [hb, Semiformula.eval_insert2, Arithmetic.lt_succ_iff_le, -Semiformula.eval_substs];

mutual

private theorem models_ball :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (u : ArithmeticSemiterm ξ n) →
      (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)) → (e : Fin n → V) →
    Semiformula.Eval e f (Prenex.ball (u) φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val
  | _, 0, _, _, u, φ, e => by
    simp [ball_zero, Prenex.val, Semiformula.eval_ball];
  | 𝚺, s + 1, _, _, u, φ, e => by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have iha : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (Prenex.ball (u) φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_ball u φ e;
    have ihb : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (Prenex.bexs (u) φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    rw [ball_succ_sigma (u := u) (φ := φ), models_sigma];
    simp only [iha (Rew.bShift u), Semiterm.val_bShift, models_bexs_witness ihb φ,
      models_sigmaInv φ];
    constructor;
    · rintro ⟨w, hw⟩ x hx;
      obtain ⟨y, -, hy⟩ := hw x hx;
      exact ⟨y, hy⟩;
    · intro h;
      exact (CollectionOnPrenexHierarchy.collection 𝚷 s
        (.of_prenexHierarchy φ.sigmaInv.val_prenexHierarchy e f) (u.val e f) h).imp
        fun b hb x hx ↦ (hb x hx).imp fun y hy ↦ ⟨le_of_lt hy.1, hy.2⟩;
  | 𝚷, s + 1, _, _, u, φ, e => by
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (Prenex.bexs (u) φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    have hthis : Semiformula.Eval e f (Prenex.bexs (u) (∼φ)).val ↔
        ∃ x < u.val e f, Semiformula.Eval (x :> e) f (∼φ).val := ih u (∼φ) e;
    have hval : (Prenex.ball (u) φ).val = ∼(Prenex.bexs (u) (∼φ)).val := by
      rw [ball_succ_pi (u := u) (φ := φ)];
      exact val_neg (Prenex.bexs (u) (∼φ));
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

private theorem models_bexs :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (u : ArithmeticSemiterm ξ n) →
      (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)) → (e : Fin n → V) →
    Semiformula.Eval e f (Prenex.bexs (u) φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val
  | _, 0, _, _, u, φ, e => by
    simp [bexs_zero, Prenex.val, Semiformula.eval_bexs];
  | 𝚺, s + 1, n, _, u, φ, e => by
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (Prenex.bexs (u) φ).val ↔ ∃ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_bexs u φ e;
    have hswap : ∀ x b : V,
        Semiformula.Eval (x :> b :> e) f
            (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ)))).val ↔
          Semiformula.Eval (b :> x :> e) f φ.sigmaInv.val := by
      intro x b;
      rw [val_rew, Semiformula.eval_substs];
      congr!;
      exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;
    rw [bexs_succ_sigma (u := u) (φ := φ), models_sigma];
    simp only [ih, Semiterm.val_bShift, hswap, models_sigmaInv φ];
    grind;
  | 𝚷, s + 1, _, _, u, φ, e => by
    have ih : ∀ {m : ℕ} (u : ArithmeticSemiterm ξ m) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (m + 1))
        (e : Fin m → V),
        Semiformula.Eval e f (Prenex.ball (u) φ).val ↔ ∀ x < u.val e f, Semiformula.Eval (x :> e) f φ.val :=
      fun u φ e => models_ball u φ e;
    have hthis : Semiformula.Eval e f (Prenex.ball (u) (∼φ)).val ↔
        ∀ x < u.val e f, Semiformula.Eval (x :> e) f (∼φ).val := ih u (∼φ) e;
    have hval : (Prenex.bexs (u) φ).val = ∼(Prenex.ball (u) (∼φ)).val := by
      rw [bexs_succ_pi (u := u) (φ := φ)];
      exact val_neg (Prenex.ball (u) (∼φ));
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

mutual

private theorem models_and :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) → (e : Fin n → V) →
    Semiformula.Eval e f (φ ⋏ ψ).val ↔ Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val
  | _, 0, _, _, φ, ψ, e => by
    simp [and_zero, Prenex.val];
  | 𝚺, s + 1, n, _, φ, ψ, e => by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have iha : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋏ ψ).val ↔
          Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_and φ ψ e;
    rw [and_succ_sigma (φ := φ) (ψ := ψ), models_sigma];
    have hbexs : ∀ (χ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n) (z : V),
        Semiformula.Eval (z :> e) f
            (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (χ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ))))).val ↔
          ∃ x ≤ z, Semiformula.Eval (x :> e) f χ.sigmaInv.val := by
      intro χ z;
      rw [models_bexs];
      simp [Semiformula.eval_insert1, Arithmetic.lt_succ_iff_le, -Semiformula.eval_substs];
    simp only [iha, models_sigmaInv φ, models_sigmaInv ψ, hbexs];
    constructor;
    · rintro ⟨z, ⟨x, -, hx⟩, ⟨y, -, hy⟩⟩;
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩;
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩;
      exact ⟨max x y, ⟨x, le_max_left x y, hx⟩, ⟨y, le_max_right x y, hy⟩⟩;
  | 𝚷, s + 1, _, _, φ, ψ, e => by
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋎ ψ).val ↔
          Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_or φ ψ e;
    have hthis : Semiformula.Eval e f (∼φ ⋎ ∼ψ).val ↔
        Semiformula.Eval e f (∼φ).val ∨ Semiformula.Eval e f (∼ψ).val := ih (∼φ) (∼ψ) e;
    have hval : (φ ⋏ ψ).val = ∼(∼φ ⋎ ∼ψ).val := by
      rw [and_succ_pi (φ := φ) (ψ := ψ)];
      exact val_neg (∼φ ⋎ ∼ψ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

private theorem models_or :
    {Γ : Polarity} → {s n : ℕ} → [V↓[ℒₒᵣ] ⊧* PrenexBase s] →
      (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) → (e : Fin n → V) →
    Semiformula.Eval e f (φ ⋎ ψ).val ↔ Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val
  | _, 0, _, _, φ, ψ, e => by
    simp [or_zero, Prenex.val];
  | 𝚺, s + 1, _, _, φ, ψ, e => by
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 s ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋎ ψ).val ↔
          Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_or φ ψ e;
    rw [or_succ_sigma (φ := φ) (ψ := ψ), models_sigma];
    simp only [ih, models_sigmaInv φ, models_sigmaInv ψ, exists_or];
  | 𝚷, s + 1, _, _, φ, ψ, e => by
    have ih : ∀ {m : ℕ} (φ ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ m) (e : Fin m → V),
        Semiformula.Eval e f (φ ⋏ ψ).val ↔
          Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val :=
      fun φ ψ e => models_and φ ψ e;
    have hthis : Semiformula.Eval e f (∼φ ⋏ ∼ψ).val ↔
        Semiformula.Eval e f (∼φ).val ∧ Semiformula.Eval e f (∼ψ).val := ih (∼φ) (∼ψ) e;
    have hval : (φ ⋎ ψ).val = ∼(∼φ ⋏ ∼ψ).val := by
      rw [or_succ_pi (φ := φ) (ψ := ψ)];
      exact val_neg (∼φ ⋏ ∼ψ);
    rw [hval];
    grind [val_neg, LogicalConnective.Prop.neg_eq];
termination_by Γ s _ _ _ _ _ => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

def exs (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n :=
  (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma

def all (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n := ∼(exs (∼φ))

local prefix:64 "∃' " => Prenex.exs
local prefix:64 "∀' " => Prenex.all

private lemma models_exs [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s] (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1))
    (e : Fin n → V) :
    Semiformula.Eval e f (∃' φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
  rw [exs, models_sigma];
  have hβeval : ∀ z : V,
      Semiformula.Eval (z :> e) f
        (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])) (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).val ↔
        ∃ y ≤ z, Semiformula.Eval (y :> z :> e) f
          (Prenex.bexs ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1])) (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ))))).val := by
    intro z;
    rw [models_bexs];
    simp [Arithmetic.lt_succ_iff_le];
  simp only [hβeval, models_bexs_witness models_bexs φ, models_sigmaInv φ];
  constructor;
  · rintro ⟨z, y, -, x, -, hx⟩;
    exact ⟨y, x, hx⟩;
  · rintro ⟨y, x, hx⟩;
    exact ⟨max x y, y, le_max_right x y, x, le_max_left x y, hx⟩;

private lemma models_all [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s] (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1))
    (e : Fin n → V) :
    Semiformula.Eval e f (∀' φ).val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  have hthis : Semiformula.Eval e f (∃' ∼φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f (∼φ).val :=
    models_exs (∼φ) e;
  have hval : (∀' φ).val = ∼(∃' ∼φ).val := by
    unfold all;
    exact val_neg (∃' ∼φ);
  rw [hval];
  grind [val_neg, LogicalConnective.Prop.neg_eq];

theorem models_exists_prenex {Γ Γ' : Polarity} {s n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n,
    ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s],
      ∀ (e : Fin n → V) (f : ξ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f φ'.val := by
  suffices h' : ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n,
      ∀ (V : Type _) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PrenexBase s],
        ∀ (e : Fin n → V) (f : ξ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f φ'.val by
    obtain ⟨φ', hφ'⟩ := h';
    use φ';
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy Γ' s;
    exact hφ' V e f;
  induction h with
  | @bounded Γ s n φ h =>
    use ofΔ₀ ⟨φ, h⟩ Γ s;
    intro V _ _ e f;
    exact (models_ofΔ₀ ⟨φ, h⟩ e).symm;
  | and _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    use φ' ⋏ ψ';
    intro V _ _ e f;
    grind [models_and φ' ψ' e, LogicalConnective.Prop.and_eq];
  | or _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    use φ' ⋎ ψ';
    intro V _ _ e f;
    grind [models_or φ' ψ' e, LogicalConnective.Prop.or_eq];
  | ball hR pos _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    use Prenex.ball (u) φ';
    intro V _ _ e f;
    rw [models_ball u φ' e, Semiformula.eval_ball];
    exact forall_congr' fun x => (imp_congr Iff.rfl (hφ' V (x :> e) f)).trans (by simp);
  | bexs hR pos _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    use Prenex.bexs (u) φ';
    intro V _ _ e f;
    rw [models_bexs u φ' e, Semiformula.eval_bexs];
    exact exists_congr fun x => (and_congr Iff.rfl (hφ' V (x :> e) f)).trans (by simp);
  | @exs s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use ∃' φ';
    intro V _ _ e f;
    rw [models_exs φ' e, Semiformula.eval_ex];
    exact exists_congr fun x => hφ' V (x :> e) f;
  | @all s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use ∀' φ';
    intro V _ _ e f;
    rw [models_all φ' e, Semiformula.eval_all];
    exact forall_congr' fun x => hφ' V (x :> e) f;
  | @sigma s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use φ'.sigma;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    rw [models_sigma φ' e, Semiformula.eval_ex];
    exact exists_congr fun x => hφ' V (x :> e) f;
  | @pi s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use φ'.pi;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase s := models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 s;
    rw [models_pi φ' e, Semiformula.eval_all];
    exact forall_congr' fun x => hφ' V (x :> e) f;
  | @dummy_sigma s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use (∀' φ').altUp;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase (s + 1) :=
      models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 (s + 1);
    exact Semiformula.eval_all.trans
      ((forall_congr' fun x => hφ' V (x :> e) f).trans
        ((models_all φ' e).symm.trans (models_altUp (∀' φ') e).symm));
  | @dummy_pi s n φ _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    use (∃' φ').altUp;
    intro V _ _ e f;
    have : V↓[ℒₒᵣ] ⊧* PrenexBase (s + 1) :=
      models_PrenexBase_of_models_CollectionOnPrenexHierarchy 𝚷 (s + 1);
    exact Semiformula.eval_ex.trans
      ((exists_congr fun x => hφ' V (x :> e) f).trans
      ((models_exs φ' e).symm.trans (models_altUp (∃' φ') e).symm));

end Bounding.Prenex

namespace Bounding.Hierarchy

open Arithmetic

variable {Γ : Polarity} {s n : ℕ}

noncomputable def prenex {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n :=
  (Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose

lemma provable_prenex (T : ArithmeticTheory) [𝗕𝚺s ⪯ T] {φ : ArithmeticSemisentence n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : T ⊢ ∀¹* (φ 🡘 h.prenex.val) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (s := s);
  apply provable_iff_of_models_iff.{0};
  intro V _ _ e;
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 s := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T);
  exact (Prenex.models_exists_prenex (Γ' := 𝚺) h).choose_spec V e Empty.elim;

end Bounding.Hierarchy

namespace Arithmetic

section

variable {Γ : Polarity} {s : ℕ} (T : ArithmeticTheory) [𝗕𝚺s ⪯ T]
         {n : ℕ} {φ : ArithmeticSemisentence n}

theorem exists_prenex_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].Prenex Γ s Empty n, T ⊢ ∀¹* (φ 🡘 φ'.val) := ⟨_, h.provable_prenex T⟩

theorem exists_matrix_provable (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s), T ⊢ ∀¹* (φ 🡘 φ₀.val.toPrenex Γ s) := by
  obtain ⟨_, hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨_, by simpa [Bounding.Prenex.val] using hφ'⟩;

theorem exists_prenexHierarchy_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ ψ : ArithmeticSemisentence n, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ ∧ T ⊢ ∀¹* (φ 🡘 ψ) := by
  obtain ⟨φ', hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨φ'.val, Bounding.Prenex.val_prenexHierarchy, hφ'⟩;

end

lemma PrenexDefinable.of_definable {V : Type*} [ORingStructure V] {Γ Γ' : Polarity} {s k : ℕ}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s] {P : (Fin k → V) → Prop} (hP : Γᴬ_[s].Definable P) :
    PrenexDefinable Γ s P := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨θ, hθ⟩ := Bounding.Prenex.models_exists_prenex (Γ' := Γ') φ.polarity_prop;
  exact ⟨θ.val, Bounding.Prenex.val_prenexHierarchy, fun v ↦ (hθ V v id).symm.trans hφ.iff⟩;

end Arithmetic

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Collection.Equiv (from Foundation/FirstOrder/Arithmetic/Collection/Equiv.lean) -/


/-!
# Equivalences between the collection schemata

Collection for the definable relations of a model of `𝗕 Γ s`, the collapse `𝗕⁺ Γ s ≊ 𝗕 Γ s`, the
equivalence `𝗕𝚺 (s + 1) ≊ 𝗕𝚷 s`, and `𝗜𝚺⁺ s` from `𝗕𝚺 (s + 1)`.

## References

- [HP98]
- [Bus98]
-/

section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

open Bounding.HierarchySymbol

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {s : ℕ} {k : ℕ}

section BroadHierarchy

/-! ### Collection for the broad hierarchy -/

lemma CollectionOnPrenexHierarchy.collection_of_definable {Γ : Polarity} [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s]
    {R : V → V → Prop} (hR : Γᴬ_[s].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y :=
  CollectionOnPrenexHierarchy.collection Γ s (PrenexDefinable.of_definable (Γ' := Γ) hR) a h

instance CollectionOnPrenexHierarchy.models_CollectionOnHierarchy {Γ : Polarity}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗕⁺ Γ s := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s) Set.subset_union_left;
  · exact CollectionScheme.models_of_collection CollectionOnPrenexHierarchy.collection_of_definable;

/-- - [Bus98, pp. 84-85] -/
theorem CollectionOnHierarchy_equiv_CollectionOnPrenexHierarchy {Γ : Polarity} {s : ℕ}
  : 𝗕⁺ Γ s ≊ 𝗕 Γ s := Equiv.antisymm ⟨
    weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance,
    CollectionOnPrenexHierarchy_weakerThan_CollectionOnHierarchy Γ s
  ⟩

end BroadHierarchy

section BSigma_succ_BPi

/-! ### `𝗕𝚺 (s + 1)` and `𝗕𝚷 s` -/

private lemma definable_swap {ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]}
    {Q : (Fin (k + 2) → V) → Prop}
    (hQ : ℌ.Definable Q) :
    ℌ.Definable fun u : Fin (k + 2) → V ↦
      Q (u (0 : Fin (k + 1)).succ :> u 0 :> fun i : Fin k ↦ u i.succ.succ) :=
  (hQ.retraction ((0 : Fin (k + 1)).succ :> 0 :> fun i : Fin k ↦ i.succ.succ)).of_iff fun u ↦
    Iff.of_eq <| congrArg Q <| funext fun i ↦ by
      cases i using Fin.cases with
      | zero => simp;
      | succ i => cases i using Fin.cases <;> simp;

private structure MonotoneWitness (P : (Fin k → V) → Prop)
    (Q : (Fin (k + 1) → V) → Prop) : Prop where
  monotone : ∀ e v v', v ≤ v' → Q (v :> e) → Q (v' :> e)
  iff : ∀ e, P e ↔ ∃ v, Q (v :> e)

variable [V↓[ℒₒᵣ] ⊧* 𝗕𝚷s]

private lemma exists_monotoneWitness {P : (Fin k → V) → Prop} (hP : 𝚺ᴬ_[s + 1].Definable P) :
  ∃ Q : (Fin (k + 1) → V) → Prop, 𝚷ᴬ_[s].Definable Q ∧ MonotoneWitness P Q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  induction k, P, hP using Definable.arithmetic_sigma_succ_induction with
  | @pi k P hP =>
    use fun w ↦ P (w ·.succ);
    and_intros;
    · exact hP.retraction Fin.succ;
    · constructor <;> simp;
  | @and k P₁ P₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hM₁⟩ := ih₁;
    obtain ⟨Q₂, hQ₂, hM₂⟩ := ih₂;
    use fun w ↦ Q₁ w ∧ Q₂ w;
    and_intros;
    · exact .and hQ₁ hQ₂;
    · constructor;
      · intro e v v' hv h;
        exact ⟨hM₁.monotone e v v' hv h.1, hM₂.monotone e v v' hv h.2⟩;
      · intro e;
        constructor;
        · rintro ⟨h₁, h₂⟩;
          obtain ⟨v₁, hv₁⟩ := (hM₁.iff e).mp h₁;
          obtain ⟨v₂, hv₂⟩ := (hM₂.iff e).mp h₂;
          use max v₁ v₂;
          and_intros;
          · exact hM₁.monotone _ _ _ (by grind) hv₁;
          · exact hM₂.monotone _ _ _ (by grind) hv₂;
        · rintro ⟨v, h₁, h₂⟩;
          exact ⟨(hM₁.iff e).mpr ⟨v, h₁⟩, (hM₂.iff e).mpr ⟨v, h₂⟩⟩;
  | @or k P₁ P₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hM₁⟩ := ih₁;
    obtain ⟨Q₂, hQ₂, hM₂⟩ := ih₂;
    use fun w ↦ Q₁ w ∨ Q₂ w;
    and_intros;
    · exact .or hQ₁ hQ₂;
    · constructor;
      · intro e v v' hv h;
        exact h.imp (hM₁.monotone e v v' hv) (hM₂.monotone e v v' hv);
      · intro e;
        simp only [hM₁.iff, hM₂.iff, exists_or];
  | @ball k P t _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∀ x < t.val (w ·.succ) id, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff <|
        Definable.arithmetic_ball
        (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
        (definable_swap hQ) (Rew.bShift t);
      simp [Semiterm.val_bShift'];
    · constructor;
      · intro e v v' hv h x hx;
        exact hM.monotone (x :> e) v v' hv (h x hx);
      · intro e;
        constructor;
        · intro h;
          have hQe : 𝚷ᴬ_[s].DefinableRel fun x v : V ↦ Q (v :> x :> e) :=
            (Definable.retractiont (n := 2) hQ
              (#1 :> #0 :> fun i : Fin k ↦ (&(e i) : ArithmeticSemiterm V 2))).of_iff fun w ↦
              Iff.of_eq <| congrArg Q <| funext fun i ↦ by
                cases i using Fin.cases with
                | zero => simp;
                | succ i => cases i using Fin.cases <;> simp;
          obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hQe
            (t.val e id) fun x hx ↦ (hM.iff (x :> e)).mp (h x hx);
          use b;
          intro x hx;
          obtain ⟨v, hvb, hv⟩ := hb x hx;
          exact hM.monotone (x :> e) v b hvb.le hv;
        · rintro ⟨v, hv⟩ x hx;
          exact (hM.iff (x :> e)).mpr ⟨v, hv x hx⟩;
  | @bexs k P t _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∃ x < t.val (w ·.succ) id, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff
        (Definable.arithmetic_bexs
          (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
          (definable_swap hQ) (Rew.bShift t));
      intro w;
      simp [Semiterm.val_bShift'];
    · constructor;
      · intro e v v' hv h;
        obtain ⟨x, hx, hxv⟩ := h;
        exact ⟨x, hx, hM.monotone (x :> e) v v' hv hxv⟩;
      · intro e;
        constructor;
        · rintro ⟨x, hx, hxe⟩;
          obtain ⟨v, hv⟩ := (hM.iff (x :> e)).mp hxe;
          exact ⟨v, x, hx, hv⟩;
        · rintro ⟨v, x, hx, hxv⟩;
          exact ⟨x, hx, (hM.iff (x :> e)).mpr ⟨v, hxv⟩⟩;
  | @exs k P _ ih =>
    obtain ⟨Q, hQ, hM⟩ := ih;
    use fun w : Fin (k + 1) → V ↦ ∃ x < w 0, Q (w 0 :> x :> (w ·.succ));
    and_intros;
    · apply Definable.of_iff
        (Definable.arithmetic_bexs
          (P := fun (v : Fin (k + 1) → V) (x : V) ↦ Q (v 0 :> x :> (v ·.succ)))
          (definable_swap hQ) #0);
      simp;
    · constructor;
      · intro e v v' hv h;
        obtain ⟨x, hx, hxv⟩ := h;
        use x;
        and_intros;
        · exact lt_of_lt_of_le hx hv;
        · exact hM.monotone (x :> e) v v' hv hxv;
      · intro e;
        constructor;
        · rintro ⟨x, hxe⟩;
          obtain ⟨v, hv⟩ := (hM.iff (x :> e)).mp hxe;
          use max (x + 1) v, x;
          and_intros;
          · exact lt_of_lt_of_le (lt_add_one x) (le_max_left _ _);
          · exact hM.monotone (x :> e) v _ (le_max_right _ _) hv;
        · rintro ⟨v, x, -, hxv⟩;
          exact ⟨x, (hM.iff (x :> e)).mpr ⟨v, hxv⟩⟩;

lemma BPi.collection_sigma_succ {R : V → V → Prop}
    (hR : 𝚺ᴬ_[s + 1].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 𝚷 s);
  obtain ⟨Q, hQ, hM⟩ := exists_monotoneWitness hR;
  have hS : 𝚷ᴬ_[s].DefinableRel fun x v : V ↦ ∃ y < v, Q ![v, x, y] :=
    Definable.of_iff
    (Definable.arithmetic_bexs
      (P := fun (w : Fin 2 → V) (y : V) ↦ Q ![w 1, w 0, y])
      ((hQ.retraction ![2, 1, 0]).of_iff fun u ↦
        Iff.of_eq <| congrArg Q <| funext fun i ↦ by match i with | 0 | 1 | 2 => simp) #1)
    (by simp);
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hS a <| by
    intro x hx;
    obtain ⟨y, hy⟩ := h x hx;
    obtain ⟨v, hv⟩ := (hM.iff ![x, y]).mp (by simpa using hy);
    use max v (y + 1), y;
    and_intros;
    · exact lt_of_lt_of_le (lt_add_one y) (le_max_right v (y + 1));
    · exact hM.monotone ![x, y] v _ (le_max_left v (y + 1)) hv;
  use b;
  intro x hx;
  obtain ⟨v, hvb, y, hyv, hy⟩ := hb x hx;
  exact ⟨y, lt_trans hyv hvb, by simpa using (hM.iff ![x, y]).mpr ⟨v, hy⟩⟩;

instance BPi.models_BSigma_succ : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (s + 1) := by
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s) Set.subset_union_left;
  · exact models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚺) BPi.collection_sigma_succ)
      (CollectionScheme_subset (·.hierarchy));

lemma exists_pi_definableRel_iff {P : V → Prop} (hP : 𝚺ᴬ_[s + 1].DefinablePred P) :
  ∃ Q, 𝚷ᴬ_[s].DefinableRel Q ∧ ∀ x, P x ↔ ∃ w, Q x w := by
  obtain ⟨Q, hQ, hM⟩ := exists_monotoneWitness hP;
  use (fun x w ↦ Q ![w, x]);
  and_intros;
  · apply (hQ.retraction ![1, 0]).of_iff;
    intro;
    apply Iff.of_eq;
    apply congrArg Q;
    funext i;
    match i with | 0 | 1 => simp;
  · intro x;
    simpa using hM.iff ![x];

@[instance]
theorem BSigma_succ_weakerThan_BPi : 𝗕𝚺 (s + 1) ⪯ 𝗕𝚷 s :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

@[instance]
theorem BSigma_succ_equiv_BPi : 𝗕𝚺 (s + 1) ≊ 𝗕𝚷 s :=
  Equiv.antisymm ⟨inferInstance, CollectionOnPrenexHierarchy_weakerThan_BSigma_succ 𝚷 s⟩

end BSigma_succ_BPi

section ISigma_BSigma_succ

/-! ### `𝗜𝚺⁺ s` from `𝗕𝚺 (s + 1)` -/

variable {P : V → Prop} {Q R : V → V → Prop}

private lemma definablePred_lt_or_witness_below [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hQ : 𝚷ᴬ_[s].DefinableRel Q)
    (a b : V) : 𝚷ᴬ_[s].DefinablePred fun x ↦ a < x ∨ ∃ y < b, Q x y := by
  have h₁ : 𝚷ᴬ_[s].Definable fun v : Fin 1 → V ↦ a < v 0 :=
    .of_iff
      (Definable.retractiont (n := 1)
        (inferInstance : 𝚷ᴬ_[s].DefinableRel (LT.lt : V → V → Prop)) ![&a, #0])
      (by intro v; simp)
  have h₂ : 𝚷ᴬ_[s].Definable
      fun v : Fin 1 → V ↦ ∃ y < (&b : ArithmeticSemiterm V 1).val v id, Q (v 0) y := by
    apply Definable.arithmetic_bexs
    exact .of_iff (hQ.retraction ![1, 0]) (by intro w; simp)
  exact (h₁.or h₂).of_iff (by intro v; simp)

lemma succ_induction_of_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] [V↓[ℒₒᵣ] ⊧* 𝗕𝚷(s + 1)]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s);
  intro a;
  have hstep : 𝚷ᴬ_[s + 1].DefinableRel fun x w ↦ (¬∃ z, Q x z) ∨ Q (x + 1) w := by
    have hex : 𝚺ᴬ_[s + 1].DefinablePred fun x ↦ ∃ z, Q x z :=
      Definable.exs <|
        .of_iff ((hQ.of_lt (s := s + 1) (Γ := 𝚺) (by simp)).retraction ![1, 0]) (by intro w; simp);
    apply Definable.or
    · exact .of_iff (hex.notSigma.retraction ![0]) (by intro v; simp)
    · exact .of_iff (Definable.retractiont (n := 2)
        (hQ.of_lt (s := s + 1) (Γ := 𝚷) (by simp)) ![(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1]), #1]) (by intro v; simp);
  obtain ⟨v, hv⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hstep a <| by
      intro x _;
      by_cases hx : ∃ z, Q x z;
      · exact ((hPQ (x + 1)).mp (succ x ((hPQ x).mpr hx))).imp fun w hw ↦ by tauto;
      · exact ⟨0, by tauto⟩;
  obtain ⟨w₀, hw₀⟩ := (hPQ 0).mp zero;
  obtain ⟨b, hvb, hw₀b⟩ : ∃ b : V, v ≤ b ∧ w₀ < b :=
    ⟨max v (w₀ + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one w₀) (le_max_right _ _)⟩;
  have hbdd := definablePred_lt_or_witness_below hQ a b;
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 s hbdd;
    · right;
      exact ⟨w₀, hw₀b, hw₀⟩;
    · rintro x (hx | ⟨y, -, hy⟩);
      · left;
        exact lt_trans hx (lt_add_one x);
      · rcases lt_or_ge x a with hxa | hxa;
        · obtain ⟨z, hzv, hz | hz⟩ := hv x hxa;
          · exact absurd ⟨y, hy⟩ hz;
          · right;
            exact ⟨z, lt_of_lt_of_le hzv hvb, hz⟩;
        · left;
          exact lt_of_le_of_lt hxa (lt_add_one x);
  obtain hy | ⟨y, -, hy⟩ := key a;
  · exact absurd hy (lt_irrefl a);
  · exact (hPQ a).mpr ⟨y, hy⟩;

lemma models_IBroadSigma_of_models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s := by
  rename_i hn;
  induction s generalizing hn with
  | zero =>
    exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 1)
      (IBroadSigmaZero_subset_ISigmaZero.trans Set.subset_union_left);
  | succ s ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hn;
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (s + 1) := models_CollectionOnPrenexHierarchy_of_le (h := hn) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 (s + 1) := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega);
    suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1)) by
      apply Semantics.ModelsSet.union_iff.mpr;
      simp_all;
    apply Semantics.ModelsSet.setOf_iff.mpr;
    rintro _ ⟨φ, hφ, rfl⟩;
    suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f by
      simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
        Matrix.constant_eq_singleton];
    intro f;
    obtain ⟨Q, hQ, hiff⟩ := exists_pi_definableRel_iff
      (Bounding.definablePred_of_hierarchy hφ f);
    exact succ_induction_of_exists_pi hQ hiff;

lemma succ_induction_of_complementary_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hR : 𝚷ᴬ_[s].DefinableRel R) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (hPR : ∀ x, ¬P x ↔ ∃ w, R x w) (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s := models_IBroadSigma_of_models_BSigma_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s :=
    have : 𝗕𝚷 s ⪯ 𝗕𝚺 (s + 1) := CollectionOnPrenexHierarchy_weakerThan_BSigma_succ 𝚷 s
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1))
  intro a
  by_contra ha
  have hQR : 𝚷ᴬ_[s].DefinableRel fun x y ↦ Q x y ∨ R x y := .of_iff (hQ.or hR) (by intro v; simp)
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hQR (a + 1) <| by
    intro x _
    by_cases hx : P x
    · exact ((hPQ x).mp hx).imp fun w hw ↦ Or.inl hw
    · exact ((hPR x).mp hx).imp fun w hw ↦ Or.inr hw
  have h : ∀ x < a + 1, P x → ∃ y < b, Q x y := by
    intro x hx hPx
    obtain ⟨y, hy, hQy | hRy⟩ := hb x hx
    · exact ⟨y, hy, hQy⟩
    · exact absurd hPx ((hPR x).mpr ⟨y, hRy⟩)
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 s (definablePred_lt_or_witness_below hQ a b)
    · exact Or.inr (h 0 (lt_of_le_of_lt (by simp) (lt_add_one a)) zero)
    · rintro x (hx | ⟨y, -, hy⟩)
      · exact Or.inl (lt_trans hx (lt_add_one x))
      · rcases lt_or_ge a (x + 1) with hax | hax
        · exact Or.inl hax
        · exact Or.inr <|
            h (x + 1) (lt_of_le_of_lt hax (lt_add_one a)) (succ x ((hPQ x).mpr ⟨y, hy⟩))
  obtain hy | ⟨y, -, hy⟩ := key a
  · exact absurd hy (lt_irrefl a)
  · exact ha ((hPQ a).mpr ⟨y, hy⟩)

@[instance]
theorem IBroadSigma_weakerThan_BSigma_succ : 𝗜𝚺⁺ s ⪯ 𝗕𝚺 (s + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_IBroadSigma_of_models_BSigma_succ

end ISigma_BSigma_succ

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.LeastNumber.Basic (from Foundation/FirstOrder/Arithmetic/LeastNumber/Basic.lean) -/


/-!
# Equivalence of the least number schemes `𝗟𝚺⁺`, `𝗟𝚷⁺` with `𝗜𝚺⁺`

## References

- [HP98, Theorem I.2.4, Lemma I.2.8, Lemma I.2.12]
-/

section
namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

section models

variable {V : Type*} [ORingStructure V]

namespace LeastNumberScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* LeastNumberScheme C]

private lemma leastNumber_eval {φ : ArithmeticSemiformula ℕ 1} (hφ : C φ) (v : ℕ → V) :
    (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v := by
  have : V↓[ℒₒᵣ] ⊧ .univCl (leastNumber φ) :=
    Theory.models (T := LeastNumberScheme C) V (by simpa using mem_LeastNumberScheme_of_mem hφ);
  revert v;
  simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
    Matrix.constant_eq_singleton] using this;

lemma least_number {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧ ∀ x, P x ↔ φ.Eval ![x] e)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  rcases hP with ⟨e, φ, Cφ, hφ⟩;
  simpa [← hφ] using leastNumber_eval (V := V) Cφ e ⟨x, (hφ x).mp h⟩;

end LeastNumberScheme

namespace LeastNumberOnHierarchy

variable (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s]

instance : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s) :=
  models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›

lemma least_number {P : V → Prop} (hP : Γᴬ_[s].DefinablePred P) {x} (h : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z :=
  LeastNumberScheme.least_number (P := P) (C := ℬ[<, ℒₒᵣ].Hierarchy Γ s) (by
    classical
    rcases hP with ⟨φ, hp⟩;
    have : Inhabited V := Classical.inhabited_of_nonempty';
    use φ.val.enumerateFVar, (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val;
    and_intros;
    · simp;
    · intro x;
      simp [Semiformula.eval_rewriteMap, hp.df.iff]
  ) h

lemma succ_induction {P : V → Prop} (hP : Γ.altᴬ_[s].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›;
  have : V↓[ℒₒᵣ] ⊧* 𝗤 := models_of_subtheory this;
  by_contra! hcon;
  obtain ⟨a, ha⟩ := hcon;
  obtain ⟨y, hy, hmin⟩ := least_number Γ s (P := fun x ↦ ¬P x) (by
    apply Bounding.HierarchySymbol.Definable.not
    simpa [SigmaPiDelta.alt_coe];
  ) ha;
  push Not at hmin;
  obtain ⟨z, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <|
    show y ≠ 0 by
    rintro rfl;
    contradiction;
  apply hy;
  apply succ;
  apply hmin;
  apply lt_succ_iff_le.mpr;
  apply le_rfl;

lemma models_alt : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ.alt s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s›;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ.alt s) by
    simpa [InductionOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨‹_›, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ x, φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v;
  exact succ_induction Γ s (Bounding.definablePred_of_hierarchy hφ v);

end LeastNumberOnHierarchy

variable (s : ℕ)

lemma models_LeastNumberOnHierarchy_of_IBroadSigma (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] :
    V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s›;
  suffices V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ s) by
    simpa [LeastNumberOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨‹_›, this⟩;
  simp only [LeastNumberScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v ⟨x, hx⟩;
  exact InductionOnHierarchy.least_number Γ s
    (Bounding.definablePred_of_hierarchy hφ v) hx;

instance models_LBroadSigma_of_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺ s :=
  models_LeastNumberOnHierarchy_of_IBroadSigma 𝚺 s

instance models_LBroadPi_of_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗟𝚷⁺ s :=
  models_LeastNumberOnHierarchy_of_IBroadSigma 𝚷 s

instance models_IBroadPi_of_LBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺ s :=
  LeastNumberOnHierarchy.models_alt 𝚺 s

instance models_IBroadSigma_of_LBroadPi [V↓[ℒₒᵣ] ⊧* 𝗟𝚷⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ s :=
  LeastNumberOnHierarchy.models_alt 𝚷 s

end models

section theorems

theorem IBroadSigma_equiv_IBroadPi (s : ℕ) : 𝗜𝚺⁺ s ≊ 𝗜𝚷⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem LBroadSigma_equiv_IBroadSigma (s : ℕ) : 𝗟𝚺⁺ s ≊ 𝗜𝚺⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem LBroadPi_equiv_IBroadSigma (s : ℕ) : 𝗟𝚷⁺ s ≊ 𝗜𝚺⁺ s :=
  equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

end theorems

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Induction.Equiv (from Foundation/FirstOrder/Arithmetic/Induction/Equiv.lean) -/


/-!
# Induction over prenex formulas and over the broad hierarchy agree

`𝗜𝗡𝗗 Γ s` and `𝗜𝗡𝗗⁺ Γ s` are the same theory, and so are the least number schemata `𝗟 Γ s` and
`𝗟⁺ Γ s`.

## References

- [HP98, Theorem I.2.4, Lemma I.2.9, Lemma I.2.11, Lemma I.2.12(2)]
-/

section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {Γ : Polarity} {s k : ℕ}
         {P : V → Prop} {Q R : V → V → Prop}

/-! ### Prenex definitions of definable relations -/

/-- - [HP98, Lemma I.2.9] -/
lemma prenexDefinableRel_of_models_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hR : Γᴬ_[s].DefinableRel R) : PrenexDefinableRel Γ s R := by
  rcases s with _ | t;
  · obtain ⟨φ, hφ⟩ := hR;
    exact ⟨φ.val, Bounding.PrenexHierarchy.zero_iff.mpr
      (Bounding.Hierarchy.zero_iff (ℬ := ℬ[<, ℒₒᵣ]).mp φ.polarity_prop),
      fun v ↦ hφ.iff⟩;
  · have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (t + 1) := IBroadSigma.models_BSigma_succ;
    exact PrenexDefinable.of_definable (Γ' := 𝚺) hR;

/-! ### Successor induction over prenex formulas -/

lemma succ_induction_forall_sigma [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚺ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∀ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  obtain ⟨f, χ, hχ, hiff⟩ := (prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚺) hQ).exists_eval_iff;
  have hP : ∀ x, P x ↔ (∀¹ (χ ⇜ ![#1, #0])).Eval ![x] f := by
    intro x;
    rw [hPQ x, Semiformula.eval_all];
    refine forall_congr' fun w ↦
      Iff.trans (show Q x w ↔ χ.Eval ![x, w] f by simpa using hiff ![x, w]) ?_;
    simp [Semiformula.eval_substs];
  exact InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (s + 1))
    ⟨f, _, (hχ.rew _).all, hP⟩ zero succ;

/-- - [HP98, Lemma I.2.12(2)] -/
private lemma neg_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚺ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∀ w, Q x w)
    (nzero : ¬P 0) (nsucc : ∀ x, ¬P x → ¬P (x + 1)) : ∀ x, ¬P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 𝚷 (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V 𝚷 (s + 1);
  have : 𝚺ᴬ_[s].DefinableRel Q := hQ;
  by_contra A;
  obtain ⟨a, ha⟩ : ∃ x, P x := by simpa using A;
  have key : ∀ x, x ≤ a → P (a - x) := by
    refine succ_induction_forall_sigma (s := s) (P := fun x ↦ x ≤ a → P (a - x))
      (Q := fun x w ↦ x ≤ a → Q (a - x) w) ?_ ?_ ?_ ?_;
    · apply Bounding.HierarchySymbol.Definable.imp
      · apply Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂
          (by aesop (config := { terminal := true })) (by aesop (config := { terminal := true }))
      · apply Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂
          (by aesop (config := { terminal := true })) (by aesop (config := { terminal := true }))
    · intro x
      rw [imp_congr_right fun _ ↦ hPQ (a - x)];
      exact imp_forall_iff;
    · intro _; simpa using ha;
    · intro x ih hx;
      have h : P (a - x) := ih (le_of_add_le_left hx);
      refine (not_imp_not.mp <| nsucc (a - (x + 1))) ?_;
      rw [← Arithmetic.sub_sub, sub_add_self_of_le];
      · exact h;
      · exact le_tsub_of_add_le_left hx;
  exact nzero (by simpa using key a le_rfl);

lemma succ_induction_exists_pi (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hQ : 𝚷ᴬ_[s].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  rcases Γ with _ | _;
  · obtain ⟨f, χ, hχ, hiff⟩ :=
      (prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚷) hQ).exists_eval_iff;
    have hP : ∀ x, P x ↔ (∃¹ (χ ⇜ ![#1, #0])).Eval ![x] f := by
      intro x;
      rw [hPQ x, Semiformula.eval_ex];
      refine exists_congr fun w ↦
        Iff.trans (show Q x w ↔ χ.Eval ![x, w] f by simpa using hiff ![x, w]) ?_;
      simp [Semiformula.eval_substs];
    exact InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (s + 1))
      ⟨f, _, (hχ.rew _).exs, hP⟩ zero succ;
  · have h := neg_succ_induction (P := fun x ↦ ¬P x) (Q := fun x w ↦ ¬Q x w)
      (Bounding.HierarchySymbol.Definable.not (Γ := 𝚺) hQ) (fun x ↦ by simp [hPQ x])
      (by simpa using zero) (fun x hx ↦ by simpa using succ x (by simpa using hx));
    intro x;
    simpa using h x;

/-! ### Collection from induction over prenex formulas -/

/-- - [HP98, Lemma I.2.11] -/
lemma exists_bound_of_definable_pi (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]
    (hR : 𝚷ᴬ_[s].DefinableRel R) (a : V)
    (h : ∀ x < a, ∃ u, R x u) : ∃ w, ∀ x < a, ∃ u ≤ w, R x u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 Γ (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V Γ (s + 1);
  have hbdd : 𝚷ᴬ_[s].DefinableRel fun y w ↦ ∀ x < y, x < a → ∃ u ≤ w, R x u := by
    have h₁ : 𝚷ᴬ_[s].Definable fun w : Fin 4 → V ↦ R (w 1) (w 0) := hR.retraction ![1, 0];
    have h₂ : 𝚷ᴬ_[s].Definable fun w : Fin 3 → V ↦ ∃ u ≤ w 2, R (w 0) u :=
      (Bounding.HierarchySymbol.Definable.arithmetic_bexs' (P := fun v u ↦ R (v 0) u) h₁
        (#2 : ArithmeticSemiterm V 3)).of_iff (by intro w; simp);
    have hlt : 𝚺ᴬ_[s].Definable fun w : Fin 3 → V ↦ w 0 < a :=
      Bounding.HierarchySymbol.Definable.of_iff
        (Bounding.HierarchySymbol.Definable.retractiont (n := 3)
          (inferInstance : 𝚺ᴬ_[s].DefinableRel (LT.lt : V → V → Prop)) ![#0, &a])
        (by intro w; simp);
    have h₃ : 𝚷ᴬ_[s].Definable fun w : Fin 3 → V ↦ w 0 < a → ∃ u ≤ w 2, R (w 0) u :=
      Bounding.HierarchySymbol.Definable.imp hlt h₂
    exact (Bounding.HierarchySymbol.Definable.arithmetic_ball
      (P := fun v x ↦ x < a → ∃ u ≤ v 1, R x u) h₃
      (#0 : ArithmeticSemiterm V 2)).of_iff (by intro v; simp);
  have key : ∀ y : V, ∃ w, ∀ x < y, x < a → ∃ u ≤ w, R x u := by
    refine succ_induction_exists_pi Γ hbdd (fun _ ↦ Iff.rfl) ⟨0, by simp⟩ ?_;
    rintro y ⟨w, hw⟩;
    rcases lt_or_ge y a with hya | hya;
    · obtain ⟨u₀, hu₀⟩ := h y hya;
      refine ⟨max w u₀, ?_⟩;
      intro x hx _;
      rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
      · obtain ⟨u, hu, hu'⟩ := hw x hx (lt_trans hx hya);
        exact ⟨u, le_trans hu (le_max_left w u₀), hu'⟩;
      · exact ⟨u₀, le_max_right w u₀, hu₀⟩;
    · refine ⟨w, ?_⟩;
      intro x hx hxa;
      rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl;
      · exact hw x hx hxa;
      · exact absurd hxa (not_lt.mpr hya);
  obtain ⟨w, hw⟩ := key (a + 1);
  exact ⟨w, fun x hx ↦ hw x (lt_trans hx (lt_add_one a)) hx⟩;

/-- - [HP98, Lemma I.2.11] -/
lemma models_BPi_of_models_InductionOnPrenexHierarchy (Γ : Polarity) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V Γ (s + 1);
  apply Semantics.ModelsSet.union_iff.mpr;
  and_intros;
  · assumption;
  · refine models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚷) ?_)
      (CollectionScheme_subset (·.hierarchy));
    intro R hR a h;
    obtain ⟨w, hw⟩ := exists_bound_of_definable_pi Γ hR a h;
    exact ⟨w + 1, fun x hx ↦ (hw x hx).imp fun u hu ↦
      ⟨Arithmetic.lt_succ_iff_le.mpr hu.1, hu.2⟩⟩;

/-! ### The two induction schemes agree -/

/-- - [HP98, Theorem I.2.4] -/
private lemma models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy (Γ : Polarity)
    [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ (s + 1)] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ (s + 1) := by
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_of_ss (U := 𝗜𝗡𝗗 Γ (s + 1)) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 s := models_BPi_of_models_InductionOnPrenexHierarchy Γ;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1)) by
    simpa [InductionOnHierarchy, Semantics.ModelsSet.union_iff] using ⟨hPA, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro f;
  obtain ⟨Q, hQ, hiff⟩ := exists_pi_definableRel_iff
    (Bounding.definablePred_of_hierarchy hφ f);
  exact succ_induction_exists_pi Γ hQ hiff;

private lemma models_IBroadSigma_of_models_InductionOnPrenexHierarchy_sigma :
    ∀ (s : ℕ) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 s], V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := by
  intro s;
  induction s with
  | zero => intro V _ _; exact models_of_ss inferInstance IBroadSigmaZero_subset_ISigmaZero;
  | succ t ih =>
    intro V _ _;
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 t := models_InductionOnPrenexHierarchy_of_le (s' := t + 1) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺t := ih V;
    exact models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy 𝚺;

/-- - [HP98, Theorem I.2.4] -/
lemma models_IBroadSigma_of_models_InductionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) (V : Type*)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := by
  rcases s with _ | t;
  · exact models_of_ss inferInstance
      (InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero Γ 𝚺).ge;
  · have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 t :=
      models_InductionOnPrenexHierarchy_of_lt (Γ' := Γ) (s' := t + 1) (by omega);
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺t := models_IBroadSigma_of_models_InductionOnPrenexHierarchy_sigma t V;
    exact models_IBroadSigma_succ_of_models_InductionOnPrenexHierarchy Γ;

instance models_IBroadSigma_of_models_ISigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s :=
  models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V

instance models_ISigma_of_models_IBroadSigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 s :=
  mod_ISigma_of_IBroadSigma

instance models_InductionOnHierarchy_of_models_InductionOnPrenexHierarchy
    [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy Γ s V
  inferInstance

/-- - [HP98, Theorem I.2.4] -/
@[instance]
theorem InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy (Γ : Polarity) (s : ℕ) :
    𝗜𝗡𝗗⁺ Γ s ⪯ 𝗜𝗡𝗗 Γ s :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

/-- - [HP98, Theorem I.2.4] -/
theorem InductionOnPrenexHierarchy_equiv_InductionOnHierarchy (Γ : Polarity) (s : ℕ) :
    𝗜𝗡𝗗 Γ s ≊ 𝗜𝗡𝗗⁺ Γ s :=
  Equiv.antisymm
    ⟨inferInstance, InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy Γ s⟩

theorem ISigma_equiv_IBroadSigma (s : ℕ) : 𝗜𝚺 s ≊ 𝗜𝚺⁺ s :=
  InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚺 s

theorem IPi_equiv_IBroadPi (s : ℕ) : 𝗜𝚷 s ≊ 𝗜𝚷⁺ s :=
  InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚷 s

theorem ISigma_equiv_IPi (s : ℕ) : 𝗜𝚺 s ≊ 𝗜𝚷 s :=
  ((ISigma_equiv_IBroadSigma s).trans (IBroadSigma_equiv_IBroadPi s)).trans
    (IPi_equiv_IBroadPi s).symm

instance models_InductionOnPrenexHierarchy_of_models_ISigma [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 s] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V
  models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s)
    InductionOnPrenexHierarchy_subset_InductionOnHierarchy

instance models_InductionOnPrenexHierarchy_of_models_IPi [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 s] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚷 s V
  models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ s)
    InductionOnPrenexHierarchy_subset_InductionOnHierarchy

/-! ### Collection below the prenex induction schemata -/

@[instance]
theorem BSigma_weakerThan_ISigma : 𝗕𝚺 (s + 1) ⪯ 𝗜𝚺 (s + 1) :=
  WeakerThan.trans BSigma_weakerThan_IBroadSigma
    (InductionOnHierarchy_weakerThan_InductionOnPrenexHierarchy 𝚺 (s + 1))

@[instance]
theorem BSigma_weakerThan_ISigma_succ : 𝗕𝚺 s ⪯ 𝗜𝚺 (s + 1) :=
  WeakerThan.trans (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ s))
    BSigma_weakerThan_ISigma

@[instance]
theorem ISigma_weakerThan_BSigma_succ : 𝗜𝚺 s ⪯ 𝗕𝚺 (s + 1) :=
  WeakerThan.trans (InductionOnPrenexHierarchy_weakerThan_InductionOnHierarchy 𝚺 s)
    IBroadSigma_weakerThan_BSigma_succ

/-! ### The least number schemata over prenex formulas -/

section leastNumber

lemma LeastNumberOnPrenexHierarchy.succ_induction (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟 Γ s]
    {φ : ArithmeticSemiformula ℕ 1} (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ.alt s φ) (f : ℕ → V)
    (zero : φ.Eval ![0] f) (succ : ∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) :
    ∀ x, φ.Eval ![x] f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_left;
  have : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) :=
    models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_right;
  by_contra! hcon;
  obtain ⟨a, ha⟩ := hcon;
  obtain ⟨y, hy, hmin⟩ := LeastNumberScheme.least_number
    (C := ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) (P := fun x ↦ ¬φ.Eval ![x] f)
    ⟨f, ∼φ, by simpa using hφ, by simp⟩ ha;
  obtain ⟨z, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <| show y ≠ 0 by rintro rfl; exact hy zero;
  exact hy (succ z (by simpa using hmin z (by simp)));

lemma models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy (Γ : Polarity)
    (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟 Γ s] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ.alt s := by
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_ss (U := 𝗟 Γ s) inferInstance Set.subset_union_left;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ.alt s) by
    simpa [InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff] using ⟨hPA, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro f;
  exact LeastNumberOnPrenexHierarchy.succ_induction Γ s hφ f;

lemma models_LeastNumberOnPrenexHierarchy_of_models_ISigma (V : Type*) [ORingStructure V]
    (Γ : Polarity) (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] : V↓[ℒₒᵣ] ⊧* 𝗟 Γ s :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚺 s V
  models_of_ss (models_LeastNumberOnHierarchy_of_IBroadSigma Γ s)
    (Set.union_subset_union_right _ (LeastNumberScheme_subset (·.hierarchy)))

/-- - [HP98, Theorem I.2.4] -/
theorem LSigma_equiv_ISigma (s : ℕ) : 𝗟𝚺 s ≊ 𝗜𝚺 s :=
  Equiv.antisymm
    ⟨weakerThan_of_models.{0} _ _ fun V _ _ ↦
        models_LeastNumberOnPrenexHierarchy_of_models_ISigma V 𝚺 s,
      weakerThan_of_models.{0} _ _ fun V _ _ ↦
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 s :=
          models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy 𝚺 s
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s := models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚷 s V
        mod_ISigma_of_IBroadSigma⟩

theorem LPi_equiv_ISigma (s : ℕ) : 𝗟𝚷 s ≊ 𝗜𝚺 s :=
  Equiv.antisymm
    ⟨weakerThan_of_models.{0} _ _ fun V _ _ ↦
        models_LeastNumberOnPrenexHierarchy_of_models_ISigma V 𝚷 s,
      weakerThan_of_models.{0} _ _ fun _ _ _ ↦
        models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy 𝚷 s⟩

theorem LSigma_equiv_LBroadSigma (s : ℕ) : 𝗟𝚺 s ≊ 𝗟𝚺⁺ s :=
  ((LSigma_equiv_ISigma s).trans (ISigma_equiv_IBroadSigma s)).trans
    (LBroadSigma_equiv_IBroadSigma s).symm

theorem LPi_equiv_LBroadPi (s : ℕ) : 𝗟𝚷 s ≊ 𝗟𝚷⁺ s :=
  ((LPi_equiv_ISigma s).trans (ISigma_equiv_IBroadSigma s)).trans
    (LBroadPi_equiv_IBroadSigma s).symm

end leastNumber

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.IOpen.Basic (from Foundation/FirstOrder/Arithmetic/IOpen/Basic.lean) -/


section
set_option autoImplicit true
/-!
# Basic properties of theory $\mathsf{IOpen}$

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

section IOpen

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

instance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Semiformula.Open :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this


lemma succ_induction {P : V → Prop}
    (hP : ∃ φ : ArithmeticSemiformula V 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionScheme.succ_induction (C := Semiformula.Open) (by
    rcases hP with ⟨φ, hp, hhp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    refine ⟨φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ, by simp [hp], ?_⟩
    intro x
    simp only [hhp, Nat.succ_eq_add_one, Nat.reduceAdd, Semiformula.eval_rewriteMap]
    exact Semiformula.eval_iff_of_funEqOn φ (by
      intro z hz
      simp [Semiformula.enumerateFVar_idxOfFVar (Semiformula.mem_fvarList_iff_fvar?.mpr hz)]))
    zero succ

lemma least_number {P : V → Prop}
    (hP : ∃ φ : ArithmeticSemiformula V 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id)
    (zero : P 0) {a} (counterex : ¬P a) : ∃ x, P x ∧ ¬P (x + 1) := by
  by_contra A
  have : ∀ x, P x := by
    intro x; induction x using succ_induction
    · exact hP
    case zero => exact zero
    case succ n ih =>
      have : ∀ (x : V), P x → P (x + 1) := by simpa using A
      exact this n ih
  have : P a := this a
  contradiction

/-! ### Division -/

section div

lemma div_exists_unique_pos (a : V) {b} (pos : 0 < b) : ∃! u, b * u ≤ a ∧ a < b * (u + 1) := by
  have : ∃ u, b * u ≤ a ∧ a < b * (u + 1) := by
    have : a < b * (a + 1) → ∃ u, b * u ≤ a ∧ a < b * (u + 1) := by
      simpa using least_number (P := fun u ↦ b * u ≤ a)
        ⟨(Semiformula.Operator.operator Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.fvar b, Semiterm.bvar 0]), Semiterm.fvar a]), by simp, by intro x; simp⟩
    have hx : a < b * (a + 1) := by
      have : a + 0 < b * a + b :=
        add_lt_add_of_le_of_lt (le_mul_self_of_pos_left pos) pos
      simpa [mul_add] using this
    exact this hx
  rcases this with ⟨u, hu⟩
  exact ExistsUnique.intro u hu (by
    intro u' hu'
    by_contra ne
    wlog lt : u < u'
    · exact this a pos u' hu' u hu (Ne.symm ne) (Ne.lt_of_le ne <| by simpa using lt)
    have : a < a := by calc
      a < b * (u + 1) := hu.2
      _ ≤ b * u'      := (mul_le_mul_iff_right₀ pos).mpr (lt_iff_succ_le.mp lt)
      _ ≤ a           := hu'.1
    exact LT.lt.false this)

lemma div_exists_unique (a b : V) :
    ∃! u, (0 < b → b * u ≤ a ∧ a < b * (u + 1)) ∧ (b = 0 → u = 0) := by
  have : 0 ≤ b := by exact Arithmetic.zero_le b
  rcases this with (rfl | pos) <;> simp [*]
  · simpa [pos_iff_ne_zero.mp pos] using div_exists_unique_pos a pos

noncomputable scoped instance : Div V := ⟨fun a b ↦ Classical.choose! (div_exists_unique a b)⟩

lemma mul_div_le_pos (a : V) (h : 0 < b) : b * (a / b) ≤ a :=
  ((Classical.choose!_spec (div_exists_unique a b)).1 h).1

lemma lt_mul_div_succ (a : V) (h : 0 < b) : a < b * (a / b + 1) :=
  ((Classical.choose!_spec (div_exists_unique a b)).1 h).2

lemma eq_mul_div_add_of_pos (a : V) {b} (hb : 0 < b) : ∃ r < b, a = b * (a / b) + r := by
  let r := a - b * (a / b)
  have e : a = b * (a / b) + r := by simp [r, add_tsub_self_of_le (mul_div_le_pos a hb)]
  exact ⟨r, by
    by_contra A
    have hyv : b ≤ r := by simpa using A
    have : a < a := by calc
          a < b * (a / b + 1) := lt_mul_div_succ a hb
          _ ≤ b * (a / b) + r := by simpa [mul_add] using hyv
          _ = a               := e.symm
    simp at this, e⟩

@[simp] lemma div_spec_zero (a : V) : a / 0 = 0 :=
  (Classical.choose!_spec (div_exists_unique a 0)).2 (by simp)

lemma div_graph {a b c : V} :
    c = a / b ↔ ((0 < b → b * c ≤ a ∧ a < b * (c + 1)) ∧ (b = 0 → c = 0)) :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.divDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.numeral 0, Semiterm.bvar 2])) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 2, Semiterm.bvar 0]), Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.bvar 1, (Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 2, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])])])))))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 2, Semiterm.numeral 0])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])))))

instance div_defined : 𝚺ᴬ₀-Function₂[V] HDiv.hDiv via divDef := .mk fun v ↦ by
  simp [div_graph, divDef]

lemma div_spec_of_pos' (a : V) (h : 0 < b) : ∃ v < b, a = (a / b) * b + v := by
  simpa [mul_comm] using eq_mul_div_add_of_pos a h

lemma div_eq_of {b : V} (hb : b * c ≤ a) (ha : a < b * (c + 1)) : a / b = c := by
  have pos : 0 < b := pos_of_mul_pos_left (pos_of_gt ha) (by simp)
  exact (div_exists_unique_pos a pos).unique ⟨mul_div_le_pos a pos, lt_mul_div_succ a pos⟩ ⟨hb, ha⟩

lemma div_mul_add (a b : V) {r} (hr : r < b) : (a * b + r) / b = a :=
  div_eq_of (by simp [mul_comm]) (by simp [mul_comm b a, mul_add, hr])

lemma div_mul_add' (a b : V) {r} (hr : r < b) : (b * a + r) / b = a := by
  simpa [mul_comm] using div_mul_add a b hr

@[simp] lemma zero_div (a : V) : 0 / a = 0 := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · exact div_eq_of (by simp) (by simpa)

lemma div_mul (a b c : V) : a / (b * c) = a / b / c := by
  rcases Arithmetic.zero_le b with (rfl | hb)
  · simp
  rcases Arithmetic.zero_le c with (rfl | hc)
  · simp
  exact div_eq_of
    (by calc
          b * c * (a / b / c) ≤ b * (a / b) := by
            simpa [mul_assoc] using mul_le_mul_left (mul_div_le_pos (a / b) hc)
          _                   ≤ a := mul_div_le_pos a hb)
    (by calc
          a < b * (a / b + 1)         := lt_mul_div_succ a hb
          _ ≤ b * c * (a / b / c + 1) := by
            simpa [mul_assoc] using
              mul_le_mul_left (lt_iff_succ_le.mp <| lt_mul_div_succ (a / b) hc))

@[simp] lemma mul_div_le (a b : V) : b * (a / b) ≤ a := by
  have : 0 ≤ b := by exact Arithmetic.zero_le b
  rcases this with (rfl | pos)
  · simp
  · rcases eq_mul_div_add_of_pos a pos with ⟨v, _, e⟩
    simpa [← e] using show b * (a / b) ≤ b * (a / b) + v from le_self_add

@[simp] lemma div_le (a b : V) : a / b ≤ a := by
  have : 0 ≤ b := Arithmetic.zero_le b
  rcases this with (rfl | pos)
  · simp
  · have : 1 * (a / b) ≤ b * (a / b) :=
      mul_le_mul_of_nonneg_right (le_iff_lt_succ.mpr (by simp [pos])) (by simp)
    simpa using le_trans this (mul_div_le a b)

instance div_polybounded : Bounded₂ ((· / ·) : V → V → V) := ⟨#0, fun _ ↦ by simp⟩

instance div_definable : 𝚺ᴬ₀-Function₂ ((· / ·) : V → V → V) := div_defined.to_definable _

@[simp] lemma div_mul_le (a b : V) : a / b * b ≤ a := by rw [mul_comm]; exact mul_div_le _ _

lemma lt_mul_div (a : V) {b} (pos : 0 < b) : a < b * (a / b + 1) := by
  rcases eq_mul_div_add_of_pos a pos with ⟨v, hv, e⟩
  calc a = b * (a / b) + v := e
       _ < b * (a / b + 1) := by simp [mul_add, hv]

@[simp] lemma div_one (a : V) : a / 1 = a :=
  le_antisymm (by simp) (le_iff_lt_succ.mpr <| by simpa using lt_mul_div a one_pos)

lemma div_add_mul_self (a c : V) {b} (pos : 0 < b) : (a + c * b) / b = a / b + c := by
  rcases div_spec_of_pos' a pos with ⟨r, hr, ex⟩
  simpa [add_mul, add_right_comm, ← ex] using div_mul_add (a / b + c) _ hr

lemma div_add_mul_self' (a c : V) {b} (pos : 0 < b) : (a + b * c) / b = a / b + c := by
  simpa [mul_comm] using div_add_mul_self a c pos

lemma div_mul_add_self (a c : V) {b} (pos : 0 < b) : (a * b + c) / b = a + c / b := by
  simp [div_add_mul_self, pos, add_comm]

lemma div_mul_add_self' (a c : V) {b} (pos : 0 < b) : (b * a + c) / b = a + c / b := by
  simp [mul_comm b a, div_mul_add_self, pos]

@[simp] lemma div_mul_left (a : V) {b} (pos : 0 < b) : (a * b) / b = a := by
  simpa using div_mul_add a _ pos

@[simp] lemma div_mul_right (a : V) {b} (pos : 0 < b) : (b * a) / b = a := by
  simpa [mul_comm] using div_mul_add a _ pos

@[simp] lemma div_eq_zero_of_lt (b : V) {a} (h : a < b) : a / b = 0 := by
  simpa using div_mul_add 0 b h

@[simp] lemma div_sq (a : V) : a^2 / a = a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · simp [sq, pos]

@[simp] lemma div_self {a : V} (hx : 0 < a) : a / a = 1 := by
  simpa using div_mul_left 1 hx

@[simp] lemma div_mul' (a : V) {b} (pos : 0 < b) : (b * a) / b = a := by simp [mul_comm, pos]

@[simp] lemma div_add_self_left {a} (pos : 0 < a) (b : V) : (a + b) / a = 1 + b / a := by
  simpa using div_mul_add_self 1 b pos

@[simp] lemma div_add_self_right (a : V) {b} (pos : 0 < b) : (a + b) / b = a / b + 1 := by
  simpa using div_add_mul_self a 1 pos

lemma mul_div_self_of_dvd {a b : V} : a * (b / a) = b ↔ a ∣ b := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [eq_comm]
  · constructor
    · intro e; rw [←e]; simp
    · rintro ⟨r, rfl⟩; simp [pos]

lemma div_lt_of_pos_of_one_lt {a b : V} (ha : 0 < a) (hb : 1 < b) : a / b < a := by
  rcases Arithmetic.zero_le (a / b) with (e | lt)
  · simp [←e, ha]
  · exact lt_of_lt_of_le (lt_mul_of_one_lt_left lt hb) (mul_div_le a b)

lemma le_two_mul_div_two_add_one (a : V) : a ≤ 2 * (a / 2) + 1 := by
  have : a < 2 * (a / 2 + 1) := lt_mul_div_succ a (show 0 < 2 from by simp)
  exact le_iff_lt_succ.mpr (by simpa [add_assoc, one_add_one_eq_two, mul_add] using this)

lemma div_monotone {a b : V} (h : a ≤ b) (c : V) : a / c ≤ b / c := by
  rcases Arithmetic.zero_le c with (rfl | pos)
  · simp
  by_contra A
  have : b / c + 1 ≤ a / c := succ_le_iff_lt.mpr (by simpa using A)
  have : a < a := calc
    a ≤ b               := h
    _ < c * (b / c + 1) := lt_mul_div b pos
    _ ≤ c * (a / c)     := mul_le_mul_left this
    _ ≤ a               := mul_div_le a c
  simp_all

lemma div_lt_of_lt_mul {a b c : V} (h : a < b * c) : a / c < b := by
  by_contra hb
  have : a < a := calc
    a < b * c     := h
    _ ≤ a / c * c := mul_le_mul_right (by simpa using hb)
    _ ≤ a         := by simp
  simp_all

lemma div_cancel_left {c} (pos : 0 < c) (a b : V) : (c * a) / (c * b) = a / b := by
  simp [div_mul, pos]

lemma div_cancel_right {c} (pos : 0 < c) (a b : V) : (a * c) / (b * c) = a / b := by
  simp [mul_comm _ c, div_cancel_left pos]

@[simp] lemma two_mul_add_one_div_two (a : V) : (2 * a + 1) / 2 = a := by simp [div_mul_add_self']

end div

/-! ### Remainder -/

section mod

noncomputable def rem (a b : V) : V := a - b * (a / b)

noncomputable scoped instance : Mod V := ⟨rem⟩

lemma mod_def (a b : V) : a % b = a - b * (a / b) := rfl

def _root_.FFL.FirstOrder.Arithmetic.remDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((divDef.val ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((subDef.val ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ((Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 3, Semiterm.bvar 0]) :> ![])))))))

lemma rem_graph (a b c : V) : a = b % c ↔ ∃ x ≤ b, (x = b / c ∧ a = b - c * x) := by
  simp [mod_def]

instance rem_defined : 𝚺ᴬ₀-Function₂[V] HMod.hMod via remDef := .mk fun v ↦ by
  simp [remDef, rem_graph, Semiformula.eval_substs, le_iff_lt_succ]

instance rem_definable : 𝚺ᴬ₀-Function₂[V] HMod.hMod := rem_defined.to_definable _

lemma div_add_mod (a b : V) : b * (a / b) + (a % b) = a :=
  add_tsub_self_of_le (mul_div_le a b)

@[simp] lemma mod_zero (a : V) : a % 0 = a := by simp [mod_def]

@[simp] lemma zero_mod (a : V) : 0 % a = 0 := by simp [mod_def]

@[simp] lemma mod_self (a : V) : a % a = 0 := by
  rcases Arithmetic.zero_le a with (rfl | h)
  · simp
  · simp [mod_def, h]

lemma mod_mul_add_of_lt (a b : V) {r} (hr : r < b) : (a * b + r) % b = r := by
  simp [mod_def, div_mul_add a b hr, mul_comm]

@[simp] lemma mod_mul_add (a c : V) (pos : 0 < b) : (a * b + c) % b = c % b := by
  simp [mod_def, div_mul_add_self, pos, mul_add, ←Arithmetic.sub_sub,
    show b * a = a * b from mul_comm _ _]

@[simp] lemma mod_add_mul (a b : V) (pos : 0 < c) : (a + b * c) % c = a % c := by
  simp [add_comm a (b * c), pos]

@[simp] lemma mod_add_mul' (a b : V) (pos : 0 < c) : (a + c * b) % c = a % c := by
  simp [mul_comm c b, pos]

@[simp] lemma mod_mul_add' (a c : V) (pos : 0 < b) : (b * a + c) % b = c % b := by
  simp [mul_comm b a, pos]

@[simp] lemma mod_mul_self_left (a b : V) : (a * b) % b = 0 := by
  rcases Arithmetic.zero_le b with (rfl | h)
  · simp
  · simpa using mod_mul_add_of_lt a b h

@[simp] lemma mod_mul_self_right (a b : V) : (b * a) % b = 0 := by
  simp [mul_comm]

@[simp] lemma mod_eq_self_of_lt {a b : V} (h : a < b) : a % b = a := by
  simpa using mod_mul_add_of_lt 0 b h

@[simp] lemma mod_lt (a : V) {b} (pos : 0 < b) : a % b < b := by
  rcases div_spec_of_pos' a pos with ⟨r, hr, ha⟩
  have : ((a / b) * b + r) % b = r := mod_mul_add_of_lt _ _ hr
  have : a % b = r := by simpa [←ha] using this
  simp [this, hr]

@[simp] lemma mod_le (a b : V) : a % b ≤ a := by
  simp [mod_def]

instance mod_polybounded : Bounded₂ ((· % ·) : V → V → V) := ⟨#0, by intro v; simp⟩

lemma mod_eq_zero_iff_dvd {a b : V} : b % a = 0 ↔ a ∣ b := by
  simp only [mod_def, sub_eq_zero_iff_le]
  constructor
  · intro H; exact mul_div_self_of_dvd.mp (le_antisymm (mul_div_le b a) H)
  · intro H; simp [mul_div_self_of_dvd.mpr H]

@[simp] lemma mod_add_remove_right {a b : V} (pos : 0 < b) : (a + b) % b = a % b := by
  simpa using mod_add_mul a 1 pos

lemma mod_add_remove_right_of_dvd {a b m : V} (h : m ∣ b) (pos : 0 < m) : (a + b) % m = a % m := by
  rcases h with ⟨b, rfl⟩; simp [pos]

@[simp] lemma mod_add_remove_left {a b : V} (pos : 0 < a) : (a + b) % a = b % a := by
  simpa using mod_mul_add 1 b pos

lemma mod_add_remove_left_of_dvd {a b m : V} (h : m ∣ a) (pos : 0 < m) : (a + b) % m = b % m := by
  rcases h with ⟨b, rfl⟩; simp [pos]

lemma mod_add {a b m : V} (pos : 0 < m) : (a + b) % m = (a % m + b % m) % m := calc
  (a + b) % m = ((m * (a / m) + a % m) + (m * (b / m) + b % m)) % m := by simp [div_add_mod]
  _           = (m * (a / m) + m * (b / m) + (a % m) + (b % m)) % m := by
    simp [←add_assoc, add_right_comm]
  _           = (a % m + b % m) % m                                 := by simp [add_assoc, pos]

lemma mod_mul {a b m : V} (pos : 0 < m) : (a * b) % m = ((a % m) * (b % m)) % m := calc
  (a * b) % m = ((m * (a / m) + (a % m)) * (m * (b / m) + b % m)) % m := by simp [div_add_mod]
  _           = ((a % m) * (b % m)) % m                               := by
    simp [add_mul, mul_add, pos, mul_left_comm _ m, add_assoc, mul_assoc]

@[simp] lemma mod_div (a b : V) : a % b / b = 0 := by
  rcases Arithmetic.zero_le b with (rfl | pos)
  · simp
  · exact div_eq_zero_of_lt b (by simp [pos])

@[simp] lemma mod_one (a : V) : a % 1 = 0 := lt_one_iff_eq_zero.mp <| mod_lt a (by simp)

lemma mod_two (a : V) : a % 2 = 0 ∨ a % 2 = 1 :=
  le_one_iff_eq_zero_or_one.mp <| lt_two_iff_le_one.mp <| mod_lt a (b := 2) (by simp)

@[simp] lemma mod_two_not_zero_iff {a : V} : ¬a % 2 = 0 ↔ a % 2 = 1 := by
  rcases mod_two a with (h | h) <;> simp [*]

@[simp] lemma mod_two_not_one_iff {a : V} : ¬a % 2 = 1 ↔ a % 2 = 0 := by
  rcases mod_two a with (h | h) <;> simp [*]

end mod

lemma two_dvd_mul {a b : V} : 2 ∣ a * b → 2 ∣ a ∨ 2 ∣ b := by
  intro H; by_contra A
  have A : ¬2 ∣ a ∧ ¬2 ∣ b := by simpa using A
  have ha : a % 2 = 1 := by
    have : a % 2 = 0 ∨ a % 2 = 1 := mod_two a
    simpa [show a % 2 ≠ 0 from by simpa [←mod_eq_zero_iff_dvd] using A.1] using this
  have hb : b % 2 = 1 := by
    have : b % 2 = 0 ∨ b % 2 = 1 :=
      le_one_iff_eq_zero_or_one.mp <| lt_two_iff_le_one.mp <| mod_lt b (b := 2) (by simp)
    simpa [show b % 2 ≠ 0 from by simpa [←mod_eq_zero_iff_dvd] using A.2] using this
  have : a * b % 2 = 1 := by simp [mod_mul, ha, hb]
  have : ¬2 ∣ a * b := by simp [←mod_eq_zero_iff_dvd, this]
  contradiction

lemma even_or_odd (a : V) : ∃ x, a = 2 * x ∨ a = 2 * x + 1 :=
  ⟨a / 2, by
    have : 2 * (a / 2) + (a % 2) = a := div_add_mod a 2
    rcases mod_two a with (e | e) <;> { simp [e] at this; simp [this] }⟩

lemma even_or_odd' (a : V) : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by
  have : 2 * (a / 2) + (a % 2) = a := div_add_mod a 2
  rcases mod_two a with (e | e) <;>  simp [e] at this <;> simp [*]

lemma two_prime : Prime (2 : V) := ⟨by simp, by simp, by intro a b h; exact two_dvd_mul h⟩

/-! ### Square root -/

section sqrt

lemma sqrt_exists_unique (a : V) : ∃! x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
  have : ∃ x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
    have : a < (a + 1) * (a + 1) → ∃ x, x * x ≤ a ∧ a < (x + 1) * (x + 1) := by
      simpa using least_number (P := fun x ↦ x * x ≤ a) ⟨(Semiformula.Operator.operator Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 0, Semiterm.bvar 0]), Semiterm.fvar a]), by simp, by simp⟩
    have hn : a < (a + 1) * (a + 1) := calc
      a ≤ a * a             := le_mul_self a
      _ < a * a + 1         := lt_add_one (a * a)
      _ ≤ (a + 1) * (a + 1) := by simp [add_mul_self_eq]
    exact this hn
  rcases this with ⟨x, hx⟩
  exact ExistsUnique.intro x hx (by
    intro y hy
    by_contra ne
    wlog lt : x < y
    · exact this a y hy x hx (Ne.symm ne) (Ne.lt_of_le ne <| by simpa using lt)
    have : a < a := calc
      a < (x + 1) * (x + 1) := hx.2
      _ ≤ y * y             := mul_self_le_mul_self (by simp) (lt_iff_succ_le.mp lt)
      _ ≤ a                 := hy.1
    simp at this)

noncomputable def sqrt (a : V) : V := Classical.choose! (sqrt_exists_unique a)

prefix:75 "√" => sqrt

@[simp] lemma sqrt_spec_le (a : V) : √a * √a ≤ a :=
  (Classical.choose!_spec (sqrt_exists_unique a)).1

@[simp] lemma sqrt_spec_lt (a : V) : a < (√a + 1) * (√a + 1) :=
  (Classical.choose!_spec (sqrt_exists_unique a)).2

lemma sqrt_graph {a b : V} : b = √a ↔ b * b ≤ a ∧ a < (b + 1) * (b + 1) :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.sqrtDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 0, Semiterm.bvar 0]), Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.bvar 1, (Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1]), (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])])])))

instance sqrt_defined : 𝚺ᴬ₀-Function₁[V] sqrt via sqrtDef := .mk fun v ↦ by
  simp [sqrt_graph, sqrtDef]

instance sqrt_definable : 𝚺ᴬ₀-Function₁[V] sqrt := sqrt_defined.to_definable

lemma eq_sqrt (x a : V) : x * x ≤ a ∧ a < (x + 1) * (x + 1) → x = √a :=
  Classical.choose_uniq (sqrt_exists_unique a)

lemma sqrt_eq_of_le_of_lt {x a : V} (le : x * x ≤ a) (lt : a < (x + 1) * (x + 1)) : √a = x :=
  Eq.symm <| eq_sqrt x a ⟨le, lt⟩

lemma sqrt_eq_of_le_of_le {x a : V} (le : x * x ≤ a) (h : a ≤ x * x + 2 * x) : √a = x :=
  sqrt_eq_of_le_of_lt le <| by simpa [add_mul_self_eq] using le_iff_lt_succ.mp h

@[simp] lemma sq_sqrt_le (a : V) : (√a) ^ 2 ≤ a := by simp [sq]

@[simp] lemma sqrt_lt_sq (a : V) : a < (√a + 1) ^ 2 := by simp [sq]

@[simp] lemma sqrt_mul_self (a : V) : √(a * a) = a :=
  Eq.symm <| eq_sqrt a (a * a) <| by simpa using mul_self_lt_mul_self (by simp) (by simp)

@[simp] lemma sqrt_sq (a : V) : √(a^2) = a := by simp [sq]

@[simp] lemma sqrt_zero : √(0 : V) = 0 := by simpa using sqrt_mul_self (0 : V)

@[simp] lemma sqrt_one : √(1 : V) = 1 := by simpa using sqrt_mul_self (1 : V)

lemma sqrt_two : √(2 : V) = 1 :=
  Eq.symm <| eq_sqrt 1 2 (by simp [one_add_one_eq_two])

lemma sqrt_three : √(3 : V) = 1 :=
  Eq.symm <| eq_sqrt 1 3 <| by
    simp [one_add_one_eq_two, two_mul_two_eq_four, ←three_add_one_eq_four]

@[simp] lemma sqrt_four : √(4 : V) = 2 := by
  simp [←two_mul_two_eq_four]

@[simp] lemma two_ne_square (a : V) : 2 ≠ a^2 := by
  intro h
  rcases show a = √2 from by rw [h]; simp with rfl
  simp [sqrt_two] at h

@[simp] lemma sqrt_le_add (a : V) : a ≤ √a * √a + 2 * √a :=
  le_iff_lt_succ.mpr (by have := sqrt_spec_lt a; rw [add_mul_self_eq] at this; simpa using this)

@[simp] lemma sqrt_le_self (a : V) : √a ≤ a := by
  by_contra A
  have : a < a := calc
    a ≤ a^2    := le_sq a
    _ < (√a)^2 := by simpa [sq] using mul_self_lt_mul_self (by simp) (by simpa using A)
    _ ≤ a      := sq_sqrt_le a
  simp_all

instance : Bounded₁ ((√·) : V → V) := ⟨#0, by intro v; simp⟩

lemma sqrt_lt_self_of_one_lt {a : V} (h : 1 < a) : √a < a := by
  by_contra A
  have : a * a ≤ √a * √a := mul_self_le_mul_self (by simp) (by simpa using A)
  have : a * a ≤ a := le_trans this (sqrt_spec_le a)
  exact not_lt.mpr this (lt_mul_self h)

lemma sqrt_le_of_le_sq {a b : V} : a ≤ b^2 → √a ≤ b := by
  intro h; by_contra A
  have : a < a := calc
    a ≤ b^2    := h
    _ < (√a)^2 := sq_lt_sq.mpr (by simpa using A)
    _ ≤ a      := by simp
  simp_all

lemma sq_lt_of_lt_sqrt {a b : V} : a < √b → a^2 < b := by
  intro h; by_contra A
  exact not_le.mpr h (sqrt_le_of_le_sq <| show b ≤ a^2 from by simpa using A)

end sqrt

/-! ### Pairing -/

section pair

-- https://github.com/leanprover-community/mathlib4/blob/b075cdd0e6ad8b5a3295e7484b2ae59e9b2ec2a7/Mathlib/Data/Nat/Pairing.lean#L37
open scoped Classical in
noncomputable def pair (a b : V) : V := if a < b then b * b + a else a * a + a + b

--notation "(pair (" a ") (" b "))" => pair a b




lemma pair_graph {a b c : V} :
    c = (pair (a) (b)) ↔ (a < b ∧ c = b * b + a) ∨ (b ≤ a ∧ c = a * a + a + b) := by
  simp [pair]
  by_cases h : a < b
  · simp [h, show ¬b ≤ a from by simpa using h]
  · simp [h, show b ≤ a from by simpa using h]

def _root_.FFL.FirstOrder.Arithmetic.pairDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HVee.hVee _ _ _ Vee.instHVee ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.bvar 1, Semiterm.bvar 2])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 2, Semiterm.bvar 2]), Semiterm.bvar 1])])))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 2, Semiterm.bvar 1])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 1, Semiterm.bvar 1]), Semiterm.bvar 1]), Semiterm.bvar 2])])))))

instance pair_defined : 𝚺ᴬ₀-Function₂[V] pair via pairDef := .mk fun v ↦ by
  simp [pair_graph, pairDef]

instance pair_definable : 𝚺ᴬ₀-Function₂[V] pair := pair_defined.to_definable

instance : Bounded₂ (pair : V → V → V) :=
  ⟨(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 1, Semiterm.bvar 1]), Semiterm.bvar 0]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.bvar 0, Semiterm.bvar 0]), Semiterm.bvar 0]), Semiterm.bvar 1])]), by intro v; simp [pair]; split_ifs <;> try simp [*]⟩

open scoped Classical in
noncomputable def unpair (a : V) : V × V :=
  if a - √a * √a < √a then (a - √a * √a, √a) else (√a, a - √a * √a - √a)

noncomputable abbrev pi₁ (a : V) : V := (unpair a).1

noncomputable abbrev pi₂ (a : V) : V := (unpair a).2



@[simp, grind =] lemma pair_unpair (a : V) : (pair (pi₁ a) (pi₂ a)) = a := by
  simp only [pi₁, unpair, pi₂]
  split_ifs with h
  · simp [pair, h]
  · suffices √a * √a + √a + (a - √a * √a - √a) = a by
      simpa [pair, not_lt.mpr (show a - √a * √a - √a ≤ √a by simp [add_comm (2 * √a), ←two_mul])]
    have : √a ≤ a - √a * √a := by simpa using h
    calc
      √a * √a + √a + (a - √a * √a - √a) = √a * √a + (√a + (a - √a * √a - √a)) := by simp [add_assoc]
      _                                 = √a * √a + (a - √a * √a)             := by
        simp [add_tsub_self_of_le this]
      _                                 = a := add_tsub_self_of_le (by simp)

@[simp, grind =] lemma unpair_pair (a b : V) : unpair (pair (a) (b)) = (a, b) := by
  simp only [pair]; split_ifs with h
  · have : √(b * b + a) = b :=
      sqrt_eq_of_le_of_le (by simp) (by simpa using le_trans (le_of_lt h) (by simp))
    simp [unpair, this, show ¬b ≤ a from by simpa using h]
  · have : √(a * a + (a + b)) = a :=
      sqrt_eq_of_le_of_le (by simp) (by simp [two_mul, show b ≤ a from by simpa using h])
    simp [unpair, this, add_assoc]

@[simp, grind =] lemma pi₁_pair (a b : V) : pi₁ (pair (a) (b)) = a := by simp [pi₁]

@[simp, grind =] lemma pi₂_pair (a b : V) : pi₂ (pair (a) (b)) = b := by simp [pi₂]

noncomputable def pairEquiv : V × V ≃ V :=
  ⟨Function.uncurry pair, unpair, fun ⟨a, b⟩ => unpair_pair a b, pair_unpair⟩

@[simp] lemma pi₁_le_self (a : V) : pi₁ a ≤ a := by simp [pi₁, unpair]; split_ifs <;> simp

@[simp] lemma pi₂_le_self (a : V) : pi₂ a ≤ a := by
  simp [pi₂, unpair]; split_ifs <;> simp [add_assoc]

@[simp] lemma le_pair_left (a b : V) : a ≤ (pair (a) (b)) := by simpa using pi₁_le_self (pair (a) (b))

@[simp] lemma le_pair_right (a b : V) : b ≤ (pair (a) (b)) := by simpa using pi₂_le_self (pair (a) (b))

@[simp] lemma lt_pair_left_of_pos {a} (pos : 0 < a) (b : V) : a < (pair (a) (b)) := by
  simp only [pair]; split_ifs
  · simpa using pos_iff_ne_zero.mp <| pos_of_gt (by assumption)
  · calc
      a < a * a + a     := lt_add_of_pos_left a (by simpa using (pos_iff_ne_zero.mp pos))
      _ ≤ a * a + a + b := by simp

instance : Bounded₁ (pi₁ : V → V) := ⟨#0, by intro v; simp⟩

instance : Bounded₁ (pi₂ : V → V) := ⟨#0, by intro v; simp⟩

def _root_.FFL.FirstOrder.Arithmetic.pi₁Def : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (pairDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))

def _root_.FFL.FirstOrder.Arithmetic.pi₂Def : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (pairDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))))

set_option linter.flexible false in
instance pi₁_defined : 𝚺ᴬ₀-Function₁[V] pi₁ via pi₁Def := .mk fun v ↦ by
  simp [pi₁Def]
  constructor
  · rintro ⟨a, _, e⟩; simp [show v 1 = (pair (v 0) (a)) from e]
  · intro h; exact ⟨pi₂ (v 1), by simp,  by simp [h]⟩

instance pi₁_definable : 𝚺ᴬ₀-Function₁[V] pi₁ := pi₁_defined.to_definable₀

set_option linter.flexible false in
instance pi₂_defined : 𝚺ᴬ₀-Function₁ (pi₂ : V → V) via pi₂Def := .mk fun v ↦ by
  simp [pi₂Def]
  constructor
  · rintro ⟨a, _, e⟩; simp [show v 1 = (pair (a) (v 0)) from e]
  · intro h; exact ⟨pi₁ (v 1), by simp, by simp [h]⟩

instance pi₂_definable : 𝚺ᴬ₀-Function₁ (pi₂ : V → V) := pi₂_defined.to_definable₀

lemma pair_lt_pair_left {a₁ a₂ : V} (h : a₁ < a₂) (b) : (pair (a₁) (b)) < (pair (a₂) (b)) := by
  by_cases h₁ : a₁ < b
  · simp only [pair, h₁, ↓reduceIte]
    by_cases h₂ : a₂ < b
    · simp [h₂, h]
    · suffices b * b + a₁ < a₂ * a₂ + a₂ + b by simpa [pair, h₂, h]
      calc
        b * b + a₁ < b * b + b        := by simpa using h₁
        _          ≤ a₂ * a₂ + a₂     :=
          add_le_add (mul_le_mul (by simpa using h₂) (by simpa using h₂) (by simp) (by simp))
            (by simpa using h₂)
        _          ≤ a₂ * a₂ + a₂ + b := by simp
  · simp [pair, h₁]
    simpa [show ¬a₂ < b by simpa using le_trans (by simpa using h₁) (le_of_lt h)]
    using _root_.add_lt_add (by simpa [←sq] using h) h

lemma pair_le_pair_left {a₁ a₂ : V} (h : a₁ ≤ a₂) (b) : (pair (a₁) (b)) ≤ (pair (a₂) (b)) := by
  rcases h with (rfl | lt)
  · simp
  · exact le_of_lt (pair_lt_pair_left lt b)

lemma pair_lt_pair_right (a : V) {b₁ b₂} (h : b₁ < b₂) : (pair (a) (b₁)) < (pair (a) (b₂)) := by
  by_cases h₁ : a < b₁
  · simpa [pair, h₁, lt_trans h₁ h, ←sq] using h
  · by_cases h₂ : a < b₂
    · suffices a * a + a + b₁ < b₂ * b₂ + a by simpa [pair, h₁, h₂, h]
      calc
        a * a + a + b₁ < (a + 1) * (a + 1) + b₁ := by
          simpa [add_mul_self_eq] using lt_succ_iff_le.mpr (by simp)
        _              ≤ b₂ * b₂ + b₁           := by simpa [←sq, succ_le_iff_lt] using h₂
        _              ≤ b₂ * b₂ + a            := by simpa using h₁
    · simp [pair, h₁, h₂, h]

lemma pair_le_pair_right (a : V) {b₁ b₂} (h : b₁ ≤ b₂) : (pair (a) (b₁)) ≤ (pair (a) (b₂)) := by
  rcases h with (rfl | lt)
  · simp
  · exact le_of_lt (pair_lt_pair_right a lt)

lemma pair_le_pair {a₁ a₂ b₁ b₂ : V} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : (pair (a₁) (b₁)) ≤ (pair (a₂) (b₂)) :=
  calc
    (pair (a₁) (b₁)) ≤ (pair (a₂) (b₁)) := pair_le_pair_left ha b₁
    _        ≤ (pair (a₂) (b₂)) := pair_le_pair_right a₂ hb

lemma pair_lt_pair {a₁ a₂ b₁ b₂ : V} (ha : a₁ < a₂) (hb : b₁ < b₂) : (pair (a₁) (b₁)) < (pair (a₂) (b₂)) :=
  calc
    (pair (a₁) (b₁)) < (pair (a₂) (b₁)) := pair_lt_pair_left ha b₁
    _        < (pair (a₂) (b₂)) := pair_lt_pair_right a₂ hb

@[simp] lemma pair_polybound (a b : V) : (pair (a) (b)) ≤ (a + b + 1) ^ 2 := by
  by_cases h : a < b <;> simp [pair, h, sq, add_mul_self_eq, two_mul]
  · simp [←add_assoc, add_right_comm _ a]; simp [add_right_comm _ (b * b)]
  · simp [←add_assoc, add_right_comm _ b]; simp [add_right_comm _ a]; simp [add_assoc]

@[simp, grind =>] lemma pair_ext_iff {a₁ a₂ b₁ b₂ : V} : (pair (a₁) (b₁)) = (pair (a₂) (b₂)) ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun e ↦ ⟨by simpa using congr_arg (pi₁ ·) e, by simpa using congr_arg (pi₂ ·) e⟩,
    by rintro ⟨rfl, rfl⟩; simp⟩

section

def _root_.FFL.FirstOrder.Arithmetic.pair₃Def : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![]))))) ((pairDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> ![])))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₄Def : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 4 :> (Semiterm.bvar 0 :> ![]))))) ((pairDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 6 :> ![]))))))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₅Def : 𝚺ᴬ₀.Semisentence 6 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> ![]))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 5 :> (Semiterm.bvar 1 :> ![]))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 6 :> (Semiterm.bvar 0 :> ![]))))) ((pairDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 8 :> ![])))))))))))))

def _root_.FFL.FirstOrder.Arithmetic.pair₆Def : 𝚺ᴬ₀.Semisentence 7 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pair₅Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> (Semiterm.bvar 5 :> (Semiterm.bvar 6 :> (Semiterm.bvar 7 :> ![])))))))) ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![])))))))

theorem fin2 (v : Fin 4 → ℕ) : v (0 : Fin (Nat.succ 1)).succ.succ = v 2 := by {
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] }

theorem fin4 {n} : (2 : Fin (n + 3)).succ = 3 := rfl

@[simp] theorem Fin.succ_zero_eq_one'' {n} : (0 : Fin (n + 1)).succ = 1 := rfl

@[simp] theorem Fin.succ_two_eq_three {n} : (2 : Fin (n + 3)).succ = 3 := rfl

example (v : Fin 4 → ℕ) : v (2 : Fin 3).succ = v 3 := by simp

theorem ss (v : Fin 4 → ℕ) : v (Fin.succ (0 : Fin (Nat.succ 1))).succ = v 2 := by {
  simp [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] }

set_option linter.flexible false in
instance pair₃_defined : 𝚺ᴬ₀-Function₃[V] (fun a b c ↦ pair a (pair b c)) via pair₃Def := .mk fun v ↦ by
  simp [pair₃Def]; intro h; simp [h]

set_option linter.flexible false in
instance pair₄_defined : 𝚺ᴬ₀-Function₄[V] (fun a b c d ↦ pair a (pair b (pair c d))) via pair₄Def := .mk fun v ↦ by
  simp [pair₄Def]; intro e; simp [e]

set_option linter.flexible false in
instance pair₅_defined :
    𝚺ᴬ₀.DefinedFunction (fun v : Fin 5 → V ↦ ((pair (v 0) (pair (v 1) (pair (v 2) (pair (v 3) (v 4))))))) pair₅Def := .mk fun v ↦ by
  simp [pair₅Def]; intro e; simp [e]

set_option linter.flexible false in
instance pair₆_defined :
    𝚺ᴬ₀.DefinedFunction (fun v : Fin 6 → V ↦ ((pair (v 0) (pair (v 1) (pair (v 2) (pair (v 3) (pair (v 4) (v 5)))))))) pair₆Def :=
  .mk fun v ↦ by
  simp [pair₆Def]; intro e; simp [e]

end

noncomputable def npair : {n : ℕ} → (v : Fin n → V) → V
  |     0, _ => 0
  | _ + 1, v => (pair (v 0) (npair (v ·.succ)))

@[simp] lemma npair_zero (v : Fin 0 → V) : npair v = 0 := by simp [npair]

lemma npair_succ (x) (v : Fin n → V) : npair (x :> v) = (pair (x) (npair v)) := by simp [npair]

noncomputable def unNpair : {n : ℕ} → Fin n → V → V
  |     0, i, _ => i.elim0
  | _ + 1, i, x => Fin.cases (pi₁ x) (fun i ↦ unNpair i (pi₂ x)) i

@[simp] lemma unNpair_npair {n} (i : Fin n) (v : Fin n → V) : unNpair i (npair v) = v i := by
  induction n with
  | zero => simpa [npair, unNpair] using i.elim0
  | succ n ih => cases i using Fin.cases <;> simp [npair, unNpair, *]

section

def _root_.FFL.FirstOrder.Arithmetic.unNpairDef : {n : ℕ} → (i : Fin n) → 𝚺ᴬ₀.Semisentence 2
  | 0,     i => i.elim0
  | n + 1, i =>
    Fin.cases pi₁Def (fun i ↦ .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pi₂Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) (((unNpairDef i) ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))) i

instance unNpair_defined {n} (i : Fin n) : 𝚺ᴬ₀-Function₁[V] unNpair i via unNpairDef i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine ⟨?_⟩
    intro v
    cases i using Fin.cases with
    | zero => simp [unNpairDef, unNpair]
    | succ i => simp [unNpairDef, unNpair, (ih i).iff]

@[aesop 10 safe, simp] instance unNpair_definable {n} (i : Fin n)
    (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁ (unNpair i : V → V) :=
  (unNpair_defined i).to_definable₀

end

lemma nat_cast_pair (n m : ℕ) : ((pair (n) (m)) : ℕ) = (pair ((↑n : V)) ((↑m : V))) := by simp [pair]

lemma nat_pair_eq (m n : ℕ) : (pair (n) (m)) = Nat.pair n m := by simp [pair, Nat.pair]

lemma coe_pair_eq_pair_coe (n m : ℕ) : (Nat.pair n m : V) = (pair ((↑n : V)) ((↑m : V))) := by
  simp [←nat_pair_eq, nat_cast_pair]

end pair

end IOpen

/-! ### Polynomial induction -/


lemma polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (Γ m) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ m]
    {P : V → Prop} (hP : Γᴬ_[m]-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ m := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory this
  intro x; induction x using InductionOnHierarchy.order_induction
  · exact Γ
  · exact m
  · exact hP
  case inst => exact inferInstance
  case ind x IH =>
    rcases Arithmetic.zero_le x with (rfl | pos)
    · exact zero
    · have : x / 2 < x := div_lt_of_pos_of_one_lt pos one_lt_two
      rcases even_or_odd' x with (hx | hx)
      · simpa [←hx] using even (x / 2)
          (by by_contra A; simp at A; simp [show x = 0 from by simpa [A] using hx] at pos)
          (IH (x / 2) this)
      · simpa [←hx] using odd (x / 2) (IH (x / 2) this)

lemma sigma0_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : 𝚺ᴬ₀-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚺 0 (P := P) hP zero even odd

lemma sigma1_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {P : V → Prop}
    (hP : 𝚺ᴬ₁-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚺 1 (P := P) hP zero even odd

lemma pi1_polynomial_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (zero : P 0) (even : ∀ x > 0, P x → P (2 * x)) (odd : ∀ x, P x → P (2 * x + 1)) : ∀ x, P x :=
  polynomial_induction 𝚷 1 (P := P) hP zero even odd

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.Pow2 (from Foundation/FirstOrder/Arithmetic/Exponential/Pow2.lean) -/


section
/-!
# On $\mathrm{Pow2}(x)$ and $\mathrm{BitLen}(x, y)$

$\mathrm{Pow2}(n)$ is a property that holds iff $n = 2^i$ for some $i$.
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

section IOpen

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

def Pow2 (a : V) : Prop := 0 < a ∧ ∀ r ≤ a, 1 < r → r ∣ a → 2 ∣ r

def _root_.FFL.FirstOrder.Arithmetic.pow2Def : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.numeral 0, Semiterm.bvar 0])) ((Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.numeral 1, Semiterm.bvar 0])) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((dvd.val ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((dvd.val ⇜ (Semiterm.numeral 2 :> (Semiterm.bvar 0 :> ![]))))))))))

instance pow2_defined : 𝚺ᴬ₀-Predicate (Pow2 : V → Prop) via pow2Def := .mk fun v ↦ by
  simp [Semiformula.eval_substs, Pow2, pow2Def, le_iff_lt_succ]

instance pow2_definable : 𝚺ᴬ₀-Predicate (Pow2 : V → Prop) := pow2_defined.to_definable

lemma Pow2.pos {a : V} (h : Pow2 a) : 0 < a := h.1

lemma Pow2.dvd {a : V} (h : Pow2 a) {r} (hr : r ≤ a) : 1 < r → r ∣ a → 2 ∣ r := h.2 r hr

@[simp] lemma pow2_one : Pow2 (1 : V) := ⟨by simp, by
  intro r hr hhr hd
  rcases show r = 0 ∨ r = 1 from le_one_iff_eq_zero_or_one.mp hr with (rfl | rfl)
  · simp
  · simp at hhr⟩

@[simp] lemma not_pow2_zero : ¬Pow2 (0 : V) := by
  intro h; have := h.pos; simp at this

lemma Pow2.two_dvd {a : V} (h : Pow2 a) (lt : 1 < a) : 2 ∣ a := h.dvd (le_refl _) lt (by simp)

lemma Pow2.two_dvd' {a : V} (h : Pow2 a) (lt : a ≠ 1) : 2 ∣ a :=
  h.dvd (le_refl _) (by
    by_contra A
    rcases show a = 0 ∨ a = 1 by simpa [le_one_iff_eq_zero_or_one] using A
      with (rfl | rfl) <;> simp at h lt)
    (by simp)

lemma Pow2.of_dvd {a b : V} (h : b ∣ a) : Pow2 a → Pow2 b := by
  intro ha
  have : 0 < b := by
    by_contra e
    have : a = 0 := by simpa [show b = 0 from by simpa using e] using h
    rcases this with rfl
    simpa using ha.pos
  exact ⟨this, fun r hr ltr hb ↦
    ha.dvd (show r ≤ a from le_trans hr (le_of_dvd ha.pos h)) ltr (dvd_trans hb h)⟩

lemma pow2_mul_two {a : V} : Pow2 (2 * a) ↔ Pow2 a :=
  ⟨by intro H
      have : ∀ r ≤ a, 1 < r → r ∣ a → 2 ∣ r := by
        intro r hr ltr dvd
        exact H.dvd (show r ≤ 2 * a from le_trans hr (le_mul_of_one_le_left (by simp) one_le_two))
          ltr (Dvd.dvd.mul_left dvd 2)
      exact ⟨by simpa using H.pos, this⟩,
   by intro H
      exact ⟨by simpa using H.pos, by
        intro r _ hr hd
        rcases two_prime.left_dvd_or_dvd_right_of_dvd_mul hd with (hd | hd)
        · exact hd
        · exact H.dvd (show r ≤ a from le_of_dvd H.pos hd) hr hd⟩⟩

lemma pow2_mul_four {a : V} : Pow2 (4 * a) ↔ Pow2 a := by
  simp [←two_mul_two_eq_four, mul_assoc, pow2_mul_two]

lemma Pow2.elim {p : V} : Pow2 p ↔ p = 1 ∨ ∃ q, p = 2 * q ∧ Pow2 q :=
  ⟨by intro H
      by_cases hp : 1 < p
      · have : 2 ∣ p := H.two_dvd hp
        rcases this with ⟨q, rfl⟩
        right; exact ⟨q, rfl, pow2_mul_two.mp H⟩
      · have : p = 1 := le_antisymm (by simpa using hp) (pos_iff_one_le.mp H.pos)
        left; exact this,
   by rintro (rfl | ⟨q, rfl, hq⟩) <;> simp [pow2_one, pow2_mul_two, *]⟩

@[simp] lemma pow2_two : Pow2 (2 : V) := Pow2.elim.mpr (Or.inr ⟨1, by simp⟩)

lemma Pow2.div_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : Pow2 (p / 2) := by
  rcases Pow2.elim.mp h with (rfl | ⟨q, rfl, pq⟩)
  · simp at ne
  simpa

lemma Pow2.two_mul_div_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : 2 * (p / 2) = p := by
  rcases Pow2.elim.mp h with (rfl | ⟨q, rfl, _⟩)
  · simp at ne
  simp

lemma Pow2.div_two_mul_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : (p / 2) * 2 = p := by
  simp [mul_comm, h.two_mul_div_two ne]

lemma Pow2.elim' {p : V} : Pow2 p ↔ p = 1 ∨ 1 < p ∧ ∃ q, p = 2 * q ∧ Pow2 q := by
  by_cases hp : 1 < p
  · simpa [hp] using Pow2.elim
  · have : p = 0 ∨ p = 1 := le_one_iff_eq_zero_or_one.mp (show p ≤ 1 from by simpa using hp)
    rcases this with (rfl | rfl) <;> simp

section LenBit

/-- $\mathrm{LenBit} (2^i, a) \iff \text{$i$th-bit of $a$ is $1$}$. -/
def LenBit (i a : V) : Prop := ¬2 ∣ (a / i)

def _root_.FFL.FirstOrder.Arithmetic.lenbitDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((divDef.val ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((@HTilde.hTilde _ _ Tilde.instHTilde ((dvd.val ⇜ (Semiterm.numeral 2 :> (Semiterm.bvar 0 :> ![]))))))))

instance lenbit_defined : 𝚺ᴬ₀-Relation (LenBit : V → V → Prop) via lenbitDef := .mk fun v ↦ by
  simp [lenbitDef, LenBit]

instance lenbit_definable : 𝚺ᴬ₀-Relation (LenBit : V → V → Prop) := lenbit_defined.to_definable

lemma LenBit.le {i a : V} (h : LenBit i a) : i ≤ a := by
  by_contra A; simp [LenBit, show a < i from by simpa using A] at h

lemma not_lenbit_of_lt {i a : V} (h : a < i) : ¬LenBit i a := by
  intro A; exact not_le.mpr h A.le

@[simp] lemma LenBit.zero (a : V) : ¬LenBit 0 a := by simp [LenBit]

@[simp] lemma LenBit.on_zero (a : V) : ¬LenBit a 0 := by simp [LenBit]

lemma LenBit.one (a : V) : LenBit 1 a ↔ ¬2 ∣ a := by simp [LenBit]

lemma LenBit.iff_rem {i a : V} : LenBit i a ↔ (a / i) % 2 = 1 := by
  simp only [LenBit]
  rcases mod_two (a / i) with (h | h) <;> simp [h, ←mod_eq_zero_iff_dvd]

lemma not_lenbit_iff_rem {i a : V} : ¬LenBit i a ↔ (a / i) % 2 = 0 := by
  simp [LenBit, ←mod_eq_zero_iff_dvd]

@[simp] lemma LenBit.self {a : V} (pos : 0 < a) : LenBit a a := by simp [LenBit.iff_rem, pos]

lemma LenBit.mod {i a k : V} (h : 2 * i ∣ k) : LenBit i (a % k) ↔ LenBit i a := by
  have : 0 ≤ i := Arithmetic.zero_le i
  rcases (eq_or_lt_of_le this) with (rfl | pos)
  · simp
  rcases h with ⟨k', hk'⟩
  calc
    LenBit i (a % k) ↔ ((a % k) / i) % 2 = 1                          := LenBit.iff_rem
    _                ↔ ((2 * k') * (a / k) + a % k / i) % 2 = 1       := by simp [mul_assoc]
    _                ↔ (((2 * k') * (a / k) * i + a % k) / i) % 2 = 1 := by
      simp [div_mul_add_self, pos]
    _                ↔ ((k * (a / k) + a % k) / i) % 2 = 1            := iff_of_eq (by
      congr 3
      simp [mul_right_comm _ (a / k), mul_right_comm 2 k' i, ←hk'])
    _                ↔ LenBit i a                                     := by
      simp [div_add_mod a k, LenBit.iff_rem]

@[simp] lemma LenBit.mod_two_mul_self {a i : V} : LenBit i (a % (2 * i)) ↔ LenBit i a :=
  LenBit.mod (by simp)

lemma LenBit.add {i a b : V} (h : 2 * i ∣ b) : LenBit i (a + b) ↔ LenBit i a := by
  have : 0 ≤ i := Arithmetic.zero_le i
  rcases (eq_or_lt_of_le this) with (rfl | pos)
  · simp
  rcases h with ⟨b', hb'⟩
  have hb' : b = 2 * b' * i := by simp [hb', mul_right_comm]
  calc
    LenBit i (a + b) ↔ ((a + b) / i) % 2 = 1    := LenBit.iff_rem
    _                ↔ (a / i + 2 * b') % 2 = 1 := by rw [hb', div_add_mul_self _ _ pos]
    _                ↔ LenBit i a               := by simp [LenBit.iff_rem]

lemma LenBit.add_self {i a : V} (h : a < i) : LenBit i (a + i) := by
  have pos : 0 < i := by exact pos_of_gt h
  simp [LenBit.iff_rem, div_add_self_right _ pos, h]

lemma LenBit.add_self_of_not_lenbit {a i : V} (pos : 0 < i) (h : ¬LenBit i a) :
    LenBit i (a + i) := by
  have : a / i % 2 = 0 := by simpa [LenBit.iff_rem] using h
  simp only [iff_rem, pos, div_add_self_right]
  rw [mod_add] <;> simp [this]

lemma LenBit.add_self_of_lenbit {a i : V} (pos : 0 < i) (h : LenBit i a) : ¬LenBit i (a + i) := by
  have : a / i % 2 = 1 := by simpa [LenBit.iff_rem] using h
  simp only [iff_rem, pos, div_add_self_right, mod_two_not_one_iff]
  rw [mod_add] <;> simp [this, one_add_one_eq_two]

lemma LenBit.sub_self_of_lenbit {a i : V} (pos : 0 < i) (h : LenBit i a) : ¬LenBit i (a - i) := by
  intro h'
  have : ¬LenBit i a := by simpa [sub_add_self_of_le h.le] using LenBit.add_self_of_lenbit pos h'
  contradiction

end LenBit

end IOpen

section ISigma0

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

namespace Pow2

lemma mul {a b : V} (ha : Pow2 a) (hb : Pow2 b) : Pow2 (a * b) := by
  wlog hab : a ≤ b
  · simpa [mul_comm] using this hb ha (LT.lt.le (by simpa using hab))
  suffices ∀ b : V, ∀ a ≤ b, Pow2 a → Pow2 b → Pow2 (a * b) by
    exact this b a hab ha hb
  intro b
  induction b using ISigma0.order_induction
  · aesop (config := { terminal := true })
  case ind IH a b IH =>
    intro a hab ha hb
    have : a = 1 ∨ 1 < a ∧ ∃ a', a = 2 * a' ∧ Pow2 a' := Pow2.elim'.mp ha
    rcases this with (rfl | ⟨lta, a, rfl, ha⟩)
    · simpa using hb
    · have : b = 1 ∨ 1 < b ∧ ∃ b', b = 2 * b' ∧ Pow2 b' := Pow2.elim'.mp hb
      rcases this with (rfl | ⟨ltb, b, rfl, hb⟩)
      · simpa using ha
      · have ltb : b < 2 * b := lt_two_mul_self (pos_iff_ne_zero.mpr <| by rintro rfl; simp at ltb)
        have hab : a ≤ b := le_of_mul_le_mul_left hab (by simp)
        have : Pow2 (a * b) := IH b ltb a hab (by assumption) (by assumption)
        suffices Pow2 (4 * a * b) by
          have : (2 * a) * (2 * b) = 4 * a * b := by
            simp [mul_assoc, mul_left_comm a 2 b, ←two_mul_two_eq_four]
          simpa [this]
        simpa [mul_assoc, pow2_mul_four] using this

@[simp] lemma mul_iff {a b : V} : Pow2 (a * b) ↔ Pow2 a ∧ Pow2 b :=
  ⟨fun h ↦ ⟨h.of_dvd (by simp), h.of_dvd (by simp)⟩, by rintro ⟨ha, hb⟩; exact ha.mul hb⟩

@[simp] lemma sq_iff {a : V} : Pow2 (a^2) ↔ Pow2 a := by
  simp [_root_.sq]

lemma sq {a : V} : Pow2 a → Pow2 (a^2) := by
  simp [_root_.sq]

lemma dvd_of_le {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b → a ∣ b := by
  suffices  ∀ b : V, ∀ a ≤ b, Pow2 a → Pow2 b → a ∣ b by
    intro hab; exact this b a hab ha hb
  intro b; induction b using ISigma0.order_induction
  · aesop (config := { terminal := true })
  case ind b IH =>
    intro a hab ha hb
    have : b = 1 ∨ 1 < b ∧ ∃ b', b = 2 * b' ∧ Pow2 b' := Pow2.elim'.mp hb
    rcases this with (rfl | ⟨ltb, b, rfl, hb⟩)
    · rcases le_one_iff_eq_zero_or_one.mp hab with (rfl | rfl) <;> simp
      · simp at ha
    · have : a = 1 ∨ 1 < a ∧ ∃ a', a = 2 * a' ∧ Pow2 a' := Pow2.elim'.mp ha
      rcases this with (rfl | ⟨lta, a, rfl, ha⟩)
      · simp
      · have ltb : b < 2 * b := lt_two_mul_self (pos_iff_ne_zero.mpr <| by rintro rfl; simp at ltb)
        have hab : a ≤ b := le_of_mul_le_mul_left hab (by simp)
        exact mul_dvd_mul_left 2 <| IH b ltb a hab (by assumption) (by assumption)

lemma le_iff_dvd {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b ↔ a ∣ b :=
  ⟨Pow2.dvd_of_le ha hb, le_of_dvd hb.pos⟩

lemma two_le {a : V} (pa : Pow2 a) (ne1 : a ≠ 1) : 2 ≤ a :=
  le_of_dvd pa.pos (pa.two_dvd' ne1)

lemma le_iff_lt_two {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b ↔ a < 2 * b := by
  constructor
  · intro h; exact lt_of_le_of_lt h (lt_two_mul_self hb.pos)
  · intro h
    by_cases ea : a = 1
    · rcases ea with rfl
      simpa [←pos_iff_one_le] using hb.pos
    · suffices a ∣ b from le_of_dvd hb.pos this
      have : a / 2 ∣ b := by
        have : 2 * (a / 2) ∣ 2 * b := by
          simpa [ha.two_mul_div_two ea] using dvd_of_le ha (by simpa using hb) (LT.lt.le h)
        exact (mul_dvd_mul_iff_left (by simp)).mp this
      rcases this with ⟨b', rfl⟩
      have hb' : Pow2 b' := (show Pow2 (a / 2) ∧ Pow2 b' by simpa using hb).2
      have : 2 ∣ b' := hb'.two_dvd' (by rintro rfl; simp [ha.two_mul_div_two ea] at h)
      rcases this with ⟨b'', rfl⟩
      simp [←mul_assoc, ha.div_two_mul_two ea]

lemma lt_iff_two_mul_le {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a < b ↔ 2 * a ≤ b := by
  by_cases eb : b = 1
  · simp [eb, ←lt_two_iff_le_one]
  · rw [←hb.two_mul_div_two eb]; simp [le_iff_lt_two ha (hb.div_two eb)]

lemma sq_or_dsq {a : V} (pa : Pow2 a) : ∃ b, a = b^2 ∨ a = 2 * b^2 := by
  suffices ∃ b ≤ a, a = b^2 ∨ a = 2 * b^2 by
    rcases this with ⟨b, _, h⟩
    exact ⟨b, h⟩
  induction a using ISigma0.order_induction
  · aesop (config := { terminal := true })
  case ind a IH =>
    rcases Pow2.elim'.mp pa with (rfl | ⟨ha, a, rfl, pa'⟩)
    · exact ⟨1, by simp⟩
    · have : 0 < a := by simpa [←pos_iff_one_le] using one_lt_iff_two_le.mp ha
      rcases IH a (lt_mul_of_one_lt_left this one_lt_two) pa' with ⟨b, _, (rfl | rfl)⟩
      · exact ⟨b, le_trans (by simp) le_two_mul_left, by right; rfl⟩
      · exact ⟨2 * b, by simpa using le_trans (by simp) le_two_mul_left,
        by left; simp [_root_.sq, mul_assoc, mul_left_comm]⟩

lemma sqrt {a : V} (h : Pow2 a) (hsq : (√a) ^ 2 = a) : Pow2 (√a) := by
  rw [←hsq] at h; simpa using h

@[simp] lemma not_three : ¬Pow2 (3 : V) := by
  intro h
  have : (2 : V) ∣ 3 := h.two_dvd (by simp [←two_add_one_eq_three])
  simp [←two_add_one_eq_three, ←mod_eq_zero_iff_dvd] at this

lemma four_le {i : V} (hi : Pow2 i) (lt : 2 < i) : 4 ≤ i := by
  by_contra A
  have : i ≤ 3 := by simpa [←three_add_one_eq_four, ←le_iff_lt_succ] using A
  rcases le_three_iff_eq_zero_or_one_or_two_or_three.mp this with (rfl | rfl | rfl | rfl) <;>
    simp at lt hi

lemma mul_add_lt_of_mul_lt_of_pos {a b p q : V} (hp : Pow2 p) (hq : Pow2 q)
    (h : a * p < q) (hb : b < p) (hbq : b < q) : a * p + b < q := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [hbq]
  have : p ∣ q :=
    dvd_of_le hp hq (le_of_lt <| lt_of_le_of_lt (le_mul_of_pos_left pos) h)
  rcases this with ⟨q, rfl⟩
  have : a < q := lt_of_mul_lt_mul_right (a := p) (by simpa [mul_comm] using h)
  calc
    a * p + b < (a + 1) * p := by simp [add_mul, hb]
    _         ≤ p * q       := by
      simpa [mul_comm p q] using mul_le_mul_right (lt_iff_succ_le.mp this)

end Pow2

lemma LenBit.mod_pow2 {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : i < j) :
    LenBit i (a % j) ↔ LenBit i a :=
  LenBit.mod (by rw [←Pow2.le_iff_dvd] <;> simp [pi, pj, ←Pow2.lt_iff_two_mul_le, h])

lemma LenBit.add_pow2 {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : i < j) :
    LenBit i (a + j) ↔ LenBit i a :=
  LenBit.add (by rw [←Pow2.le_iff_dvd] <;> simp [pi, pj, ←Pow2.lt_iff_two_mul_le, h])

lemma LenBit.add_pow2_iff_of_lt {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : a < j) :
    LenBit i (a + j) ↔ i = j ∨ LenBit i a := by
  rcases show i < j ∨ i = j ∨ i > j from lt_trichotomy i j with (hij | rfl | hij)
  · simp [LenBit.add_pow2 pi pj hij, hij.ne]
  · simp [LenBit.add_self h]
  · have : a + j < i := calc
      a + j < 2 * j  := by simp [two_mul, h]
      _     ≤ i      := (pj.lt_iff_two_mul_le pi).mp hij
    simp [not_lenbit_of_lt this, not_lenbit_of_lt (show a < i from lt_trans h hij), hij.ne.symm]

lemma lenbit_iff_add_mul {i a : V} (hi : Pow2 i) :
    LenBit i a ↔ ∃ k, ∃ r < i, a = k * (2 * i) + i + r := by
  constructor
  · intro h
    have : 2 * ((a / i) / 2) + 1 = a / i := by
      simpa [LenBit.iff_rem.mp h] using div_add_mod (a / i) 2
    have : a = ((a / i) / 2) * (2 * i) + i + (a % i) := calc
      a = i * (a / i) + (a % i)                  := Eq.symm <| div_add_mod a i
      _ = i * (2 * ((a / i) / 2) + 1) + (a % i) := by simp [this]
      _ = ((a / i) / 2) * (2 * i) + i + (a % i) := by
        simp [mul_add, ←mul_assoc, mul_comm i 2, mul_comm (2 * i)]
    exact ⟨(a / i) / 2, a % i, by simp [hi.pos], this⟩
  · rintro ⟨k, r, h, rfl⟩
    simp [LenBit.iff_rem, ←mul_assoc, add_assoc, div_mul_add_self, hi.pos, h]

lemma not_lenbit_iff_add_mul {i a : V} (hi : Pow2 i) :
    ¬LenBit i a ↔ ∃ k, ∃ r < i, a = k * (2 * i) + r := by
  constructor
  · intro h
    have : 2 * ((a / i) / 2) = a / i := by
      simpa [not_lenbit_iff_rem.mp h] using div_add_mod (a / i) 2
    have : a = ((a / i) / 2) * (2 * i) + (a % i) := calc
      a = i * (a / i) + (a % i)              := Eq.symm <| div_add_mod a i
      _ = i * (2 * ((a / i) / 2)) + (a % i) := by simp [this]
      _ = ((a / i) / 2) * (2 * i) + (a % i) := by simp [←mul_assoc, mul_comm i 2, mul_comm (2 * i)]
    exact ⟨(a / i) / 2, a % i, by simp [hi.pos], this⟩
  · rintro ⟨k, r, h, rfl⟩
    simp [not_lenbit_iff_rem, ←mul_assoc, div_mul_add_self, hi.pos, h]

lemma lenbit_mul_add {i j a r : V} (pi : Pow2 i) (pj : Pow2 j) (hr : r < j) :
    LenBit (i * j) (a * j + r) ↔ LenBit i a := by
  by_cases h : LenBit i a
  · suffices LenBit (i * j) (a * j + r) by simpa [h]
    rcases (lenbit_iff_add_mul pi).mp h with ⟨a, b, hb, rfl⟩
    have : b * j + r < i * j :=
      pj.mul_add_lt_of_mul_lt_of_pos
        (by simp [pi, pj]) ((mul_lt_mul_iff_left₀ pj.pos).mpr hb)
        hr (lt_of_lt_of_le hr <| le_mul_of_pos_left <| pi.pos)
    exact
      (lenbit_iff_add_mul (by simp [pi, pj])).mpr
        ⟨a, b * j + r, this, by simp [add_mul, add_assoc, mul_assoc]⟩
  · suffices ¬LenBit (i * j) (a * j + r) by simpa [h]
    rcases (not_lenbit_iff_add_mul pi).mp h with ⟨a, b, hb, rfl⟩
    have : b * j + r < i * j :=
      pj.mul_add_lt_of_mul_lt_of_pos
        (by simp [pi, pj]) ((mul_lt_mul_iff_left₀ pj.pos).mpr hb)
        hr (lt_of_lt_of_le hr <| le_mul_of_pos_left <| pi.pos)
    exact
      (not_lenbit_iff_add_mul (by simp [pi, pj])).mpr
        ⟨a, b * j + r, this, by simp [add_mul, add_assoc, mul_assoc]⟩

lemma lenbit_add_pow2_iff_of_not_lenbit {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : ¬LenBit j a) :
    LenBit i (a + j) ↔ i = j ∨ LenBit i a := by
  rcases show i < j ∨ i = j ∨ i > j from lt_trichotomy i j with (hij | rfl | hij)
  · simp [LenBit.add_pow2 pi pj hij, hij.ne]
  · simp [LenBit.add_self_of_not_lenbit pi.pos, h]
  · suffices LenBit i (a + j) ↔ LenBit i a by simpa [ne_of_gt hij]
    have : 2 * j ∣ i := Pow2.dvd_of_le (by simp [pj]) pi <| (pj.lt_iff_two_mul_le pi).mp hij
    rcases this with ⟨i, rfl⟩
    rcases (not_lenbit_iff_add_mul pj).mp h with ⟨a, r, hr, rfl⟩
    have pi' : Pow2 i := And.right (by simpa using pi)
    have pj' : Pow2 j := And.left (by simpa using pi)
    calc
      LenBit (2 * j * i) (a * (2 * j) + r + j) ↔ LenBit (i * (2 * j)) (a * (2 * j) + (r + j)) := by
        simp [mul_comm (2 * j), add_assoc]
      _                                        ↔ LenBit i a                                   :=
        lenbit_mul_add pi' (by simpa using pj') (by simp [two_mul, hr])
      _                                        ↔ LenBit (i * (2 * j)) (a * (2 * j) + r)       :=
        Iff.symm <| lenbit_mul_add pi' (by simpa using pj') (lt_of_lt_of_le hr <| by simp)
      _                                        ↔ LenBit (2 * j * i) (a * (2 * j) + r)         := by
        simp [mul_comm]

lemma lenbit_sub_pow2_iff_of_lenbit {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : LenBit j a) :
    LenBit i (a - j) ↔ i ≠ j ∧ LenBit i a := by
  generalize ha' : a - j = a'
  have h' : ¬LenBit j a' := by simpa [←ha'] using LenBit.sub_self_of_lenbit pj.pos h
  have : a = a' + j := by simp [←ha', sub_add_self_of_le h.le]
  rcases this with rfl
  have e : LenBit i (a' + j) ↔ i = j ∨ LenBit i a' := lenbit_add_pow2_iff_of_not_lenbit pi pj h'
  suffices LenBit i a' → ¬i = j by simpa [e, and_or_left]
  rintro _ rfl; contradiction

end ISigma0

end FFL.FirstOrder.Arithmetic
end


