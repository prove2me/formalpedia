-- Prove2me | Definitions.hex_88.hex_a3.Def_ZF209Chunk08_g2u
-- name    : ZF209Chunk08_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:11:58.60133+00:00
-- url     : https://prove2.me/theorems/88a33ec2-e69d-5d92-aba1-b2fef22ab819
-- title:
--   ZF209Chunk08_g2u
-- statement:
--   ZF209Chunk08_g2u is the next chunk in the ZF209 development, following the published ZF209Chunk07_g2u chunk. It continues the definability hierarchy argument, importing only the published predecessor chunk.

module

public import Definitions.hex_00.hex_14.Def_ZF209Chunk07_g2u
public import Mathlib.Algebra.Prime.Lemmas

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Arithmetic.PeanoMinus.Functions (from Vendor/Foundation/FirstOrder/Arithmetic/PeanoMinus/Functions.lean) -/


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
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)])])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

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
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)])]))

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
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 1), (Semiterm.bvar 0)]) (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (dvd.val ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))))

instance isPrime_defined : 𝚺ᴬ₀-Predicate (fun a : V ↦ IsPrime a) via isPrime :=
  .mk fun v ↦ by
  simp [Semiformula.eval_substs, IsPrime, isPrime]

end Prime

/-! ### Minimum -/

section min

def min.dfn : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 1), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))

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
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 1), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))

set_option linter.flexible false in
instance max_defined : 𝚺ᴬ₀-Function₂[V] max via max.dfn :=
  .mk fun v ↦ by simp [max.dfn]; grind

instance max_definable (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₂[V] max := max_defined.to_definable₀

instance max_polybounded : Bounded₂ (max : V → V → V) :=
  ⟨(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), fun v ↦ by simp⟩

end max

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.TA.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/TA/Basic.lean) -/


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
/-! unit: Foundation.FirstOrder.Arithmetic.Schemata (from Vendor/Foundation/FirstOrder/Arithmetic/Schemata.lean) -/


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
  (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.numeral 0) :> (![]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.bvar 0) :> (![]))) (φ ⇜ ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) :> (![]))))) (∀¹ (φ ⇜ ((Semiterm.bvar 0) :> (![]))))))

def orderInd {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.ballLT (Semiterm.bvar 0) (φ ⇜ ((Semiterm.bvar 0) :> (![])))) (φ ⇜ ((Semiterm.bvar 0) :> (![]))))) (∀¹ (φ ⇜ ((Semiterm.bvar 0) :> (![])))))

def leastNumber {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow (∃¹ (φ ⇜ ((Semiterm.bvar 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((Semiterm.bvar 0) :> (![]))) (Semiformula.ballLT (Semiterm.bvar 0) (@HTilde.hTilde _ _ Tilde.instHTilde (φ ⇜ ((Semiterm.bvar 0) :> (![]))))))))

def collectionAxiom {ξ} (φ : Semiformula L ξ 2) : Formula L ξ :=
  (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (φ ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))) (∃¹ (Semiformula.ballLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 1) (φ ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))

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

@[elab_as_elim]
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

@[elab_as_elim]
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
          (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      · apply HierarchySymbol.Definable.arithmetic_bounded_comp₁ (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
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
      apply HierarchySymbol.Definable.arithmetic_ball_blt (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      apply HierarchySymbol.Definable.not
      apply HierarchySymbol.Definable.arithmetic_bounded_comp₁
        (hP := by simpa using hP) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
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

@[elab_as_elim] lemma ISigma0.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 0 hP zero succ

@[elab_as_elim] lemma ISigma1.sigma1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 1 hP zero succ

@[elab_as_elim] lemma ISigma1.pi1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚷 1 hP zero succ

@[elab_as_elim] lemma ISigma0.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 0 hP ind

@[elab_as_elim] lemma ISigma1.sigma1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 1 hP ind

@[elab_as_elim] lemma ISigma1.pi1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚷 1 hP ind

lemma ISigma0.least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : 𝚺ᴬ₀.DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z :=
  InductionOnHierarchy.least_number 𝚺 0 hP h

@[elab_as_elim] lemma ISigma1.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
    {P : V → Prop} (hP : Γᴬ_[1].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction_sigma Γ 1 hP zero succ

@[elab_as_elim] lemma ISigma1.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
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
/-! unit: ModelPeanoBasis (from ProofSources/ModelPeanoBasis.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/- Arbitrary-PA-model basis pilot. Induction explicitly requires an arithmetic formula;
this does not promote the existing Nat-only replay or supply its definability witnesses. -/
abbrev NSet (M : Type*) := M → Prop
def an (p q : Prop) := ¬ (p → ¬ q)
def iffP (p q : Prop) := an (p → q) (q → p)
def ex (p : M → Prop) := ¬ ∀ x, ¬ p x
def sb (a : M) (p : M → Prop) := ∀ y, y=a → ∀ x, x=y → p x
def eqs (A B : NSet M) := ∀ x, iffP (A x) (B x)
noncomputable def the (A : NSet M) : M :=
 by
 classical
 exact if h : ∃ a, ∀ x, A x ↔ x=a then Classical.choose h else 0

theorem an_iff (p q : Prop) : an p q ↔ p ∧ q := by
 classical
 constructor
 · intro h
   have hp : p := Classical.byContradiction (fun hn => h (fun h => False.elim (hn h)))
   exact ⟨hp,Classical.byContradiction (fun hn => h (fun _ => hn))⟩
 · rintro ⟨hp,hq⟩ hn; exact hn hp hq
theorem iffP_iff (p q : Prop) : iffP p q ↔ (p ↔ q) := by
 rw [iffP,an_iff]; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem ex_iff (p : M → Prop) : ex p ↔ ∃ x,p x := by
 classical
 constructor
 · intro h; apply Classical.byContradiction; intro hn; exact h (fun x hx => hn ⟨x,hx⟩)
 · rintro ⟨x,hx⟩ hn; exact hn x hx
theorem sb_iff (a : M) (p : M → Prop) : sb a p ↔ p a :=
 ⟨fun h => h a rfl a rfl,fun h y hy x hx => by simpa [hx,hy] using h⟩
theorem eqs_iff (A B : NSet M) : eqs A B ↔ ∀ x,A x ↔ B x :=
 ⟨fun h x => (iffP_iff _ _).mp (h x),fun h x => (iffP_iff _ _).mpr (h x)⟩

theorem ax_1 (a b : Prop) : a → b → a := fun ha _ => ha
theorem ax_2 (a b c : Prop) : (a → b → c) → (a → b) → a → c := fun h g x => h x (g x)
theorem ax_3 (a b : Prop) : (¬ a → ¬ b) → b → a := by
 classical
 exact fun h hb => Classical.byContradiction (fun ha => h ha hb)
theorem ax_mp (a b : Prop) : (a → b) → a → b := fun h => h
theorem itru : True := True.intro
/-- Open proof premise means universal validity, not one arbitrary assignment. -/
theorem ax_gen (p : M → Prop) : (∀ x,p x) → ∀ x,p x := fun h => h
theorem ax_4 (p q : M → Prop) : (∀ x,p x → q x) → (∀ x,p x) → ∀ x,q x := fun h g x => h x (g x)
theorem ax_5 (p : Prop) : p → ∀ _x : M,p := fun h _ => h
theorem ax_6 (a : M) : ex (fun x => x=a) := (ex_iff _).mpr ⟨a,rfl⟩
theorem ax_7 (a b c : M) : a=b → a=c → b=c := fun h g => h.symm.trans g
theorem ax_10 (p : M → Prop) : (¬ ∀ x,p x) → ∀ _x : M,¬ ∀ x,p x := fun h _ => h
theorem ax_11 (p : M → M → Prop) : (∀ x y,p x y) → ∀ y x,p x y := fun h y x => h x y
theorem ax_12 (x a : M) (p : M → Prop) : x=a → p x → ∀ y,y=a → p y := by
 intro h hp y hy; have : y=x := hy.trans h.symm; simpa [this] using hp
theorem elabThm (a : M) (p : M → Prop) : iffP (p a) (sb a p) :=
 (iffP_iff _ _).mpr (sb_iff _ _).symm
theorem ax_8 (a b : M) (A : NSet M) : a=b → A a → A b := fun h => h ▸ id
theorem peano1 (a : M) : a+1 ≠ 0 := by
 have h : 0<a+1 := by have := Arithmetic.zero_le a; exact lt_of_lt_of_le Arithmetic.zero_lt_one (by simpa using add_le_add_right this 1)
 exact ne_of_gt h
theorem peano2 (a b : M) : iffP (a+1=b+1) (a=b) :=
 (iffP_iff _ _).mpr ⟨fun h => add_right_cancel h,fun h => by rw [h]⟩

/-- Induction is restricted to an actual arithmetic formula and parameter
assignment. No induction axiom for arbitrary semantic predicates is assumed. -/
theorem peano5_formula (φ : ArithmeticSemiformula Nat 1) (e : Nat → M) :
 sb 0 (fun x => φ.Eval ![x] e) →
 (∀x,φ.Eval ![x] e → sb (x+1) (fun x => φ.Eval ![x] e)) →
 ∀x,φ.Eval ![x] e := by
 letI : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
   models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
 intro hz hs
 exact InductionScheme.succ_induction (V := M) (C := Set.univ)
   (P := fun x => φ.Eval ![x] e) ⟨e,φ,True.intro,fun _ => Iff.rfl⟩
   ((sb_iff (M := M) 0 (fun x => φ.Eval ![x] e)).mp hz)
   (fun x hx => (sb_iff (M := M) (x+1) (fun x => φ.Eval ![x] e)).mp (hs x hx))
theorem theid (A : NSet M) (a : M) : eqs A (fun x => x=a) → the A=a := by
 intro h
 have hA := (eqs_iff _ _).mp h
 have hex : ∃ a,∀ x,A x ↔ x=a := ⟨a,hA⟩
 simp only [the]; rw [dif_pos hex]
 have hc := Classical.choose_spec hex
 exact (hA _).mp ((hc _).mpr rfl)
theorem the0 (A : NSet M) : (¬ ex (fun y => eqs A (fun x => x=y))) → the A=0 := by
 intro h
 have hn : ¬ ∃ a,∀ x,A x ↔ x=a := by
   rintro ⟨a,ha⟩
   exact h ((ex_iff _).mpr ⟨a,(eqs_iff _ _).mpr ha⟩)
 simp only [the]; rw [dif_neg hn]
theorem addeq (a b c d : M) : a=b → c=d → a+c=b+d := by intro h g; subst b; subst d; rfl
theorem muleq (a b c d : M) : a=b → c=d → a*c=b*d := by intro h g; subst b; subst d; rfl
theorem add0 (a : M) : a+0=a := by simp
theorem addS (a b : M) : a+(b+1)=(a+b+1) := by simp [add_assoc]
theorem mul0 (a : M) : a*0=0 := by simp
theorem mulS (a b : M) : a*(b+1)=a*b+a := by simp [mul_add]
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelFormulaCertificates (from ProofSources/ModelFormulaCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Explicit formalism witness at a common parameter assignment. No arbitrary
semantic predicate is presumed arithmetically definable. -/
structure FormulaCertificate (e : Nat → M) (n : Nat) (P : (Fin n → M) → Prop) where
 formula : ArithmeticSemiformula Nat n
 correct : ∀ v, P v ↔ formula.Eval v e

namespace FormulaCertificate
variable {e : Nat → M} {n : Nat} {P Q : (Fin n → M) → Prop}

def neg (a : FormulaCertificate e n P) : FormulaCertificate e n (fun v => ¬P v) where
 formula := ∼a.formula
 correct := by intro v; simp [←a.correct]

def imp (a : FormulaCertificate e n P) (b : FormulaCertificate e n Q) :
 FormulaCertificate e n (fun v => P v → Q v) where
 formula := a.formula 🡒 b.formula
 correct := by intro v; simp [←a.correct,←b.correct]

def conj (a : FormulaCertificate e n P) (b : FormulaCertificate e n Q) :
 FormulaCertificate e n (fun v => P v ∧ Q v) where
 formula := a.formula ⋏ b.formula
 correct := by intro v; simp [←a.correct,←b.correct]

def all {P : (Fin (n+1) → M) → Prop} (a : FormulaCertificate e (n+1) P) :
 FormulaCertificate e n (fun v => ∀x,P (x :> v)) where
 formula := ∀¹ a.formula
 correct := by intro v; simp [←a.correct]

def ex {P : (Fin (n+1) → M) → Prop} (a : FormulaCertificate e (n+1) P) :
 FormulaCertificate e n (fun v => ∃x,P (x :> v)) where
 formula := ∃¹ a.formula
 correct := by intro v; simp [←a.correct]

/-- Adapter for the MM0 induction axiom, using the actual supplied formalism.
This is not an unrestricted induction principle for semantic predicates. -/
theorem induction {P : (Fin 1 → M) → Prop} (a : FormulaCertificate e 1 P)
 (hz : P ![0]) (hs : ∀x,P ![x] → P ![x+1]) : ∀x,P ![x] := by
 have h := peano5_formula a.formula e
 have h0 : sb 0 (fun x => a.formula.Eval ![x] e) :=
   (sb_iff (M := M) 0 (fun x => a.formula.Eval ![x] e)).mpr ((a.correct _).mp hz)
 have hstep : ∀x,a.formula.Eval ![x] e → sb (x+1) (fun x => a.formula.Eval ![x] e) := by
   intro x hx
   apply (sb_iff (M := M) (x+1) (fun x => a.formula.Eval ![x] e)).mpr
   exact (a.correct _).mp (hs x ((a.correct _).mpr hx))
 intro x
 exact (a.correct _).mpr (h h0 hstep x)
end FormulaCertificate
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelDescriptionCertificates (from ProofSources/ModelDescriptionCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano

/-- The first bound variable is the proposed unique witness; remaining bound
variables and all free parameters are preserved. -/
def descriptionUnique {n} (φ : ArithmeticSemiformula Nat (n+1)) :
 ArithmeticSemiformula Nat (n+1) :=
 φ ⋏ (∀¹ ((Rew.bind (L := ℒₒᵣ)
   (Semiterm.bvar 0 :> fun i => Semiterm.bvar i.succ.succ) Semiterm.fvar ▹ φ) 🡒 (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))

def descriptionExistsLift {n} (φ : ArithmeticSemiformula Nat (n+1)) :
 ArithmeticSemiformula Nat (n+1) :=
 Rew.bind (L := ℒₒᵣ) (fun i => Semiterm.bvar i.succ) Semiterm.fvar ▹
   (∃¹ descriptionUnique φ)

/-- Explicit arithmetic graph of MM0's unique-or-zero description operator.
Failure of uniqueness includes both empty and multiple-witness predicates. -/
def descriptionGraph {n} (φ : ArithmeticSemiformula Nat (n+1)) :
 ArithmeticSemiformula Nat (n+1) :=
 descriptionUnique φ ⋎ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) ⋏ ∼descriptionExistsLift φ)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma descriptionUnique_eval {n} (φ : ArithmeticSemiformula Nat (n+1))
 (e : Nat → M) (y : M) (v : Fin n → M) :
 (descriptionUnique φ).Eval (y :> v) e ↔
 φ.Eval (y :> v) e ∧ ∀x,φ.Eval (x :> v) e → x=y := by
 simp [descriptionUnique,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']

lemma descriptionExistsLift_eval {n} (φ : ArithmeticSemiformula Nat (n+1))
 (e : Nat → M) (y : M) (v : Fin n → M) :
 (descriptionExistsLift φ).Eval (y :> v) e ↔
 ∃x,φ.Eval (x :> v) e ∧ ∀z,φ.Eval (z :> v) e → z=x := by
 rw [descriptionExistsLift,Semiformula.eval_rew]
 simp [descriptionUnique_eval,Function.comp_def,Matrix.comp_vecCons']

lemma descriptionGraph_eval {n} (φ : ArithmeticSemiformula Nat (n+1))
 (e : Nat → M) (y : M) (v : Fin n → M) :
 (descriptionGraph φ).Eval (y :> v) e ↔
 (φ.Eval (y :> v) e ∧ ∀x,φ.Eval (x :> v) e → x=y) ∨
 (y=0 ∧ ¬∃x,φ.Eval (x :> v) e ∧ ∀z,φ.Eval (z :> v) e → z=x) := by
 simp [descriptionGraph,descriptionUnique_eval,descriptionExistsLift_eval]

lemma the_graph (P : M → Prop) (y : M) :
 ((P y ∧ ∀x,P x → x=y) ∨ (y=0 ∧ ¬∃a,P a ∧ ∀x,P x → x=a)) ↔ y=the P := by
 classical
 by_cases h : ∃a,∀x,P x ↔ x=a
 · obtain ⟨a,ha⟩ := h
   have ht : the P=a := theid P a ((eqs_iff _ _).mpr ha)
   rw [ht]
   constructor
   · rintro (⟨hy,_⟩ | ⟨_,hn⟩)
     · exact (ha y).mp hy
     · exact False.elim (hn ⟨a,(ha a).mpr rfl,fun x hx => (ha x).mp hx⟩)
   · intro hy
     subst y
     exact Or.inl ⟨(ha a).mpr rfl,fun x hx => (ha x).mp hx⟩
 · have hn : ¬∃a,P a ∧ ∀x,P x → x=a := by
     rintro ⟨a,ha,hu⟩
     apply h
     refine ⟨a,fun x => ⟨hu x,?_⟩⟩
     intro hx
     simpa only [hx] using ha
   have ht : the P=0 := by simp only [the]; rw [dif_neg h]
   rw [ht]
   constructor
   · rintro (⟨hy,hu⟩ | ⟨hy,_⟩)
     · exact False.elim (hn ⟨y,hy,hu⟩)
     · exact hy
   · intro hy
     exact Or.inr ⟨hy,hn⟩

namespace FormulaCertificate
end FormulaCertificate
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelGraphSubstitutionCertificates (from ProofSources/ModelGraphSubstitutionCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano

/-- Actual arithmetic graph formalism. The output is bound variable zero;
inputs follow it. A certificate is supplied, never inferred for arbitrary F. -/
structure FunctionGraphCertificate {M : Type*} [ORingStructure M]
 (e : Nat → M) (n : Nat) (F : (Fin n → M) → M) where
 formula : ArithmeticSemiformula Nat (n+1)
 correct : ∀ v y, formula.Eval (y :> v) e ↔ y=F v

/-- Replace the first argument of a predicate by a graph-defined value, while
retaining all remaining arguments and the same free-parameter assignment. -/
def graphSubstitutionFormula {n}
 (graph predicate : ArithmeticSemiformula Nat (n+1)) : ArithmeticSemiformula Nat n :=
 ∃¹ (graph ⋏ predicate)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace FunctionGraphCertificate

def substitute {e : Nat → M} {n} {F : (Fin n → M) → M}
 (g : FunctionGraphCertificate e n F)
 {P : (Fin (n+1) → M) → Prop} (p : FormulaCertificate e (n+1) P) :
 FormulaCertificate e n (fun v => P (F v :> v)) where
 formula := graphSubstitutionFormula g.formula p.formula
 correct := by
   intro v
   change P (F v :> v) ↔ ∃ y, g.formula.Eval (y :> v) e ∧ p.formula.Eval (y :> v) e
   simp only [g.correct, ←p.correct]
   constructor
   · intro h; exact ⟨F v,rfl,h⟩
   · rintro ⟨y,rfl,h⟩; exact h

/-- The description construction produces actual graph formalism for its
unique-or-zero function, with no uniqueness assumption on the predicate. -/
def ofDescription {e : Nat → M} {n}
 {P : (Fin (n+1) → M) → Prop} (p : FormulaCertificate e (n+1) P) :
 FunctionGraphCertificate e n (fun v => the (fun y => P (y :> v))) where
 formula := descriptionGraph p.formula
 correct := by
   intro v y
   rw [descriptionGraph_eval (M := M)]
   simp only [←p.correct]
   exact the_graph (fun x => P (x :> v)) y

end FunctionGraphCertificate
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelReplayCertificateHelpers (from ProofSources/ModelReplayCertificateHelpers.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace FormulaCertificate
/-- Insert one actual parameter, reindexing all existing free variables. -/
def prependParameter {e : Nat → M} {n} {P : (Fin n → M) → Prop}
 (p : FormulaCertificate e n P) (a : M) :
 FormulaCertificate (fun i => Nat.casesOn i a e) n P where
 formula := Rew.bind (L := ℒₒᵣ) Semiterm.bvar (fun i => Semiterm.fvar (i+1)) ▹ p.formula
 correct := by
   intro v
   rw [Semiformula.eval_rew]
   simpa [Function.comp_def] using p.correct v

/-- Literal existential-addition definition of a bounded strict comparison.
Uses actual supplied predicate formalism, not a truth-value oracle. -/
def boundedAll {e : Nat → M} {P : M → Prop}
 (p : FormulaCertificate e 1 (fun v => P (v 0))) :
 FormulaCertificate e 1 (fun v => ∀y,(∃q,(y+1)+q=v 0) → P y) where
 formula := ∀¹ ((∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 2)])) 🡒
   (Rew.bind (L := ℒₒᵣ) ![#0] Semiterm.fvar ▹ p.formula))
 correct := by
   intro v
   simp [Semiformula.eval_rew,Function.comp_def]
   constructor
   · intro h y q hy
     exact (p.correct (fun _ => y)).mp (h y q hy)
   · intro h y q hy
     exact (p.correct (fun _ => y)).mpr (h y q hy)
end FormulaCertificate
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelGraphEqualityCertificate (from ProofSources/ModelGraphEqualityCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def FormulaCertificate.reindexParameters {e : Nat → M} {n} {P : (Fin n → M) → Prop}
 (p : FormulaCertificate e n P) (e' : Nat → M) (σ : Nat → Nat)
 (h : ∀i,e' (σ i)=e i) : FormulaCertificate e' n P where
 formula := Rew.bind (L := ℒₒᵣ) Semiterm.bvar (fun i => Semiterm.fvar (σ i)) ▹ p.formula
 correct := by
   intro v
   rw [Semiformula.eval_rew]
   simpa [Function.comp_def,h] using p.correct v

namespace FunctionGraphCertificate

def prependParameter {e : Nat → M} {n} {F : (Fin n → M) → M}
 (g : FunctionGraphCertificate e n F) (a : M) :
 FunctionGraphCertificate (fun i => Nat.casesOn i a e) n F where
 formula := Rew.bind (L := ℒₒᵣ) Semiterm.bvar (fun i => Semiterm.fvar (i+1)) ▹ g.formula
 correct := by
   intro v y
   rw [Semiformula.eval_rew]
   simpa [Function.comp_def] using g.correct v y

def equal {e : Nat → M} {n} {F G : (Fin n → M) → M}
 (f : FunctionGraphCertificate e n F) (g : FunctionGraphCertificate e n G) :
 FormulaCertificate e n (fun v => F v=G v) where
 formula := ∃¹ (f.formula ⋏ g.formula)
 correct := by
   intro v
   change F v=G v ↔ ∃y,f.formula.Eval (y :> v) e ∧ g.formula.Eval (y :> v) e
   simp only [f.correct,g.correct]
   constructor
   · intro h; exact ⟨F v,rfl,h⟩
   · rintro ⟨y,hf,hg⟩; exact hf.symm.trans hg
end FunctionGraphCertificate

/-- A single fixed proposition can be coded by one parameter. This supplies
no formalism for an arbitrary variable-indexed predicate. -/
noncomputable def truthParameter (P : Prop) : M := by
 classical
 exact if P then 1 else 0

def constantCertificate (e : Nat → M) (P : Prop) (n : Nat) :
 FormulaCertificate (M := M) (fun i : Nat => Nat.casesOn i (truthParameter (M:=M) P) e) n (fun _ => P) where
 formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.fvar 0), (Semiterm.numeral 1)])
 correct := by
   intro v
   classical
   change P ↔ truthParameter (M:=M) P=1
   by_cases h : P
   · simp [truthParameter,h]
   · simp [truthParameter,h]
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelUnaryFunctionCertificates (from ProofSources/ModelUnaryFunctionCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace FunctionGraphCertificate

def compose {e : Nat → M} {F G : M → M}
 (f : FunctionGraphCertificate e 1 (fun v => F (v 0)))
 (g : FunctionGraphCertificate e 1 (fun v => G (v 0))) :
 FunctionGraphCertificate e 1 (fun v => F (G (v 0))) where
 formula := ∃¹ ((Rew.bind (L:=ℒₒᵣ) ![#0,#2] Semiterm.fvar ▹ g.formula) ⋏
   (Rew.bind (L:=ℒₒᵣ) ![#1,#0] Semiterm.fvar ▹ f.formula))
 correct := by
   intro v z
   have hg (y : M) : g.formula.Eval ![y,v 0] e ↔ y=G (v 0) := g.correct ![v 0] y
   have hf (y : M) : f.formula.Eval ![z,y] e ↔ z=F y := f.correct ![y] z
   simp only [Semiformula.eval_ex]
   simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
   have hv (x : M) : (fun _ : Fin 1 => x) = ![x] := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
   simp only [hv]
   change (∃y,g.formula.Eval ![y,v 0] e ∧ f.formula.Eval ![z,y] e) ↔ _
   simp only [hg,hf]
   constructor
   · rintro ⟨y,rfl,h⟩; exact h
   · intro h; exact ⟨G (v 0),rfl,h⟩

def precomposeSucc {e : Nat → M} {F : M → M}
 (f : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FunctionGraphCertificate e 1 (fun v => F (v 0+1)) := by
 let g : FunctionGraphCertificate e 1 (fun v => v 0+1) := {
   formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])
   correct := by intro v y; rfl
 }
 exact f.compose (G := fun x => x+1) g

def ifThenElse {e : Nat → M} {P : M → Prop} {F G : M → M}
 (p : FormulaCertificate e 1 (fun v => P (v 0)))
 (f : FunctionGraphCertificate e 1 (fun v => F (v 0)))
 (g : FunctionGraphCertificate e 1 (fun v => G (v 0))) :
 FunctionGraphCertificate e 1 (fun v => @ite M (P (v 0)) (Classical.propDecidable _) (F (v 0)) (G (v 0))) where
 formula := (((Rew.bind (L:=ℒₒᵣ) ![#1] Semiterm.fvar ▹ p.formula) ⋏ f.formula) ⋎
   ((∼(Rew.bind (L:=ℒₒᵣ) ![#1] Semiterm.fvar ▹ p.formula)) ⋏ g.formula))
 correct := by
   intro v z
   classical
   have hp : (Rew.bind (L:=ℒₒᵣ) ![#1] Semiterm.fvar ▹ p.formula).Eval (z :> v) e ↔ P (v 0) := by
     rw [Semiformula.eval_rew]
     have hv : (fun _ : Fin 1 => v 0) = v := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
     simpa [Function.comp_def,hv] using (p.correct v).symm
   simp [hp,f.correct,g.correct]
   by_cases h : P (v 0) <;> simp [h]
end FunctionGraphCertificate
end ZF209.MM0ModelPeano
end


