-- Prove2me | Definitions.hex_fa.hex_c4.Def_definable_saturated_scotts_45
-- name    : definable_saturated_scotts_45
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:50:40.823648+00:00
-- url     : https://prove2.me/theorems/fac4c49a-ee78-5712-b91a-663685e1b984
-- title:
--   Definable saturated arithmetic: forcing and category library (part 45)
-- statement:
--   Part 45 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.BooleanPowerPredecessors, Scotts.Forcing.BooleanPrefixRelation, Scotts.Cohen.ProductUniformizationSelection, Scotts.Cohen.ProductDefinableCategoryDecision, Scotts.Cohen.ProductDefinableKuratowskiUlam, Scotts.Cohen.ProductDefinitionCodes, Scotts.Cohen.ProductHereditarySeparation, Scotts.Cohen.ProductODPresentations, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ff.hex_26.Def_definable_saturated_scotts_44
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.SetNotation
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_BooleanPowerPredecessors
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The unique arithmetic half of a nonstandard power position. Uniqueness
is literal Boolean equality, so this lowering relation is definable. -/

open bSet Lattice FirstOrder FirstOrder.Language
open scoped Flypitch

namespace Scotts.Forcing.BooleanPowerPredecessors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanNonstandardCoinitiality BooleanPowerTwoPositions BooleanStandardTruth
open BooleanStandardInitialSegments BooleanOrderLaws ElementaryMapExtraction
open Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
attribute [local instance] SetCodes.Code.decodedStructure

def doubleTree : FormulaTree := .equal (.add (.var 1) (.var 1)) (.var 0)

noncomputable def double (C : Code β) (x y : bSet β) : β := formulaTruth C doubleTree ![x, y]

def doubleAt {n : ℕ} (i j : Fin n) : FormulaTree :=
  BooleanSyntaxReindexing.formula ![i, j] doubleTree

theorem doubleAt_truth (C : Code β) {n : ℕ} (i j : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (doubleAt i j) v = double C (v i) (v j) := by
  rw [doubleAt, BooleanSyntaxReindexing.formula_truth]
  have he : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  rw [he]
  rfl

theorem doubleTree_nat (a b : ℕ) :
    doubleTree.Realize NaturalNumbers.code.{0}
      ![NaturalNumbers.structureEquiv a, NaturalNumbers.structureEquiv b] ↔ b + b = a := by
  change NaturalNumbers.code.{0}.addition (NaturalNumbers.structureEquiv b)
    (NaturalNumbers.structureEquiv b) = NaturalNumbers.structureEquiv a ↔ b + b = a
  rw [code_add]
  exact NaturalNumbers.structureEquiv.injective.eq_iff

theorem doubleAt_nat_realize {n : ℕ} (i j : Fin n)
    (v : Fin n → NaturalNumbers.code.{0}.domain) :
    (doubleAt i j).Realize NaturalNumbers.code v ↔
      NaturalNumbers.structureEquiv.symm (v j) + NaturalNumbers.structureEquiv.symm (v j) =
        NaturalNumbers.structureEquiv.symm (v i) := by
  rw [doubleAt, BooleanSyntaxReindexing.formula_realize]
  have he : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  rw [he]
  obtain ⟨a, ha⟩ := NaturalNumbers.structureEquiv.surjective (v i)
  obtain ⟨b, hb⟩ := NaturalNumbers.structureEquiv.surjective (v j)
  rw [← ha, ← hb]
  simp only [doubleTree_nat, FirstOrder.Language.Equiv.symm_apply_apply]

theorem powerAt_nat_realize {n : ℕ} (i : Fin n)
    (v : Fin n → NaturalNumbers.code.{0}.domain) :
    (powerAt i).Realize NaturalNumbers.code v ↔
      ∃ k : ℕ, NaturalNumbers.structureEquiv.symm (v i) = 2 ^ k := by
  rw [powerAt, BooleanSyntaxReindexing.formula_realize]
  have he : v ∘ (fun _ : Fin 1 => i) = ![v i] := by funext k; fin_cases k; rfl
  rw [he]
  obtain ⟨a, ha⟩ := NaturalNumbers.structureEquiv.surjective (v i)
  rw [← ha]
  simp only [powerTree_nat, FirstOrder.Language.Equiv.symm_apply_apply]

theorem both_realize (c : SetCodes.Code.{0}) (p q : FormulaTree) {n : ℕ} (v : Fin n → c.domain) :
    (both p q).Realize c v ↔ p.Realize c v ∧ q.Realize c v := by
  classical
  simp only [both, neg, FormulaTree.Realize]
  tauto

def doubleInjective : FormulaTree :=
  .imp (both (doubleAt (0 : Fin 3) 1) (doubleAt (0 : Fin 3) 2)) (equalityAt (1 : Fin 3) 2)

theorem double_unique {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x y z : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain)
    (hxy : Γ ≤ double C x y) (hxz : Γ ≤ double C x z) : Γ ≤ y =ᴮ z := by
  have hg (v : Fin 3 → NaturalNumbers.code.{0}.domain) :
      doubleInjective.Realize NaturalNumbers.code v := by
    simp only [doubleInjective, FormulaTree.Realize, both_realize, doubleAt_nat_realize, equalityAt_realize]
    intro h
    apply NaturalNumbers.structureEquiv.symm.injective
    omega
  have ht := BooleanNaturalTheory.transfer_universal hf doubleInjective hg ![x, y, z]
    (by intro i; fin_cases i; exact hx; exact hy; exact hz)
  change Γ ≤ imp _ _ at ht
  simp only [both_truth, doubleAt_truth, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at ht
  exact ((le_inf ht (le_inf hxy hxz)).trans bv_imp_elim).trans
    (equalityAt_le C (1 : Fin 3) 2 ![x, y, z])

def doubleFunctional : FormulaTree :=
  .imp (both (doubleAt (0 : Fin 3) 2) (doubleAt (1 : Fin 3) 2)) (equalityAt (0 : Fin 3) 1)

theorem double_functional {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x z y : bSet β)
    (hx : Γ ≤ x ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) (hy : Γ ≤ y ∈ᴮ C.domain)
    (hxy : Γ ≤ double C x y) (hzy : Γ ≤ double C z y) : Γ ≤ x =ᴮ z := by
  have hg (v : Fin 3 → NaturalNumbers.code.{0}.domain) :
      doubleFunctional.Realize NaturalNumbers.code v := by
    simp only [doubleFunctional, FormulaTree.Realize, both_realize, doubleAt_nat_realize, equalityAt_realize]
    intro h
    apply NaturalNumbers.structureEquiv.symm.injective
    omega
  have ht := BooleanNaturalTheory.transfer_universal hf doubleFunctional hg ![x, z, y]
    (by intro i; fin_cases i; exact hx; exact hz; exact hy)
  change Γ ≤ imp _ _ at ht
  simp only [both_truth, doubleAt_truth, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at ht
  exact ((le_inf ht (le_inf hxy hzy)).trans bv_imp_elim).trans
    (equalityAt_le C (0 : Fin 3) 1 ![x, z, y])

theorem naturalImage_double {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (n : ℕ) :
    Γ ≤ double C (naturalImage C f hf (n + n)) (naturalImage C f hf n) := by
  have ht := naturalImages_truth hf doubleTree ![n + n, n]
  have hv : (fun i : Fin 2 => NaturalNumbers.structureEquiv (![n + n, n] i)) =
      ![NaturalNumbers.structureEquiv (n + n), NaturalNumbers.structureEquiv n] := by
    funext i; fin_cases i <;> rfl
  have he : naturalImage C f hf ∘ ![n + n, n] =
      ![naturalImage C f hf (n + n), naturalImage C f hf n] := by
    funext i; fin_cases i <;> rfl
  rw [hv, he] at ht
  exact ht ((doubleTree_nat _ _).mpr rfl)

theorem double_right_ext (C : Code β) (x : bSet β) : B_ext (double C x) := by
  intro y z
  have he := formula_congr C doubleTree ![x, y] ![x, z] (Γ := y =ᴮ z)
    (by intro i; fin_cases i; exact bv_refl; exact le_rfl)
  exact he.le.trans inf_le_right

def predecessorAxiom : FormulaTree :=
  .all (.imp (both (powerAt (1 : Fin 2)) (lessAt (0 : Fin 2) 1))
    (ex (both (powerAt (2 : Fin 3))
      (both (doubleAt (1 : Fin 3) 2) (lessAt (2 : Fin 3) 1)))))

theorem predecessorAxiom_nat : predecessorAxiom.Realize NaturalNumbers.code.{0}
    ![NaturalNumbers.structureEquiv 1] := by
  intro x h
  have hp := (both_realize _ _ _ _).mp h
  have hpow := (powerAt_nat_realize _ _).mp hp.1
  have hlt := (lessAt_realize _ _ _).mp hp.2
  change ∃ n, NaturalNumbers.structureEquiv.symm x = 2 ^ n at hpow
  change NaturalNumbers.structureEquiv.symm (NaturalNumbers.structureEquiv 1) <
    NaturalNumbers.structureEquiv.symm x at hlt
  rw [FirstOrder.Language.Equiv.symm_apply_apply] at hlt
  obtain ⟨n, hn⟩ := hpow
  cases n with
  | zero => simp only [pow_zero] at hn; omega
  | succ n =>
    apply (ex_realize _ _ _).mpr
    refine ⟨NaturalNumbers.structureEquiv (2 ^ n), ?_⟩
    rw [both_realize, powerAt_nat_realize, both_realize, doubleAt_nat_realize, lessAt_realize]
    change (∃ k, NaturalNumbers.structureEquiv.symm (NaturalNumbers.structureEquiv (2 ^ n)) = 2 ^ k) ∧
      NaturalNumbers.structureEquiv.symm (NaturalNumbers.structureEquiv (2 ^ n)) +
        NaturalNumbers.structureEquiv.symm (NaturalNumbers.structureEquiv (2 ^ n)) =
          NaturalNumbers.structureEquiv.symm x ∧
      NaturalNumbers.structureEquiv.symm (NaturalNumbers.structureEquiv (2 ^ n)) < NaturalNumbers.structureEquiv.symm x
    simp only [FirstOrder.Language.Equiv.symm_apply_apply]
    refine ⟨⟨n, rfl⟩, ?_, ?_⟩ <;> rw [hn, pow_succ]
    · omega
    · have := Nat.two_pow_pos n; omega

theorem predecessorAxiom_truth (C : Code β) (a : bSet β) :
    formulaTruth C predecessorAxiom ![a] =
      ⨅ x : bSet β, imp (x ∈ᴮ C.domain) (imp (power C x ⊓ less C a x)
        (⨆ y : bSet β, (y ∈ᴮ C.domain) ⊓ (power C y ⊓ (double C x y ⊓ less C y x)))) := by
  simp only [predecessorAxiom, formulaTruth, both_truth, powerAt_truth, lessAt_truth,
    ex_truth, doubleAt_truth]
  simp [Fin.snoc]

theorem nonstandard_not_equal {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ)
    (x : bSet β) (hns : Δ ≤ nonstandard C (naturalImage C f hf) x) (n : ℕ)
    (heq : Δ ≤ x =ᴮ naturalImage C f hf n) : Δ ≤ ⊥ := by
  have hlt := hns.trans (iInf_le _ n)
  have hs : Δ ≤ less C (naturalImage C f hf n) (naturalImage C f hf n) :=
    (le_inf heq hlt).trans (less_right_ext C (naturalImage C f hf n) x (naturalImage C f hf n))
  exact less_cycle (hΔ.trans hf) _ _ (hΔ.trans (naturalImage_mem C f hf n))
    (hΔ.trans (naturalImage_mem C f hf n)) hs hs

theorem nonstandard_of_neq_standard {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ)
    (y : bSet β) (hy : Δ ≤ y ∈ᴮ C.domain)
    (hneq : ∀ n, Δ ⊓ (y =ᴮ naturalImage C f hf n) ≤ ⊥) :
    Δ ≤ nonstandard C (naturalImage C f hf) y := by
  let e := naturalImage C f hf
  apply le_iInf
  intro n
  have hlow : Δ ⊓ less C y (e n) ≤ ⊥ := by
    have hh := below_naturalImage_of_le hf (inf_le_left.trans hΔ) n y
      (inf_le_left.trans hy) inf_le_right
    apply (le_inf le_rfl hh).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro i
    exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hneq i.val)
  have heq : Δ ⊓ (e n =ᴮ y) ≤ ⊥ :=
    (le_inf inf_le_left (bv_symm inf_le_right)).trans (hneq n)
  have ht := less_trichotomy (hΔ.trans hf) (e n) y
    (hΔ.trans (naturalImage_mem C f hf n)) hy
  have hbound : Δ ⊓ (less C (e n) y ⊔ (less C y (e n) ⊔ (e n =ᴮ y))) ≤ less C (e n) y := by
    rw [inf_sup_left, inf_sup_left]
    exact sup_le inf_le_right (sup_le (hlow.trans bot_le) (heq.trans bot_le))
  exact (le_inf le_rfl ht).trans hbound

theorem double_nonstandard {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ)
    (x y : bSet β) (hx : Δ ≤ x ∈ᴮ C.domain) (hy : Δ ≤ y ∈ᴮ C.domain)
    (hns : Δ ≤ nonstandard C (naturalImage C f hf) x) (hd : Δ ≤ double C x y) :
    Δ ≤ nonstandard C (naturalImage C f hf) y := by
  apply nonstandard_of_neq_standard hf hΔ y hy
  intro n
  let Θ := Δ ⊓ (y =ᴮ naturalImage C f hf n)
  have hΘΔ : Θ ≤ Δ := inf_le_left
  have hd' : Θ ≤ double C x (naturalImage C f hf n) :=
    (le_inf inf_le_right (hΘΔ.trans hd)).trans
      (double_right_ext C x y (naturalImage C f hf n))
  have heq := double_functional ((hΘΔ.trans hΔ).trans hf) x (naturalImage C f hf (n + n))
    (naturalImage C f hf n) (hΘΔ.trans hx)
    ((hΘΔ.trans hΔ).trans (naturalImage_mem C f hf (n + n)))
    ((hΘΔ.trans hΔ).trans (naturalImage_mem C f hf n)) hd'
    ((hΘΔ.trans hΔ).trans (naturalImage_double hf n))
  exact nonstandard_not_equal hf (hΘΔ.trans hΔ) x (hΘΔ.trans hns) (n + n) heq

theorem exists_predecessor {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x : bSet β)
    (hx : Γ ≤ position C (naturalImage C f hf) x) :
    ∃ y : bSet β, Γ ≤ position C (naturalImage C f hf) y ∧
      Γ ≤ double C x y ∧ Γ ≤ less C y x := by
  let e := naturalImage C f hf
  have ht := naturalImages_truth hf predecessorAxiom ![1]
  have hv : (fun i : Fin 1 => NaturalNumbers.structureEquiv (![1] i)) =
      ![NaturalNumbers.structureEquiv 1] := by funext i; fin_cases i; rfl
  have he : e ∘ ![1] = ![e 1] := by funext i; fin_cases i; rfl
  rw [hv] at ht
  have ht' := ht predecessorAxiom_nat
  change Γ ≤ formulaTruth C predecessorAxiom (e ∘ ![1]) at ht'
  rw [he, predecessorAxiom_truth] at ht'
  have hxD := hx.trans inf_le_left
  have hxP := hx.trans (inf_le_right.trans inf_le_left)
  have hxN := hx.trans (inf_le_right.trans inf_le_right)
  have h₁ := (le_inf (ht'.trans (iInf_le _ x)) hxD).trans bv_imp_elim
  have hex := (le_inf h₁ (le_inf hxP (hxN.trans (iInf_le _ 1)))).trans bv_imp_elim
  obtain ⟨y, hy⟩ := exists_convert hex
    (B_ext_inf B_ext_mem_left (B_ext_inf (power_ext C)
      (B_ext_inf (double_right_ext C x) (by
        intro a b
        have he' := formula_congr C (lessAt (0 : Fin 2) 1) ![a, x] ![b, x]
          (Γ := a =ᴮ b) (by intro i; fin_cases i; exact le_rfl; exact bv_refl)
        exact he'.le.trans inf_le_right))))
  have hyD := hy.trans inf_le_left
  have hyP := hy.trans (inf_le_right.trans inf_le_left)
  have hyDouble := hy.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact ⟨y, le_inf hyD (le_inf hyP (double_nonstandard hf le_rfl x y hxD hyD hxN hyDouble)),
    hyDouble, hy.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))⟩

/-- The lowering witness is determined by its arithmetic equation, even on
smaller Boolean conditions and among all domain elements. -/
theorem exists_unique_predecessor {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (x : bSet β)
    (hx : Γ ≤ position C (naturalImage C f hf) x) :
    ∃ y : bSet β, Γ ≤ position C (naturalImage C f hf) y ∧
      Γ ≤ double C x y ∧ Γ ≤ less C y x ∧
      ∀ z : bSet β, Γ ⊓ ((z ∈ᴮ C.domain) ⊓ double C x z) ≤ z =ᴮ y := by
  obtain ⟨y, hy, hdouble, hlt⟩ := exists_predecessor hf x hx
  refine ⟨y, hy, hdouble, hlt, ?_⟩
  intro z
  exact double_unique (inf_le_left.trans hf) x z y
    (inf_le_left.trans (hx.trans inf_le_left)) (inf_le_right.trans inf_le_left)
    (inf_le_left.trans (hy.trans inf_le_left)) (inf_le_right.trans inf_le_right)
    (inf_le_left.trans hdouble)

end Scotts.Forcing.BooleanPowerPredecessors
end Mod_Scotts_Forcing_BooleanPowerPredecessors

section Mod_Scotts_Forcing_BooleanPrefixRelation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The arithmetic prefix relation in the exact parameter order used by
binary graph queries: `[cutoff, bound, first code, second code]`.
All monotonicity statements hold for actual mixed Boolean names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanPrefixRelation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanNonstandardCoinitiality BooleanPowerTwoPositions BooleanOrderLaws
open BooleanInitialAgreement ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def prefixValue (agree : Bool) (C : Code β) (cutoff H a b : bSet β) : β :=
  ⨅ t : bSet β, imp ((t ∈ᴮ C.domain) ⊓
    (power C t ⊓ (less C cutoff t ⊓ less C t H))) (relation agree C a b t)

/-- The fifth variable is quantified. The four free variables, in order,
are the cutoff, the upper bound, and the two arithmetic codes. -/
def prefixTree (agree : Bool) : FormulaTree :=
  .all (.imp
    (both (powerAt (4 : Fin 5))
      (both (lessAt (0 : Fin 5) 4) (lessAt (4 : Fin 5) 1)))
    (relationTree agree (2 : Fin 5) 3 4))

theorem prefixTree_truth (agree : Bool) (C : Code β) (cutoff H a b : bSet β) :
    formulaTruth C (prefixTree agree) ![cutoff, H, a, b] = prefixValue agree C cutoff H a b := by
  simp only [prefixTree, formulaTruth, both_truth, powerAt_truth, lessAt_truth, relationTree_truth]
  simp only [prefixValue, imp, compl_inf, sup_assoc]
  congr 1

theorem prefixTree_truth_snoc (agree : Bool) (C : Code β) (v : Fin 2 → bSet β) (a b : bSet β) :
    formulaTruth C (prefixTree agree) (Fin.snoc (Fin.snoc v a) b) =
      prefixValue agree C (v 0) (v 1) a b := by
  have he : Fin.snoc (Fin.snoc v a) b = ![v 0, v 1, a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [he, prefixTree_truth]

theorem prefix_congr (agree : Bool) (C : Code β)
    (cutoff H a b cutoff' H' a' b' : bSet β) {Γ : β}
    (hc : Γ ≤ cutoff =ᴮ cutoff') (hH : Γ ≤ H =ᴮ H')
    (ha : Γ ≤ a =ᴮ a') (hb : Γ ≤ b =ᴮ b') :
    Γ ⊓ prefixValue agree C cutoff H a b = Γ ⊓ prefixValue agree C cutoff' H' a' b' := by
  rw [← prefixTree_truth, ← prefixTree_truth]
  exact formula_congr C (prefixTree agree) ![cutoff, H, a, b] ![cutoff', H', a', b']
    (by intro i; fin_cases i; exact hc; exact hH; exact ha; exact hb)

theorem prefix_bound_ext (agree : Bool) (C : Code β) (cutoff a b : bSet β) :
    B_ext (fun H => prefixValue agree C cutoff H a b) := by
  intro H H'
  exact (prefix_congr agree C cutoff H a b cutoff H' a b bv_refl le_rfl bv_refl bv_refl).le.trans inf_le_right

theorem prefix_bound_congr (agree : Bool) (C : Code β) (cutoff a b H H' : bSet β) {Γ : β}
    (hH : Γ ≤ H =ᴮ H') :
    Γ ⊓ prefixValue agree C cutoff H a b = Γ ⊓ prefixValue agree C cutoff H' a b :=
  prefix_congr agree C cutoff H a b cutoff H' a b bv_refl hH bv_refl bv_refl

theorem prefix_elim {agree : Bool} {C : Code β} {cutoff H a b t : bSet β} {Γ : β}
    (hp : Γ ≤ prefixValue agree C cutoff H a b)
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcut : Γ ≤ less C cutoff t) (hbound : Γ ≤ less C t H) :
    Γ ≤ relation agree C a b t :=
  (le_inf (hp.trans (iInf_le _ t)) (le_inf ht (le_inf hpow (le_inf hcut hbound)))).trans bv_imp_elim

theorem prefix_of_pointwise {agree : Bool} {C : Code β} {cutoff H a b : bSet β} {Γ : β}
    (h : ∀ t : bSet β, Γ ⊓ ((t ∈ᴮ C.domain) ⊓
      (power C t ⊓ (less C cutoff t ⊓ less C t H))) ≤ relation agree C a b t) :
    Γ ≤ prefixValue agree C cutoff H a b := by
  apply le_iInf
  intro t
  rw [← deduction]
  exact h t

theorem exists_prefix_bound {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (agree : Bool)
    (a b : bSet β) (ha : Γ ≤ a ∈ᴮ C.domain) (hb : Γ ≤ b ∈ᴮ C.domain) (n : ℕ)
    (hstd : ∀ k, n < k → Γ ≤ relation agree C a b (naturalImage C f hf (2 ^ k))) :
    ∃ H : bSet β, Γ ≤ position C (naturalImage C f hf) H ∧
      Γ ≤ prefixValue agree C (naturalImage C f hf (2 ^ n)) H a b := by
  obtain ⟨H, hH, hrel⟩ := exists_relation_bound hf hsat agree a b ha hb n hstd
  exact ⟨H, hH, prefix_of_pointwise hrel⟩

/-- Increasing the bound makes the prefix requirement stronger. -/
theorem antitone_of_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (cutoff c d a b : bSet β)
    (hc : Γ ≤ c ∈ᴮ C.domain) (hd : Γ ≤ d ∈ᴮ C.domain) (hcd : Γ ≤ less C c d) :
    Γ ⊓ prefixValue agree C cutoff d a b ≤ prefixValue agree C cutoff c a b := by
  apply prefix_of_pointwise
  intro t
  let Δ := (Γ ⊓ prefixValue agree C cutoff d a b) ⊓
    ((t ∈ᴮ C.domain) ⊓ (power C t ⊓ (less C cutoff t ⊓ less C t c)))
  have hΔ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have ht : Δ ≤ t ∈ᴮ C.domain := inf_le_right.trans inf_le_left
  have hp : Δ ≤ power C t := inf_le_right.trans (inf_le_right.trans inf_le_left)
  have hcut : Δ ≤ less C cutoff t :=
    inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have htc : Δ ≤ less C t c :=
    inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  exact prefix_elim (inf_le_left.trans inf_le_right) ht hp hcut
    (less_trans (hΔ.trans hf) t c d ht (hΔ.trans hc) (hΔ.trans hd) htc (hΔ.trans hcd))

/-- If `c` is not below `d`, the prefix up to `c` implies the prefix up to
`d`. Trichotomy handles equality and the reverse strict inequality. -/
theorem antitone_of_not_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (cutoff c d a b : bSet β)
    (hc : Γ ≤ c ∈ᴮ C.domain) (hd : Γ ≤ d ∈ᴮ C.domain) (hcd : Γ ≤ (less C c d)ᶜ) :
    Γ ⊓ prefixValue agree C cutoff c a b ≤ prefixValue agree C cutoff d a b := by
  have htri := less_trichotomy hf c d hc hd
  have hcase : Γ ≤ less C d c ⊔ (c =ᴮ d) := by
    have h := le_inf htri hcd
    rw [inf_sup_right, inf_compl_eq_bot, bot_sup_eq] at h
    exact h.trans inf_le_left
  apply (le_inf le_rfl (inf_le_left.trans hcase)).trans
  rw [inf_sup_left]
  apply sup_le
  · have hmono := antitone_of_less (inf_le_left.trans hf) agree cutoff d c a b
      (inf_le_left.trans hd) (inf_le_left.trans hc) (show Γ ⊓ less C d c ≤ less C d c from inf_le_right)
    exact (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (inf_le_left.trans inf_le_right)).trans hmono
  · exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (prefix_bound_ext agree C cutoff a b c d)

/-- The final-segment interface keeps all domain and order conditions inside
the Boolean guard, allowing the bounds themselves to be arbitrary names. -/
theorem antitone_not_less_guarded {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (cutoff c d a b : bSet β) :
    (Γ ⊓ ((c ∈ᴮ C.domain) ⊓ ((d ∈ᴮ C.domain) ⊓ (less C c d)ᶜ))) ⊓
      prefixValue agree C cutoff c a b ≤ prefixValue agree C cutoff d a b :=
  antitone_of_not_less (inf_le_left.trans hf) agree cutoff c d a b
    (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))

end Scotts.Forcing.BooleanPrefixRelation
end Mod_Scotts_Forcing_BooleanPrefixRelation

section Mod_Scotts_Cohen_ProductUniformizationSelection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local countable reading covers for product definitions

The collapse generic remains an explicit parameter. Closed-by-CCC local
subcovers select countably many actual defining formulas on a refined left
condition. Only their describing reals and Boolean selection coefficients
are read in a countable Cohen factor; the arbitrary-rank defined name is not
claimed to belong to that factor. The original product condition is retained.
-/

open Fol bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationSelection

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ProductSupportFilterCodes

variable {I : Type}

local instance productUniformizationSelectionTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

def Witness (I : Type) :=
  Σ _r : bSet (CollapseCohen.Algebra I), Σ n : ℕ,
    DVec PSet n × bounded_formula L_ZFC (n + 2)

noncomputable def Witness.value (w : Witness I) (y : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  (w.1 ⊆ᴮ omega) ⊓ pureUniqueDefinitionValue w.2.2.2
    (.cons (pair (leftGeneric I) w.1) (w.2.2.1.map check)) y

theorem definitionValue_eq_witness_join (y : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue y = ⨆ w : Witness I, w.value y := by
  rw [ProductRealDefinitions.definitionValue_eq_realDefinitions]
  simp only [ProductRealDefinitions.realDefinitions, pureGroundRealValue,
    Witness, Witness.value, iSup_sigma, iSup_prod, inf_iSup_eq]

/-- Congruence changes only the real in the distinguished pair parameter. -/
theorem uniqueDefinition_real_ext {β : Type} [NontrivialCompleteBooleanAlgebra β]
    {n : ℕ} (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (ℓ y : bSet β) :
    B_ext (fun r => pureUniqueDefinitionValue φ (.cons (pair ℓ r) (p.map check)) y) := by
  intro r s
  have he := realize_congr_below (uniqueDefinitionFormula (embedPureFormula φ))
    (.cons y (.cons (pair ℓ r) (p.map check)))
    (.cons y (.cons (pair ℓ s) (p.map check))) (r =ᴮ s) (by
      intro i
      refine Fin.cases (le_top.trans bv_refl) (fun j => ?_) i
      exact Fin.cases (pair_congr bv_refl le_rfl) (fun _ => bv_refl) j)
  have hh := he.le.trans inf_le_right
  simpa only [uniqueDefinitionFormula_realize, embedPure_unique] using hh

/-- Every local definition has a countable cover by its original ground
formulas with locally read real parameters. There is no global CCC premise. -/
theorem exists_local_reading_cover (y : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I) (hy : Γ ≤ ProductMemberDefinitions.definitionValue y)
    (s₀ : Set I) (hs₀ : s₀.Countable) (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ W : Set (Witness I), W.Countable ∧
        ∃ T : Set I, T.Countable ∧ s₀ ⊆ T ∧
          ∃ (c : W → Algebra T) (b : W → ℕ → Algebra T),
            CollapseCohen.collapseEmbedding I d ⊓
                (⨆ w : W, CollapseCohen.cohenEmbedding I (coordinateHom T (c w))) =
              CollapseCohen.collapseEmbedding I d ⊓ Γ ∧
            ∀ w : W,
              CollapseCohen.collapseEmbedding I d ⊓
                  CollapseCohen.cohenEmbedding I (coordinateHom T (c w)) ≤ Γ ∧
              CollapseCohen.collapseEmbedding I d ⊓
                  CollapseCohen.cohenEmbedding I (coordinateHom T (c w)) ≤
                pureUniqueDefinitionValue w.val.2.2.2
                  (.cons (pair (leftGeneric I)
                    (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom T))
                      (realName (b w)))) (w.val.2.2.1.map check)) y := by
  classical
  let U : Witness I → CollapseCohen.Algebra I := fun w => Γᶜ ⊔ w.value y
  have hcover : (⨆ w, U w) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · rw [definitionValue_eq_witness_join] at hy
      exact hy.trans (iSup_mono (fun _ => le_sup_right))
    · let w₀ : Witness I := ⟨∅, 0, .nil, .bd_falsum⟩
      exact le_iSup_of_le w₀ le_sup_left
  obtain ⟨d₀, _hd₀D, hd₀, hd₀a, W, hW, hselected⟩ :=
    ProductAlgebra.exists_countable_subcover Flypitch.principalOpens_denseOmegaClosed
      (ccc I) U hcover a ha
  let : Countable W := hW.to_subtype
  let coeff : W ⊕ (W × ℕ) → CollapseCohen.Algebra I :=
    Sum.elim (fun w => Γ ⊓ w.val.value y) (fun wn => nameBits wn.1.val.1 wn.2)
  obtain ⟨d, _hdD, hd, hdd₀, S, hS, v, hv⟩ :=
    ProductParameterSupport.exists_local_coefficient_support
      Flypitch.principalOpens_denseOmegaClosed coeff d₀ hd₀
  let T := s₀ ∪ S
  let vT : W ⊕ (W × ℕ) → coordinateFactor T := fun k =>
    ⟨(v k).val, (v k).property.mono Set.subset_union_right⟩
  let readCoeff : W ⊕ (W × ℕ) → Algebra T := fun k =>
    (coordinateFactorIso T).symm (vT k)
  have hread (k : W ⊕ (W × ℕ)) : coordinateHom T (readCoeff k) = (v k).val :=
    coordinateEmbed_factorIso_symm T (vT k)
  let c : W → Algebra T := fun w => readCoeff (Sum.inl w)
  let b : W → ℕ → Algebra T := fun w n => readCoeff (Sum.inr (w, n))
  have hc (w : W) :
      CollapseCohen.collapseEmbedding I d ⊓
          CollapseCohen.cohenEmbedding I (coordinateHom T (c w)) =
        CollapseCohen.collapseEmbedding I d ⊓ (Γ ⊓ w.val.value y) := by
    rw [show coordinateHom T (c w) = (v (Sum.inl w)).val from hread _]
    exact (hv (Sum.inl w)).symm
  have hb (w : W) (n : ℕ) :
      CollapseCohen.collapseEmbedding I d ⊓ nameBits w.val.1 n =
        CollapseCohen.collapseEmbedding I d ⊓
          CollapseCohen.cohenEmbedding I (coordinateHom T (b w n)) := by
    rw [show coordinateHom T (b w n) = (v (Sum.inr (w, n))).val from hread _]
    exact hv (Sum.inr (w, n))
  have hselected' : CollapseCohen.collapseEmbedding I d ≤ ⨆ w : W, U w.val := by
    rw [iSup_subtype]
    exact (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdd₀).trans hselected
  have hcuts : (⨆ w : W, CollapseCohen.collapseEmbedding I d ⊓ (Γ ⊓ w.val.value y)) =
      CollapseCohen.collapseEmbedding I d ⊓ Γ := by
    apply le_antisymm
    · exact iSup_le (fun _ => inf_le_inf_left _ inf_le_left)
    · calc
        CollapseCohen.collapseEmbedding I d ⊓ Γ =
            (CollapseCohen.collapseEmbedding I d ⊓ Γ) ⊓ (⨆ w : W, U w.val) :=
          (inf_eq_left.mpr (inf_le_left.trans hselected')).symm
        _ = ⨆ w : W, (CollapseCohen.collapseEmbedding I d ⊓ Γ) ⊓ U w.val := inf_iSup_eq _ _
        _ = ⨆ w : W, CollapseCohen.collapseEmbedding I d ⊓ (Γ ⊓ w.val.value y) := by
          apply iSup_congr
          intro w
          simp only [U, inf_assoc, inf_sup_left, inf_compl_eq_bot, inf_bot_eq, bot_sup_eq]
        _ ≤ _ := le_rfl
  refine ⟨d, hd, hdd₀.trans hd₀a, W, hW, T, hs₀.union hS,
    Set.subset_union_left, c, b, ?_, ?_⟩
  · rw [inf_iSup_eq]
    exact (iSup_congr hc).trans hcuts
  · intro w
    let δ := CollapseCohen.collapseEmbedding I d ⊓
      CollapseCohen.cohenEmbedding I (coordinateHom T (c w))
    have hδ : δ ≤ Γ ⊓ w.val.value y := (hc w).le.trans inf_le_right
    refine ⟨hδ.trans inf_le_left, ?_⟩
    have hreal : δ ≤ w.val.1 =ᴮ
        homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom T)) (realName (b w)) := by
      apply bv_trans (eq_realName_of_subset_omega
        (hδ.trans (inf_le_right.trans inf_le_left)))
      rw [ProductRealLocalization.homName_realName]
      apply ProductRealLocalization.realName_congr_on
      intro n
      have h := congrArg (fun z : CollapseCohen.Algebra I => δ ⊓ z) (hb w n)
      simpa only [← inf_assoc, inf_eq_left.mpr (show δ ≤ CollapseCohen.collapseEmbedding I d from
        inf_le_left), CompleteLatticeHom.comp_apply] using h
    exact (le_inf hreal (hδ.trans (inf_le_right.trans inf_le_right))).trans
      (uniqueDefinition_real_ext w.val.2.2.2 w.val.2.2.1 (leftGeneric I) y _ _)

/-- Ambient selection at a reference input suffices. Hereditary membership
of the witness is derived on the same condition from the given codomain. -/
theorem exists_reference_witness (Y R x : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (hY : Γ ≤ ProductHereditary.hereditary Y)
    (ht : Γ ≤ ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R)) :
    ∃ y : bSet (CollapseCohen.Algebra I), Γ ≤ ProductHereditary.hereditary y ∧
      Γ ≤ y ∈ᴮ Y ∧ Γ ≤ pair x y ∈ᴮ R := by
  obtain ⟨y, hy⟩ := exists_convert ht (B_ext_inf B_ext_mem_left B_ext_pair_mem_right)
  exact ⟨y, (le_inf hY (hy.trans inf_le_left)).trans
    (ProductHereditary.hereditary_transitive Y y), hy.trans inf_le_left, hy.trans inf_le_right⟩

end Scotts.Cohen.ProductUniformizationSelection
end Mod_Scotts_Cohen_ProductUniformizationSelection

section Mod_Scotts_Cohen_ProductDefinableCategoryDecision
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Category decision for actual product-definable parameters

Finite parameter support, a fresh reference real and its actual local factor
presentation discharge all reading premises. The final statement retains the
original arbitrary product condition and assumes no ambient CH.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing collapse_algebra
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open GroundStructure OpenReading ProductAllGenericTruth ProductReferenceCoordinates
open scoped Flypitch

variable {I : Type} [Uncountable I]

local instance productDefinableCategoryDecisionTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Every formula with product-definable parameters has the category local
decision property. No open reading, reference-factor equality, or conjugacy
is supplied as a premise. -/
theorem formula_local_decision_of_definable_parameters {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec (bSet (CollapseCohen.Algebra I)) n)
    (Γ : CollapseCohen.Algebra I)
    (hw : ∀ i : Fin n, Γ ≤ ProductMemberDefinitions.definitionValue (w.nth i.val i.isLt)) :
    Γ ⊓ (nullValue (fun r => realize φ (.cons r w)))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (realize φ (.cons r w))ᶜ) := by
  classical
  apply FiniteCheck.le_of_locally_le
  intro Z hZ hZΓ
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Z hZ
  obtain ⟨d, hd, hda, T, hT, hfix⟩ :=
    ProductCountableDefinability.exists_local_simultaneous_support
      (fun i : Fin n => w.nth i.val i.isLt) Γ hw a ha
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal T hT
  obtain ⟨c, _hcD, hc, hcd, S, hS, hTS, hE, v, hread⟩ :=
    exists_local_reference_presentation Flypitch.principalOpens_denseOmegaClosed T hT e φ w d hd
  let Δ : CollapseCohen.Algebra I := leftHom c ⊓ Γ
  have hcut : leftHom (Y := Set I) c ⊓ Γ =
      leftHom c ⊓ (leftHom d ⊓ Γ) := by
    rw [← inf_assoc, inf_eq_left.mpr (OrderHomClass.monotone leftHom hcd)]
  have hfixed : ∀ σ : leftFixer
        (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (Set I),
      (∀ x : CollapseCohen.Algebra (retained S e),
        σ.val (baseHom S (retained S e) x) = baseHom S (retained S e) x) →
      σ.val Δ = Δ ∧ ∀ i : Fin n, Δ ≤ mapName σ.val (w.nth i.val i.isLt) =ᴮ
        w.nth i.val i.isLt := by
    intro σ hσ
    obtain ⟨hΓ, hp⟩ := hfix σ (fun x => fixes_old_factor hTS e he σ hσ x)
    change σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ at hΓ
    refine ⟨?_, fun i => ?_⟩
    · change σ.val (leftHom c ⊓ Γ) = leftHom c ⊓ Γ
      calc
        σ.val (leftHom c ⊓ Γ) = σ.val (leftHom c ⊓ (leftHom d ⊓ Γ)) := congrArg σ.val hcut
        _ = leftHom c ⊓ (leftHom d ⊓ Γ) := by rw [map_inf, σ.property c, hΓ]
        _ = leftHom c ⊓ Γ := hcut.symm
    · exact (inf_le_inf_right Γ (OrderHomClass.monotone leftHom hcd)).trans (hp i)
  have hreadΔ : Δ ⊓ realize φ (.cons (homName (embedding S)
      (realName (fun m => realHom (retained S e) (complementIso S e hE)
        (coordinateBit m)))) w) = Δ ⊓ embedding S v := by
    have ht := congrArg (fun z => Γ ⊓ z) hread
    simpa only [Δ, inf_assoc, inf_left_comm] using ht
  have hdecision := formula_local_decision_of_reference Flypitch.principalOpens_denseOmegaClosed
    S hS (retained S e) (complementIso S e hE) Δ φ w hfixed v hreadΔ
  let Q : CollapseCohen.Algebra I := rectangle c b
  have hQ : ⊥ < Q := (rectangle_pos_iff c b).mpr ⟨hc, hb⟩
  have hQZ : Q ≤ Z :=
    (inf_le_inf (OrderHomClass.monotone leftHom (hcd.trans hda)) le_rfl).trans hab
  refine ⟨Q, hQ, hQZ, ?_⟩
  apply le_trans ?_ hdecision
  exact le_inf (le_inf inf_le_left (hQZ.trans (hZΓ.trans inf_le_left)))
    (hQZ.trans (hZΓ.trans inf_le_right))

theorem formula_local_decision_of_hereditary_parameters {n : ℕ}
    (φ : bounded_formula language (n + 1)) (w : DVec (bSet (CollapseCohen.Algebra I)) n)
    (Γ : CollapseCohen.Algebra I)
    (hw : ∀ i : Fin n, Γ ≤ ProductHereditary.hereditary (w.nth i.val i.isLt)) :
    Γ ⊓ (nullValue (fun r => realize φ (.cons r w)))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (realize φ (.cons r w))ᶜ) :=
  formula_local_decision_of_definable_parameters φ w Γ
    (fun i => (hw i).trans (ProductHereditary.hereditary_le_definitionValue _))

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductDefinableCategoryDecision

section Mod_Scotts_Cohen_ProductDefinableKuratowskiUlam
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Null sections for formulas with actual product-definable parameters

Local support and a constructed reference presentation supply the conditional
reading of the coded pair relation. Positive rectangles recover the original
arbitrary condition. All section quantifiers range over actual real names in
the product, and no reading or reference-equality premise remains.
-/

namespace Scotts.Cohen.ProductCategoryIdeal

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open GroundStructure OpenReading ProductAllGenericTruth ProductReferenceCoordinates
open scoped Flypitch

variable {I : Type} [Uncountable I]

local instance productDefinableKuratowskiUlamTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem formula_null_of_null_sections_of_definable_parameters {n : ℕ}
    (φ : bounded_formula language (n + 2)) (w : DVec (bSet (CollapseCohen.Algebra I)) n)
    (Γ : CollapseCohen.Algebra I)
    (hw : ∀ i : Fin n, Γ ≤ ProductMemberDefinitions.definitionValue (w.nth i.val i.isLt))
    (hsections : ∀ x : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (fun y => realize φ (.cons x (.cons y w)))) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate
      (fun x y => realize φ (.cons x (.cons y w)))) := by
  classical
  let R : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I :=
    fun x y => realize φ (.cons x (.cons y w))
  let E := ProductRealPairGenerics.pairPredicate R
  have hl : ∀ y, B_ext (fun x => R x y) := fun y => realize_first_ext φ (.cons y w)
  have hr : ∀ x, B_ext (R x) := fun x => realize_second_ext φ w x
  have hE : B_ext E := ProductRealPairGenerics.pairPredicate_ext R hl hr
  apply FiniteCheck.le_of_locally_le
  intro Z hZ hZΓ
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Z hZ
  obtain ⟨d, hd, hda, T, hT, hfix⟩ :=
    ProductCountableDefinability.exists_local_simultaneous_support
      (fun i : Fin n => w.nth i.val i.isLt) Γ hw a ha
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal T hT
  obtain ⟨c, _hcD, hc, hcd, S, hS, hTS, hRange, v, hread⟩ :=
    ProductEquivariantReading.exists_local_reference_presentation
      Flypitch.principalOpens_denseOmegaClosed T hT e E d hd
  let Δ : CollapseCohen.Algebra I := leftHom c ⊓ Γ
  have hcut : leftHom (Y := Set I) c ⊓ Γ =
      leftHom c ⊓ (leftHom d ⊓ Γ) := by
    rw [← inf_assoc, inf_eq_left.mpr (OrderHomClass.monotone leftHom hcd)]
  have hcov : ∀ σ : leftFixer
        (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (Set I),
      (∀ x : CollapseCohen.Algebra (retained S e),
        σ.val (baseHom S (retained S e) x) = baseHom S (retained S e) x) →
      σ.val Δ = Δ ∧ ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r) := by
    intro σ hσ
    obtain ⟨hΓ, hp⟩ := hfix σ (fun x => fixes_old_factor hTS e he σ hσ x)
    change σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ at hΓ
    refine ⟨?_, ?_⟩
    · change σ.val (leftHom c ⊓ Γ) = leftHom c ⊓ Γ
      calc
        σ.val (leftHom c ⊓ Γ) = σ.val (leftHom c ⊓ (leftHom d ⊓ Γ)) := congrArg σ.val hcut
        _ = leftHom c ⊓ (leftHom d ⊓ Γ) := by rw [map_inf, σ.property c, hΓ]
        _ = leftHom c ⊓ Γ := hcut.symm
    · have hp' : ∀ i : Fin n, Δ ≤ mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt :=
        fun i => (inf_le_inf_right Γ (OrderHomClass.monotone leftHom hcd)).trans (hp i)
      exact ProductEquivariantReading.pairPredicate_covariance_below R σ.val Δ
        (ProductEquivariantReading.formula_pair_covariance_below φ w σ.val Δ hp')
  have hreadΔ : Δ ⊓ E (homName (embedding S)
      (realName (fun m => realHom (retained S e) (complementIso S e hRange)
        (coordinateBit m)))) = Δ ⊓ embedding S v := by
    change (leftHom c ⊓ Γ) ⊓ _ = (leftHom c ⊓ Γ) ⊓ _
    exact (inf_right_comm _ _ _).trans
      ((congrArg (fun z => z ⊓ Γ) hread).trans (inf_right_comm _ _ _))
  have hnull : Δ ≤ nullValue E := by
    apply null_of_null_sections_of_factor_reading_below Flypitch.principalOpens_denseOmegaClosed
      S hS (embedding (retained S e)) R hl hr
      (productSection (embedding (retained S e)) (realHom (retained S e)
        (complementIso S e hRange)) v) Δ ?_ ?_
    · intro r hreal hg
      have ht := ProductEquivariantReading.all_generic_section_reading_below
        Flypitch.principalOpens_denseOmegaClosed S hS (retained S e) (complementIso S e hRange)
        Δ E hE hcov v hreadΔ r hreal hg
      simpa only [baseHom, CompleteLatticeHom.comp_apply] using ht
    · intro x hx
      exact inf_le_right.trans (hsections x hx)
  let Q : CollapseCohen.Algebra I := rectangle c b
  have hQ : ⊥ < Q := (rectangle_pos_iff c b).mpr ⟨hc, hb⟩
  have hQZ : Q ≤ Z :=
    (inf_le_inf (OrderHomClass.monotone leftHom (hcd.trans hda)) le_rfl).trans hab
  exact ⟨Q, hQ, hQZ, (le_inf inf_le_left (hQZ.trans hZΓ)).trans hnull⟩

theorem formula_null_of_null_sections_of_hereditary_parameters {n : ℕ}
    (φ : bounded_formula language (n + 2)) (w : DVec (bSet (CollapseCohen.Algebra I)) n)
    (Γ : CollapseCohen.Algebra I)
    (hw : ∀ i : Fin n, Γ ≤ ProductHereditary.hereditary (w.nth i.val i.isLt))
    (hsections : ∀ x : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (fun y => realize φ (.cons x (.cons y w)))) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate
      (fun x y => realize φ (.cons x (.cons y w)))) :=
  formula_null_of_null_sections_of_definable_parameters φ w Γ
    (fun i => (hw i).trans (ProductHereditary.hereditary_le_definitionValue _)) hsections

end Scotts.Cohen.ProductCategoryIdeal
end Mod_Scotts_Cohen_ProductDefinableKuratowskiUlam

section Mod_Scotts_Cohen_ProductDefinitionCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Functional finite codes for product definitions

The collapse generic is an explicit fixed parameter of decoding. It is not
treated as ground or as a real. A code records an ordinal, actual syntax,
finite ground assignment graph, and one real. All names may be mixed.
This file proves functionality and hereditary code existence, not collection
of the codes into a set or a hereditary copy of the decoded objects.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

open Scotts.Forcing GroundStructure GroundRelativeFormula
open RelativeDefinitionEquivalence RelativeDefinitionUniform

section General

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def code (θ c N g r : bSet β) : bSet β :=
  pair θ (pair c (pair N (pair g r)))

noncomputable def witness (ℓ θ c N g r x : bSet β) : β :=
  (r ⊆ᴮ omega) ⊓ (Ord θ ⊓ (SyntaxGrounding.treeValue c ⊓ ((N ∈ᴮ omega) ⊓
    (GroundPredicate.value g ⊓ rankClauseValue θ c N g (pair ℓ r) x))))

noncomputable def decodes (ℓ q x : bSet β) : β :=
  ⨆ r : bSet β, ⨆ θ : bSet β, ⨆ c : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
    (q =ᴮ code θ c N g r) ⊓ witness ℓ θ c N g r x

theorem witness_clause (ℓ θ c N g r x : bSet β) :
    witness ℓ θ c N g r x ≤ rankClauseValue θ c N g (pair ℓ r) x :=
  inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

/-- The fixed parameter is shared; equality of all recorded fields gives
equality of the two pair parameters, including mixed real names. -/
theorem code_unique (ℓ : bSet β) (v w : Fin 5 → bSet β) (x y : bSet β) {Γ : β}
    (he : Γ ≤ code (v 0) (v 1) (v 2) (v 3) (v 4) =ᴮ
      code (w 0) (w 1) (w 2) (w 3) (w 4))
    (hx : Γ ≤ witness ℓ (v 0) (v 1) (v 2) (v 3) (v 4) x)
    (hy : Γ ≤ witness ℓ (w 0) (w 1) (w 2) (w 3) (w 4) y) : Γ ≤ x =ᴮ y := by
  have h₁ := he.trans eq_of_eq_pair_right
  have h₂ := h₁.trans eq_of_eq_pair_right
  have h₃ := h₂.trans eq_of_eq_pair_right
  have hc : ∀ i, Γ ≤ v i =ᴮ w i := by
    intro i
    fin_cases i
    · exact he.trans eq_of_eq_pair_left
    · exact h₁.trans eq_of_eq_pair_left
    · exact h₂.trans eq_of_eq_pair_left
    · exact h₃.trans eq_of_eq_pair_left
    · exact h₃.trans eq_of_eq_pair_right
  have hpair : ∀ i : Fin 5,
      Γ ≤ ![v 0, v 1, v 2, v 3, pair ℓ (v 4)] i =ᴮ
        ![w 0, w 1, w 2, w 3, pair ℓ (w 4)] i := by
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact pair_congr bv_refl (hc 4)
  have hx' : Γ ≤ rankClauseValue (w 0) (w 1) (w 2) (w 3) (pair ℓ (w 4)) x :=
    (le_inf le_rfl (hx.trans (witness_clause _ _ _ _ _ _ _))).trans
      (RelativeCodeUniqueness.rankClause_congr
        ![v 0, v 1, v 2, v 3, pair ℓ (v 4)]
        ![w 0, w 1, w 2, w 3, pair ℓ (w 4)] x hpair)
  exact RelativeCodeUniqueness.rankClause_unique _ _ _ _ _ x y
    (hy.trans (inf_le_right.trans inf_le_left)) hx' (hy.trans (witness_clause _ _ _ _ _ _ _))

theorem decodes_unique (ℓ q x y : bSet β) :
    decodes ℓ q x ⊓ decodes ℓ q y ≤ x =ᴮ y := by
  unfold decodes
  simp only [iSup_inf_eq, inf_iSup_eq]
  apply iSup_le; intro r
  apply iSup_le; intro θ
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  apply iSup_le; intro r'
  apply iSup_le; intro θ'
  apply iSup_le; intro c'
  apply iSup_le; intro N'
  apply iSup_le; intro g'
  exact code_unique ℓ ![θ', c', N', g', r'] ![θ, c, N, g, r] x y
    (bv_trans (bv_symm (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left))
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

theorem witness_join (ℓ x : bSet β) :
    (⨆ r : bSet β, (r ⊆ᴮ omega) ⊓ pureGroundRealValue (pair ℓ r) x) =
      ⨆ r : bSet β, ⨆ θ : bSet β, ⨆ c : bSet β, ⨆ N : bSet β, ⨆ g : bSet β,
        witness ℓ θ c N g r x := by
  simp only [← GroundRelativeFormula.ordinal_bodyValue_eq_pure,
    GroundRelativeFormula.bodyValue, inf_iSup_eq, witness]

theorem decodes_join (ℓ x : bSet β) :
    (⨆ r : bSet β, (r ⊆ᴮ omega) ⊓ pureGroundRealValue (pair ℓ r) x) =
      ⨆ q : bSet β, decodes ℓ q x := by
  rw [witness_join]
  apply le_antisymm
  · apply iSup_le; intro r
    apply iSup_le; intro θ
    apply iSup_le; intro c
    apply iSup_le; intro N
    apply iSup_le; intro g
    exact le_iSup_of_le (code θ c N g r) (le_iSup_of_le r (le_iSup_of_le θ
      (le_iSup_of_le c (le_iSup_of_le N (le_iSup_of_le g (le_inf bv_refl le_rfl))))))
  · apply iSup_le; intro q
    apply iSup_le; intro r
    apply iSup_le; intro θ
    apply iSup_le; intro c
    apply iSup_le; intro N
    apply iSup_le; intro g
    exact le_iSup_of_le r (le_iSup_of_le θ (le_iSup_of_le c
      (le_iSup_of_le N (le_iSup_of_le g inf_le_right))))

end General

section Product

variable {I : Type}

local instance productDefinitionCodesTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem definitionValue_eq_decodes (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x =
      ⨆ q : bSet (CollapseCohen.Algebra I),
        decodes (ProductSupportFilterCodes.leftGeneric I) q x := by
  rw [ProductRealDefinitions.definitionValue_eq_realDefinitions]
  exact decodes_join _ x

theorem witness_code_hereditary (ℓ θ c N g r x : bSet (CollapseCohen.Algebra I)) :
    witness ℓ θ c N g r x ≤ ProductHereditary.hereditary (code θ c N g r) := by
  let Γ := witness ℓ θ c N g r x
  have hθground : Ord θ ≤ GroundPredicate.value θ := by
    rw [OrdinalLocalization.ordinal_value]
    exact iSup_le fun α => GroundPredicate.equality_le_value θ α.toPSet
  have hcground : SyntaxGrounding.treeValue c ≤ GroundPredicate.value c := by
    rw [SyntaxGrounding.treeValue_eq_mem_catalogue]
    exact GroundPredicate.mem_check_le_value _ c
  have hθ : Γ ≤ ProductHereditary.hereditary θ := (inf_le_right.trans inf_le_left).trans
    (hθground.trans (ProductHereditary.ground_le_hereditary θ))
  have hc : Γ ≤ ProductHereditary.hereditary c :=
    (inf_le_right.trans (inf_le_right.trans inf_le_left)).trans
      (hcground.trans (ProductHereditary.ground_le_hereditary c))
  have hN : Γ ≤ ProductHereditary.hereditary N :=
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
      ((GroundPredicate.mem_check_le_value PSet.omega N).trans
        (ProductHereditary.ground_le_hereditary N))
  have hg : Γ ≤ ProductHereditary.hereditary g :=
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans inf_le_left)))).trans (ProductHereditary.ground_le_hereditary g)
  have hr : Γ ≤ ProductHereditary.hereditary r :=
    inf_le_left.trans (ProductHereditary.real_le_hereditary r)
  exact ProductCountableDefinability.hereditary_orderedPair θ (pair c (pair N (pair g r))) hθ
    (ProductCountableDefinability.hereditary_orderedPair c (pair N (pair g r)) hc
      (ProductCountableDefinability.hereditary_orderedPair N (pair g r) hN
        (ProductCountableDefinability.hereditary_orderedPair g r hg hr)))

theorem decodes_hereditary (ℓ q x : bSet (CollapseCohen.Algebra I)) :
    decodes ℓ q x ≤ ProductHereditary.hereditary q := by
  unfold decodes
  apply iSup_le; intro r
  apply iSup_le; intro θ
  apply iSup_le; intro c
  apply iSup_le; intro N
  apply iSup_le; intro g
  exact (le_inf (inf_le_left.trans_eq bv_eq_symm)
    (inf_le_right.trans (witness_code_hereditary ℓ θ c N g r x))).trans
      (ProductHereditary.hereditary_ext (code θ c N g r) q)

theorem exists_hereditary_code (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x ≤
      ⨆ q : bSet (CollapseCohen.Algebra I), ProductHereditary.hereditary q ⊓
        decodes (ProductSupportFilterCodes.leftGeneric I) q x := by
  rw [definitionValue_eq_decodes]
  apply iSup_le
  intro q
  exact le_iSup_of_le q (le_inf (decodes_hereditary _ q x) le_rfl)

end Product

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductDefinitionCodes

section Mod_Scotts_Cohen_ProductHereditarySeparation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Ambient separation and elementary operations in the product hereditary class

The separating predicate is an actual formula in the expanded ground language,
with finitely many hereditary parameters. Its quantifiers retain their ambient
Boolean interpretation. This file does not identify that interpretation with
quantification restricted to the new product hereditary class.

All closure statements preserve an arbitrary product condition. Cartesian
products and definable subsets supply the elementary operations needed to form
relations and code fibers; no powerset, collection, or full ZF claim is made.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditarySeparation

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure ProductHereditary ProductCountableDefinability

variable {I : Type}

/-- Actual unique definitions from finitely many supported parameters remain
supported, even when uniqueness is forced only on the given condition. -/
theorem definitionValue_of_uniqueDefinition {n}
    (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hp : ∀ i : Fin n, Γ ≤ ProductMemberDefinitions.definitionValue (p.nth i.val i.isLt))
    (hy : Γ ≤ GroundStructure.uniqueDefinitionValue φ p y) :
    Γ ≤ ProductMemberDefinitions.definitionValue y :=
  definitionValue_of_countable_parameters (I := I)
    (fun i : Fin n => p.nth i.val i.isLt) y hp
    (fun σ hΓ he => uniquely_defined_fixed_of_forced_parameters σ.val φ p y hΓ he hy)

noncomputable def separate {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  comprehend (GroundStructure.definitionValue φ p) a

theorem separate_mem {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a z : bSet (CollapseCohen.Algebra I)) :
    z ∈ᴮ separate φ p a = (z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z :=
  BooleanRelations.mem_comprehend_eq (GroundStructure.definitionValue φ p)
    (realize_first_ext φ p) a z

/-- The existing literal separation formula defines precisely the actual
comprehension name in the product Boolean structure. -/
theorem separationFormula_realize {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a b : bSet (CollapseCohen.Algebra I)) :
    realize (Scotts.Cohen.separationFormula φ) (.cons b (.cons a p)) =
      b =ᴮ separate φ p a := by
  unfold Scotts.Cohen.separationFormula realize
  change (⨅ z : bSet (CollapseCohen.Algebra I),
    boolean_realize_bounded_formula (S := model (CollapseCohen.Algebra I))
      (.cons z (.cons b (.cons a p))) _ .nil) = _
  have hh (z : bSet (CollapseCohen.Algebra I)) :
      boolean_realize_bounded_formula (S := model (CollapseCohen.Algebra I))
        (.cons z (.cons b (.cons a p)))
        (bd_biimp (memFormula (bd_var 0) (bd_var 1))
          (bd_and (memFormula (bd_var 0) (bd_var 2))
            (NativeRenaming.formula φ Scotts.Cohen.separationVariables))) .nil =
      ((z ∈ᴮ b) ⇔ (z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z) := by
    erw [boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_and]
    have hr := NativeRenaming.formula_realize (S := model (CollapseCohen.Algebra I))
      φ Scotts.Cohen.separationVariables (.cons z (.cons b (.cons a p))) (.cons z p) .nil
      (fun i => Fin.cases rfl (fun _ => rfl) i)
    erw [hr]
    change bihimp (z ∈ᴮ b) ((z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z) = _
    simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]
  simp only [hh, ← separate_mem]
  exact PureFunctionGraphs.equality_by_membership b (separate φ p a)

theorem separate_unique {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤
      GroundStructure.uniqueDefinitionValue (Scotts.Cohen.separationFormula φ) (.cons a p) (separate φ p a) := by
  unfold GroundStructure.uniqueDefinitionValue GroundStructure.definitionValue
  rw [separationFormula_realize]
  refine le_inf bv_refl ?_
  apply le_iInf
  intro b
  rw [separationFormula_realize]
  exact le_of_eq ba_imp_self.symm

theorem hereditary_of_definable_subset
    (a x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (ha : Γ ≤ hereditary a) (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (hsub : Γ ≤ x ⊆ᴮ a) : Γ ≤ hereditary x := by
  apply hereditary_of_members x hx
  intro z
  exact (le_inf (inf_le_left.trans ha)
    (mem_of_mem_subset (inf_le_left.trans hsub) inf_le_right)).trans
    (hereditary_transitive a z)

theorem hereditary_separate {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (ha : Γ ≤ hereditary a)
    (hp : ∀ i : Fin n, Γ ≤ hereditary (p.nth i.val i.isLt)) :
    Γ ≤ hereditary (separate φ p a) := by
  apply hereditary_of_members (separate φ p a)
  · apply definitionValue_of_uniqueDefinition (Scotts.Cohen.separationFormula φ) (.cons a p) _ _
      (le_top.trans (separate_unique φ p a))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha.trans (hereditary_le_definitionValue a)
    · exact (hp j).trans (hereditary_le_definitionValue _)
  · intro z
    rw [separate_mem]
    exact (le_inf (inf_le_left.trans ha) (inf_le_right.trans inf_le_left)).trans
      (hereditary_transitive a z)

/-- Separation by literal ambient ground-language formulas. The predicate on
the right has its actual ambient interpretation, not an implicit relativization. -/
theorem ambient_separation {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet (CollapseCohen.Algebra I)) n)
    (a : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (ha : Γ ≤ hereditary a)
    (hp : ∀ i : Fin n, Γ ≤ hereditary (p.nth i.val i.isLt)) :
    Γ ≤ ⨆ b : bSet (CollapseCohen.Algebra I), hereditary b ⊓
      ⨅ z : bSet (CollapseCohen.Algebra I),
        (z ∈ᴮ b ⇔ (z ∈ᴮ a) ⊓ GroundStructure.definitionValue φ p z) := by
  apply le_iSup_of_le (separate φ p a)
  refine le_inf (hereditary_separate φ p a ha hp) ?_
  apply le_iInf
  intro z
  rw [separate_mem, _root_.biimp]
  simp only [ba_imp_self, inf_top_eq, le_top]

theorem definitionValue_prod
    (a b : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (ha : Γ ≤ ProductMemberDefinitions.definitionValue a)
    (hb : Γ ≤ ProductMemberDefinitions.definitionValue b) :
    Γ ≤ ProductMemberDefinitions.definitionValue (prod a b) := by
  let e : Bool → bSet (CollapseCohen.Algebra I) := fun c => if c then a else b
  have he : ∀ c, Γ ≤ ProductMemberDefinitions.definitionValue (e c) := by
    intro c
    cases c
    · exact hb
    · exact ha
  apply definitionValue_of_countable_parameters (I := I) (Γ := Γ) e (prod a b) he
  intro σ _ h
  have hm : mapName σ.val (prod a b) = prod (mapName σ.val a) (mapName σ.val b) := by
    simpa only [homName_orderIso] using HomomorphismFunctions.homName_prod
      (CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val) a b
  rw [hm]
  exact prod_congr (h true) (h false)

theorem hereditary_prod
    (a b : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (ha : Γ ≤ hereditary a) (hb : Γ ≤ hereditary b) : Γ ≤ hereditary (prod a b) := by
  apply hereditary_of_members (prod a b)
    (definitionValue_prod a b (ha.trans (hereditary_le_definitionValue a))
      (hb.trans (hereditary_le_definitionValue b)))
  intro z
  obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff₂.mp
    (show Γ ⊓ (z ∈ᴮ prod a b) ≤ z ∈ᴮ prod a b from inf_le_right)
  have hxH := (le_inf (inf_le_left.trans ha) hx).trans (hereditary_transitive a x)
  have hyH := (le_inf (inf_le_left.trans hb) hy).trans (hereditary_transitive b y)
  exact (le_inf (bv_symm he) (hereditary_orderedPair x y hxH hyH)).trans
    (hereditary_ext (pair x y) z)

/-- Any parameter-free unary operation with a proved literal graph formula
preserves supported-filter definability. -/
theorem definitionValue_operation (ψ : bounded_formula language 2)
    (F : bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I))
    (hψ : ∀ y x, realize ψ (.cons y (.cons x .nil)) = y =ᴮ F x)
    (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x ≤ ProductMemberDefinitions.definitionValue (F x) := by
  unfold ProductMemberDefinitions.definitionValue
  apply iSup_mono
  intro S
  exact HereditaryAxioms.pureGroundReal_operation ψ F hψ
    (ProductSupportDefinitions.supportFilter S.val) x

theorem definitionValue_union (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x ≤
      ProductMemberDefinitions.definitionValue (bv_union x) :=
  definitionValue_operation (I := I) HereditaryAxioms.unionFormula
    (bv_union (𝔹 := CollapseCohen.Algebra I))
    (HereditaryAxioms.unionFormula_realize (β := CollapseCohen.Algebra I)) x

theorem hereditary_union (x : bSet (CollapseCohen.Algebra I)) :
    hereditary x ≤ hereditary (bv_union x) := by
  apply hereditary_of_members (bv_union x)
    ((hereditary_le_definitionValue x).trans (definitionValue_union x))
  intro y
  have hm : y ∈ᴮ bv_union x = ⨆ z, (z ∈ᴮ x) ⊓ (y ∈ᴮ z) :=
    le_antisymm ((bv_union_spec_split _ _).mp le_rfl) ((bv_union_spec_split _ _).mpr le_rfl)
  rw [hm, inf_iSup_eq]
  apply iSup_le
  intro z
  exact (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
    (hereditary_transitive x z)) (inf_le_right.trans inf_le_right)).trans
      (hereditary_transitive z y)

end Scotts.Cohen.ProductHereditarySeparation
end Mod_Scotts_Cohen_ProductHereditarySeparation

section Mod_Scotts_Cohen_ProductODPresentations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The literal OD presentation in the collapse-Cohen product

The original sentence asserts ordinal definability of an ordered tuple
containing the carrier and all four arithmetic fields. Boolean ordered-pair
injectivity extracts field invariance from that assertion. Local carrier
invariance and the original internal size bound then give supported-filter
definitions of every carrier member. No separate OD assertion for the carrier,
ambient CH, or CCC assumption on the product is introduced.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductODPresentations

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth ProductRelativeAutomorphisms

section General

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def fields (C : Code β) : Fin 5 → bSet β :=
  ![C.domain, C.zero, C.one, C.add, C.mul]

noncomputable def packed (C : Code β) : bSet β :=
  pair C.domain (pair C.zero (pair C.one (pair C.add C.mul)))

theorem packed_fields_fixed (C : Code β) (σ : β ≃o β) {Γ : β}
    (h : Γ ≤ mapName σ (packed C) =ᴮ packed C) :
    ∀ i, Γ ≤ mapName σ (fields C i) =ᴮ fields C i := by
  simp only [packed, Expanded.mapName_pair] at h
  have hd := h.trans eq_of_eq_pair_left
  have hrest := h.trans eq_of_eq_pair_right
  have hz := hrest.trans eq_of_eq_pair_left
  have hrest' := hrest.trans eq_of_eq_pair_right
  have ho := hrest'.trans eq_of_eq_pair_left
  have hrest'' := hrest'.trans eq_of_eq_pair_right
  intro i
  fin_cases i
  · exact hd
  · exact hz
  · exact ho
  · exact hrest''.trans eq_of_eq_pair_left
  · exact hrest''.trans eq_of_eq_pair_right

/-- Exact evaluation of the original OD subformula, without replacing its
packed-presentation argument by the carrier. -/
theorem presentationFormula_realize (C : Code β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil =
    boolean_realize_bounded_formula (S := V β) (.cons (packed C) .nil)
      (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil := by
  change boolean_realize_bounded_formula (S := V β)
    (Erdos501.FOL.dvecOfCtx (fields C))
    (Erdos501.FOL.tr (Scotts.FOL.Composition.predicateF
      Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil = _
  rw [BooleanComposition.predicateF_one_realize]
  rfl

end General

variable {I : Type}

/-- Relative invariance under fixers of the original condition suffices for
supported-filter definability. The empty input family in countable closure
still supports the condition itself; no invariance outside that condition is
required. -/
theorem condition_fixed_definitionValue (x : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hx : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      Γ ≤ mapName σ.val x =ᴮ x) : Γ ≤ ProductMemberDefinitions.definitionValue x := by
  let e : Empty → bSet (CollapseCohen.Algebra I) := fun j => nomatch j
  apply ProductCountableDefinability.definitionValue_of_countable_parameters
    (I := I) (Γ := Γ) e x (fun j => nomatch j)
  intro σ hσ _
  exact hx σ hσ

theorem ordinal_definitionValue (x : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons x .nil) (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil) :
    Γ ≤ ProductMemberDefinitions.definitionValue x := by
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, hfix⟩ :=
    UniformOrdinalDefinitions.exists_local_definitionFormula_fixed x hΛ (hΛΓ.trans hdef)
  exact ⟨Δ, hΔ, hΔΛ, condition_fixed_definitionValue x
    (fun σ hσ => hfix σ.val hσ)⟩

theorem fields_definitionValue (C : Code (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (packed C) .nil)
      (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil) :
    ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i) := by
  intro i
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, hfix⟩ :=
    UniformOrdinalDefinitions.exists_local_definitionFormula_fixed (packed C) hΛ (hΛΓ.trans hdef)
  exact ⟨Δ, hΔ, hΔΛ, condition_fixed_definitionValue (fields C i)
    (fun σ hσ => packed_fields_fixed C σ.val (hfix σ.val hσ) i)⟩

/-- The small family used here is the carrier, but only invariance of that
carrier is extracted from OD of the packed presentation. -/
theorem domain_member_definitionValue [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (a : PSet) (ha : Cardinal.mk a.Type ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (packed C) .nil)
      (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil)
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (check a) (.cons C.domain .nil)) injects_into_f .nil)
    (hx : Γ ≤ x ∈ᴮ C.domain) : Γ ≤ ProductMemberDefinitions.definitionValue x := by
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, hfix⟩ :=
    UniformOrdinalDefinitions.exists_local_definitionFormula_fixed (packed C) hΛ (hΛΓ.trans hdef)
  have hΔΓ := hΔΛ.trans hΛΓ
  obtain ⟨e, he⟩ := DefinableSmallFamilies.exists_familyName_of_injection_formula
    a C.domain x (hΔΓ.trans hsmall) (hΔΓ.trans hx)
  refine ⟨Δ, hΔ, hΔΛ, ?_⟩
  apply RelativeLocalMemberSupport.locally_condition_invariant_member_definition
    hI ha e Δ C.domain x hΔ he _ (hΔΓ.trans hx)
  intro σ hσ
  exact packed_fields_fixed C σ.val (hfix σ.val hσ) 0

/-- The two exact literal inputs give definitions of every field and every
carrier member needed by the hereditary code-fiber construction. -/
theorem presentation_definability [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (a : PSet) (ha : Cardinal.mk a.Type ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil)
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (check a) (.cons C.domain .nil)) injects_into_f .nil) :
    (∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i)) ∧
      (∀ x : bSet (CollapseCohen.Algebra I),
        Γ ⊓ (x ∈ᴮ C.domain) ≤ ProductMemberDefinitions.definitionValue x) := by
  have hd := hdef.trans_eq (presentationFormula_realize C)
  exact ⟨fields_definitionValue C hd, fun x => domain_member_definitionValue hI a ha C x
    (inf_le_left.trans hd) (inf_le_left.trans hsmall) inf_le_right⟩

/-- Checked ground aleph one denotes the actual product aleph one by the
proved product cardinal theorem, not by a false product-CCC assumption. -/
theorem sizeAlephOne_le_injection [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (A : bSet (CollapseCohen.Algebra I)) :
    boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I)) (.cons A .nil)
      (Erdos501.FOL.tr Scotts.FOL.SetCardinality.sizeAlephOneFormula) .nil ≤
    boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (check (PSet.card_ex (Cardinal.aleph 1))) (.cons A .nil)) injects_into_f .nil := by
  rw [realize_injects_into]
  exact CandidateValues.sizeAlephOne_le_injects_of_omegaOne (CollapseCohenCH.omegaOne hI) A

/-- Direct input from the original candidate and packed-OD clauses of
Scott's sentence, on any product condition and without ambient CH. -/
theorem candidate_presentation_definability [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ CandidateValues.value C)
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil) :
    (∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i)) ∧
      (∀ x : bSet (CollapseCohen.Algebra I),
        Γ ⊓ (x ∈ᴮ C.domain) ≤ ProductMemberDefinitions.definitionValue x) := by
  apply presentation_definability hI (PSet.card_ex (Cardinal.aleph 1))
    ((PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)).le.trans
      Cardinal.aleph_one_le_continuum) C hdef
  exact (hc.trans (CandidateValues.size_of_candidate C)).trans
    (sizeAlephOne_le_injection hI C.domain)

/-- A convenient catalogue input, retaining the carrier as a set and all
Boolean membership guards rather than choosing its members externally. -/
theorem candidate_domain_members [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ CandidateValues.value C)
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil) :
    Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue C.domain := by
  have hm := (candidate_presentation_definability hI C hc hdef).2
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  exact hm x

end Scotts.Cohen.ProductODPresentations
end Mod_Scotts_Cohen_ProductODPresentations

section Mod_Scotts_Cohen_ArithmeticLowerQueries
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The concrete comparison used for local lower bounds: the half of the
first graph value is below the second graph value. Every quantified value is
an actual name, and halving is represented by its actual hereditary graph. -/

namespace Scotts.Cohen.ArithmeticLowerQueries

open bSet Lattice Scotts.Forcing
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance BooleanArithmeticCodeCongruence
open BooleanOrderTypes BooleanArithmeticAutomorphisms OpenReading
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def guardedLess (C : Code β) (a b : bSet β) : β :=
  guardedTruth C (lessAt (0 : Fin 2) 1) ![a, b]

theorem guardedLess_ext_left (C : Code β) (b : bSet β) : B_ext (fun a => guardedLess C a b) := by
  intro a a'
  exact (guardedTruth_congr C _ ![a, b] ![a', b] (Γ := a =ᴮ a')
    (by intro i; fin_cases i; exact le_rfl; exact bv_refl)).le.trans inf_le_right

theorem guardedLess_ext_right (C : Code β) (a : bSet β) : B_ext (guardedLess C a) := by
  intro b b'
  exact (guardedTruth_congr C _ ![a, b] ![a, b'] (Γ := b =ᴮ b')
    (by intro i; fin_cases i; exact bv_refl; exact le_rfl)).le.trans inf_le_right

theorem guardedLess_eq (C : Code β) (a b : bSet β) {Γ : β}
    (ha : Γ ≤ a ∈ᴮ C.domain) (hb : Γ ≤ b ∈ᴮ C.domain) :
    Γ ⊓ guardedLess C a b = Γ ⊓ less C a b := by
  have he := guardedTruth_eq_below C (lessAt (0 : Fin 2) 1) ![a, b]
    (by intro i; fin_cases i; exact ha; exact hb)
  simpa only [guardedLess, lessAt_truth, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using he

theorem guardedLess_fixed_covariance (σ : β ≃o β) (C : Code β)
    (hC : EqualFields ⊤ (mapCode σ C) C) (a b : bSet β) :
    guardedLess C (mapName σ a) (mapName σ b) = σ (guardedLess C a b) :=
  guardedTruth_fixed_covariance σ C _ ![a, b] ![mapName σ a, mapName σ b] hC
    (by intro i; fin_cases i <;> exact bv_refl)

theorem pull_fixed_covariance (σ : β ≃o β) (F : bSet β) (E T : bSet β → β)
    (hF : (⊤ : β) ≤ mapName σ F =ᴮ F)
    (hE : ∀ y, T (mapName σ y) = σ (E y)) (r : bSet β) :
    (⨆ y : bSet β, (pair (mapName σ r) y ∈ᴮ F) ⊓ T y) =
      σ (⨆ y : bSet β, (pair r y ∈ᴮ F) ⊓ E y) := by
  rw [map_iSup, ← (nameEquiv σ).iSup_comp]
  apply iSup_congr
  intro y
  change (pair (mapName σ r) (mapName σ y) ∈ᴮ F) ⊓ T (mapName σ y) = _
  have hm : (pair (mapName σ r) (mapName σ y) ∈ᴮ F) = σ (pair r y ∈ᴮ F) := by
    rw [← Expanded.mapName_pair, ← mapName_mem]
    exact (ArithmeticCheckSets.extensional_top B_ext_mem_right hF).symm
  rw [hm, hE, map_inf]

noncomputable def half (C : Code β) (D : bSet β) (u v : bSet β) : β :=
  ⨆ a : bSet β, (pair u a ∈ᴮ D) ⊓ guardedLess C a v

theorem half_ext_left (C : Code β) (D v : bSet β) : B_ext (fun u => half C D u v) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const)

theorem half_ext_right (C : Code β) (D u : bSet β) : B_ext (half C D u) :=
  B_ext_iSup (h := fun a => B_ext_inf B_ext_const (guardedLess_ext_right C a))

theorem half_evaluation (C : Code β) (D u a v : bSet β) {Γ : β}
    (hf : Γ ≤ is_func D) (ha : Γ ≤ pair u a ∈ᴮ D) :
    Γ ⊓ half C D u v = Γ ⊓ guardedLess C a v :=
  functional_graph_evaluation D u a _ (guardedLess_ext_left C v) hf ha

theorem half_fixed_covariance (σ : β ≃o β) (C : Code β) (D : bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C) (hD : (⊤ : β) ≤ mapName σ D =ᴮ D)
    (u v : bSet β) : half C D (mapName σ u) (mapName σ v) = σ (half C D u v) :=
  pull_fixed_covariance σ D (fun a => guardedLess C a v)
    (fun a => guardedLess C a (mapName σ v)) hD
    (fun a => guardedLess_fixed_covariance σ C hC a v) u

noncomputable def comparison (C : Code β) (h D : bSet β) (p : Condition ℕ)
    (r t : bSet β) : β :=
  (bitPattern (nameBits r) p ⊓ bitPattern (nameBits t) p) ⊓
    GraphImageRelation.value h (half C D) r t

noncomputable def level (C : Code β) (h : bSet β) (p : Condition ℕ) (a r : bSet β) : β :=
  bitPattern (nameBits r) p ⊓ ⨆ v : bSet β, (pair r v ∈ᴮ h) ⊓ guardedLess C a v

theorem comparison_ext_left (C : Code β) (h D : bSet β) (p : Condition ℕ) (t : bSet β) :
    B_ext (fun r => comparison C h D p r t) :=
  B_ext_inf (B_ext_inf (bitPattern_ext_real p) B_ext_const) (GraphImageRelation.ext_left h _ t)

theorem comparison_ext_right (C : Code β) (h D : bSet β) (p : Condition ℕ) (r : bSet β) :
    B_ext (comparison C h D p r) :=
  B_ext_inf (B_ext_inf B_ext_const (bitPattern_ext_real p)) (GraphImageRelation.ext_right h _ r)

theorem level_ext (C : Code β) (h : bSet β) (p : Condition ℕ) (a : bSet β) :
    B_ext (level C h p a) :=
  B_ext_inf (bitPattern_ext_real p)
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_pair_mem_left B_ext_const))

theorem comparison_fixed_covariance (σ : β ≃o β) (C : Code β) (h D : bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C)
    (hh : (⊤ : β) ≤ mapName σ h =ᴮ h) (hD : (⊤ : β) ≤ mapName σ D =ᴮ D)
    (p : Condition ℕ) (r t : bSet β) :
    comparison C h D p (mapName σ r) (mapName σ t) = σ (comparison C h D p r t) := by
  unfold comparison
  rw [bitPattern_mapName, bitPattern_mapName,
    GraphImageRelation.fixed_covariance σ h _ hh (half_fixed_covariance σ C D hC hD), map_inf, map_inf]

theorem level_fixed_covariance (σ : β ≃o β) (C : Code β) (h a : bSet β)
    (hC : EqualFields ⊤ (mapCode σ C) C)
    (hh : (⊤ : β) ≤ mapName σ h =ᴮ h) (ha : (⊤ : β) ≤ mapName σ a =ᴮ a)
    (p : Condition ℕ) (r : bSet β) :
    level C h p a (mapName σ r) = σ (level C h p a r) := by
  have he (v : bSet β) : guardedLess C a (mapName σ v) = σ (guardedLess C a v) := by
    have ht := ArithmeticCheckSets.extensional_top (guardedLess_ext_left C (mapName σ v)) ha
    exact ht.symm.trans (guardedLess_fixed_covariance σ C hC a v)
  unfold level
  rw [bitPattern_mapName, pull_fixed_covariance σ h _ _ hh he, map_inf]

theorem image_left_evaluation (C : Code β) (h D r t u a : bSet β) {Γ : β}
    (hh : Γ ≤ is_func h) (hru : Γ ≤ pair r u ∈ᴮ h)
    (hD : Γ ≤ is_func D) (hua : Γ ≤ pair u a ∈ᴮ D) :
    Γ ⊓ GraphImageRelation.value h (half C D) r t =
      Γ ⊓ (⨆ v : bSet β, (pair t v ∈ᴮ h) ⊓ guardedLess C a v) := by
  rw [GraphImageRelation.left_evaluation h _ (half_ext_left C D) r t u hh hru,
    inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro v
  exact ArithmeticTermSoundness.restricted_and rfl (half_evaluation C D u a v hD hua)

end Scotts.Cohen.ArithmeticLowerQueries
end Mod_Scotts_Cohen_ArithmeticLowerQueries


