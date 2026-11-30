-- Prove2me | Definitions.hex_11.hex_1f.Def_definable_saturated_scotts_20
-- name    : definable_saturated_scotts_20
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:33:44.617337+00:00
-- url     : https://prove2.me/theorems/111f5248-334b-563e-af3e-d513cb8c6f9f
-- title:
--   Definable saturated arithmetic: forcing and category library (part 20)
-- statement:
--   Part 20 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.GroundDefinability, Scotts.Arithmetic.SaturatedExtensions, Scotts.Forcing.FamilyInjections, Scotts.Forcing.HereditaryPredicates, Scotts.Forcing.InternalFreeFilters, Scotts.Forcing.PartialUniformizationGraph, Scotts.Forcing.SchroederBernstein, Scotts.Forcing.InternalRealUncountability, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_24.hex_8b.Def_definable_saturated_scotts_19
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.Hom.BoundedLattice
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_GroundDefinability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Relative definability from one name and finite ground parameters

These are explicit external joins of actual first-order unique-definition values.
They are not asserted to be internally uniform truth predicates or existing
inner models. Expanded and pure-language joins agree because reflected rank
parameters can be eliminated, while their ground traces are allowed parameters.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def embedPureTerm : ∀ {n l}, bounded_preterm L_ZFC n l → bounded_preterm language n l
  | _, _, .bd_var i => .bd_var i
  | _, _, .bd_func f => .bd_func f
  | _, _, .bd_app t s => .bd_app (embedPureTerm t) (embedPureTerm s)

def embedPureFormula : ∀ {n l}, bounded_preformula L_ZFC n l → bounded_preformula language n l
  | _, _, .bd_falsum => .bd_falsum
  | _, _, .bd_equal t s => .bd_equal (embedPureTerm t) (embedPureTerm s)
  | _, _, .bd_rel .ε => .bd_rel .mem
  | _, _, .bd_apprel φ t => .bd_apprel (embedPureFormula φ) (embedPureTerm t)
  | _, _, .bd_imp φ ψ => .bd_imp (embedPureFormula φ) (embedPureFormula ψ)
  | _, _, .bd_all φ => .bd_all (embedPureFormula φ)

theorem embedPureTerm_realize : ∀ {n l} (t : bounded_preterm L_ZFC n l)
    (v : DVec (bSet β) n) (xs : DVec (bSet β) l),
    boolean_realize_bounded_term (S := model β) v (embedPureTerm t) xs =
      boolean_realize_bounded_term (S := V β) v t xs
  | _, _, .bd_var _, _, _ => by
      simp only [embedPureTerm, boolean_realize_bounded_term]
      rfl
  | _, _, .bd_func _, _, _ => by
      simp only [embedPureTerm, boolean_realize_bounded_term, model, V]
  | _, _, .bd_app t s, v, xs => by
      simp only [embedPureTerm, boolean_realize_bounded_term]
      erw [embedPureTerm_realize s v .nil]
      exact embedPureTerm_realize t v _

theorem embedPureFormula_realize : ∀ {n l} (φ : bounded_preformula L_ZFC n l)
    (v : DVec (bSet β) n) (xs : DVec (bSet β) l),
    boolean_realize_bounded_formula (S := model β) v (embedPureFormula φ) xs =
      boolean_realize_bounded_formula (S := V β) v φ xs
  | _, _, .bd_falsum, _, _ => rfl
  | _, _, .bd_equal t s, v, _ => by
      simp only [embedPureFormula, boolean_realize_bounded_formula]
      erw [embedPureTerm_realize t v .nil, embedPureTerm_realize s v .nil]
      rfl
  | _, _, .bd_rel .ε, _, .cons x (.cons y .nil) => rfl
  | _, _, .bd_apprel φ t, v, xs => by
      simp only [embedPureFormula, boolean_realize_bounded_formula]
      erw [embedPureTerm_realize t v .nil]
      exact embedPureFormula_realize φ v _
  | _, _, .bd_imp φ ψ, v, xs => by
      simp only [embedPureFormula, boolean_realize_bounded_formula]
      erw [embedPureFormula_realize φ v xs, embedPureFormula_realize ψ v xs]
  | _, _, .bd_all φ, v, xs => by
      apply iInf_congr
      intro x
      exact embedPureFormula_realize φ (.cons x v) xs

noncomputable def pureUniqueDefinitionValue {n} (φ : bounded_formula L_ZFC (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) : β :=
  boolean_realize_bounded_formula (S := V β) (.cons x p) φ .nil ⊓
    ⨅ y : bSet β, imp (boolean_realize_bounded_formula (S := V β) (.cons y p) φ .nil)
      (y =ᴮ x)

theorem embedPure_unique {n} (φ : bounded_formula L_ZFC (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) :
    uniqueDefinitionValue (embedPureFormula φ) p x = pureUniqueDefinitionValue φ p x := by
  unfold uniqueDefinitionValue definitionValue realize pureUniqueDefinitionValue
  erw [embedPureFormula_realize]
  congr 1
  apply iInf_congr
  intro y
  erw [embedPureFormula_realize]
  rfl

noncomputable def expandedGroundRealValue (r x : bSet β) : β :=
  ⨆ n : ℕ, ⨆ p : DVec PSet n, ⨆ φ : bounded_formula language (n + 2),
    uniqueDefinitionValue φ (.cons r (p.map check)) x

noncomputable def pureGroundRealValue (r x : bSet β) : β :=
  ⨆ n : ℕ, ⨆ p : DVec PSet n, ⨆ φ : bounded_formula L_ZFC (n + 2),
    pureUniqueDefinitionValue φ (.cons r (p.map check)) x

/-- The extra ground predicate does not enlarge relative definability when
arbitrary finite ground parameters are already allowed. -/
theorem expandedGroundReal_eq_pure (r x : bSet β) :
    expandedGroundRealValue r x = pureGroundRealValue r x := by
  apply le_antisymm
  · apply iSup_le
    intro n
    apply iSup_le
    intro p
    apply iSup_le
    intro φ
    obtain ⟨θ, G, ψ, hψ⟩ := eliminate_unique_definition φ (.cons r (p.map check)) x le_rfl
    let q : DVec PSet (n + 2) := (p.concat θ.toPSet).concat G
    apply le_iSup_of_le (n + 2)
    apply le_iSup_of_le q
    apply le_iSup_of_le ψ
    simpa only [pureUniqueDefinitionValue, q, DVec.map_concat, DVec.concat] using hψ
  · apply iSup_le
    intro n
    apply iSup_le
    intro p
    apply iSup_le
    intro φ
    apply le_iSup_of_le n
    apply le_iSup_of_le p
    apply le_iSup_of_le (embedPureFormula φ)
    exact (embedPure_unique φ (.cons r (p.map check)) x).ge

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinability

section Mod_Scotts_Arithmetic_SaturatedExtensions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! First-order set formulas for saturated elementary extensions of the actual
natural-number arithmetic structure. These statements identify standard-ZFSet
semantics; they do not assume transfer to arbitrary or Boolean-valued models. -/

open FirstOrder FirstOrder.Language Erdos501.FOL Scotts.ModelTheory

namespace Scotts.Arithmetic.SaturatedExtensions

open SetCodes ElementaryMaps Saturation
open Scotts.FOL.Composition

noncomputable section

private theorem predicate5_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (φ : L.BoundedFormula Empty 5) (a b c d f : Tm) (v : Fin n → ZFSet.{0}) :
    (predicateF φ ![a, b, c, d, f] n).Realize e v ↔
      φ.Realize e ![(a n).realize (Sum.elim e v), (b n).realize (Sum.elim e v),
        (c n).realize (Sum.elim e v), (d n).realize (Sum.elim e v),
        (f n).realize (Sum.elim e v)] := by
  rw [predicateF_realize_env]
  apply Iff.of_eq
  apply congrArg (φ.Realize e)
  funext i
  fin_cases i <;> rfl

private theorem predicate11_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (φ : L.BoundedFormula Empty 11)
    (a b c d f a' b' c' d' f' g : Tm) (v : Fin n → ZFSet.{0}) :
    (predicateF φ ![a, b, c, d, f, a', b', c', d', f', g] n).Realize e v ↔
      φ.Realize e ![(a n).realize (Sum.elim e v), (b n).realize (Sum.elim e v),
        (c n).realize (Sum.elim e v), (d n).realize (Sum.elim e v),
        (f n).realize (Sum.elim e v), (a' n).realize (Sum.elim e v),
        (b' n).realize (Sum.elim e v), (c' n).realize (Sum.elim e v),
        (d' n).realize (Sum.elim e v), (f' n).realize (Sum.elim e v),
        (g n).realize (Sum.elim e v)] := by
  rw [predicateF_realize_env]
  apply Iff.of_eq
  apply congrArg (φ.Realize e)
  funext i
  fin_cases i <;> rfl

@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem naturalEmbeddingFormula_realize (c : Code.{0}) :
    naturalEmbeddingFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      ∃ zero one add mul,
        NaturalCode.naturalCodeFormula.Realize default ![ZFSet.omega, zero, one, add, mul] ∧
        ∃ g, elementaryMapFormula.Realize default
          ![ZFSet.omega, zero, one, add, mul, c.domain, c.zero, c.one, c.add, c.mul, g] := by
  simp only [naturalEmbeddingFormula, naturalEmbeddingF, exF, andF,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, predicate5_realize,
    predicate11_realize]
  simp [varT, omT]

attribute [local instance] Code.decodedStructure

theorem naturalEmbeddingFormula_iff (c : Code.{0}) :
    naturalEmbeddingFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      Nonempty (ℕ ↪ₑ[language] c.domain) := by
  rw [naturalEmbeddingFormula_realize]
  constructor
  · rintro ⟨zero, one, add, mul, hn, g, he⟩
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
      (NaturalCode.naturalCodeFormula_iff _ _ _ _ _).mp hn
    obtain ⟨e, _⟩ := (elementaryMapFormula_iff NaturalNumbers.code c g).mp he
    exact ⟨e.comp NaturalNumbers.structureEquiv.toElementaryEmbedding⟩
  · rintro ⟨e⟩
    let f : NaturalNumbers.code.domain ↪ₑ[language] c.domain :=
      e.comp NaturalNumbers.structureEquiv.symm.toElementaryEmbedding
    refine ⟨NaturalNumbers.code.zero, NaturalNumbers.code.one,
      NaturalNumbers.code.add, NaturalNumbers.code.mul, ?_, functionGraph f, ?_⟩
    · exact (NaturalCode.naturalCodeFormula_iff _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact (elementaryMapFormula_iff NaturalNumbers.code c _).mpr ⟨f, rfl⟩

theorem saturatedExtensionFormula_iff (c : Code.{0}) :
    saturatedExtensionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      Nonempty (ℕ ↪ₑ[language] c.domain) ∧ CountablySaturated language c.domain := by
  rw [saturatedExtensionFormula, BoundedFormula.realize_inf,
    BoundedFormula.realize_inf, validFormula_realize_iff, naturalEmbeddingFormula_iff,
    saturatedFormula_iff]
  exact and_iff_right c.valid

/-- Under CH, the previously constructed genuine saturated model satisfies
the uniform extension predicate and has actual set-cardinality aleph one. -/
theorem exists_saturatedExtensionFormula_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c : Code.{0},
      saturatedExtensionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ∧
      c.domain.card = Cardinal.aleph 1 := by
  obtain ⟨c, he, hs, hcard, _⟩ := exists_saturated_setCode_aleph_one hCH
  exact ⟨c, (saturatedExtensionFormula_iff c).mpr ⟨he, hs⟩, hcard⟩

/-- Every model satisfying the uniform predicate has every external real
in its standard system, by the actual binary-digit arithmetic formulas. -/
theorem full_standardSystem_of_saturatedExtensionFormula (c : Code.{0})
    (h : saturatedExtensionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul]) :
    standardSystem c.domain arithmeticDigitFormula = Set.univ := by
  obtain ⟨⟨e⟩, hs⟩ := (saturatedExtensionFormula_iff c).mp h
  exact full_arithmetic_standardSystem_of_countablySaturated e hs

end

end Scotts.Arithmetic.SaturatedExtensions
end Mod_Scotts_Arithmetic_SaturatedExtensions

section Mod_Scotts_Forcing_FamilyInjections
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Choosing the first entry of a ground-indexed catalogue in actual Boolean
semantics. A well-order of the ground index makes equal entries choose the same
index, including when their equalities have intermediate Boolean values. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.FamilyInjections

universe u
variable {β ι : Type u} [NontrivialCompleteBooleanAlgebra β]

noncomputable def firstValue (v : ι → β) (i : ι) : β :=
  v i ⊓ (⨆ j : {j // WellOrderingRel j i}, v j.val)ᶜ

theorem firstValue_le (v : ι → β) (i : ι) : firstValue v i ≤ v i := inf_le_left

theorem firstValue_cover (v : ι → β) : (⨆ i, firstValue v i) = ⨆ i, v i := by
  apply le_antisymm (iSup_mono (firstValue_le v))
  apply iSup_le; intro i
  apply (IsWellFounded.wf (r := WellOrderingRel)).induction i
  intro i ih
  calc
    v i = firstValue v i ⊔ (v i ⊓ ⨆ j : {j // WellOrderingRel j i}, v j.val) := by
      simpa only [firstValue, sdiff_eq] using
        (sup_sdiff_inf (v i) (⨆ j : {j // WellOrderingRel j i}, v j.val)).symm
    _ ≤ ⨆ j, firstValue v j := sup_le (le_iSup _ i)
      (inf_le_right.trans (iSup_le (fun j => ih j.val j.property)))

theorem firstValue_disjoint (v : ι → β) {i j : ι} (hne : i ≠ j) :
    firstValue v i ⊓ firstValue v j ≤ ⊥ := by
  rcases trichotomous_of (r := WellOrderingRel) i j with hij | hij | hij
  · exact bv_absurd _
      ((inf_le_left.trans inf_le_left).trans
        (le_iSup (fun k : {k // WellOrderingRel k j} => v k.val) ⟨i, hij⟩))
      (inf_le_right.trans inf_le_right)
  · exact (hne hij).elim
  · exact bv_absurd _
      ((inf_le_right.trans inf_le_left).trans
        (le_iSup (fun k : {k // WellOrderingRel k i} => v k.val) ⟨j, hij⟩))
      (inf_le_left.trans inf_le_right)

noncomputable def coefficient (e : ι → bSet β) (x : bSet β) (i : ι) : β :=
  firstValue (fun j => x =ᴮ e j) i

theorem coefficient_ext (e : ι → bSet β) (i : ι) : B_ext (fun x => coefficient e x i) :=
  B_ext_inf B_ext_bv_eq_left
    (B_ext_neg (h := B_ext_iSup (h := fun _ => B_ext_bv_eq_left)))

noncomputable def relation (a : PSet.{u}) (e : a.Type → bSet β) (x z : bSet β) : β :=
  ⨆ i : a.Type, coefficient e x i ⊓ (z =ᴮ check (a.Func i))

theorem relation_left_ext (a : PSet.{u}) (e : a.Type → bSet β) (z : bSet β) :
    B_ext (fun x => relation a e x z) :=
  B_ext_iSup (h := fun i => B_ext_inf (coefficient_ext e i) B_ext_const)

theorem relation_right_ext (a : PSet.{u}) (e : a.Type → bSet β) (x : bSet β) :
    B_ext (relation a e x) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left)

theorem relation_elim {a : PSet.{u}} {e : a.Type → bSet β} {x z : bSet β} {Γ r : β}
    (h : Γ ≤ relation a e x z)
    (hs : ∀ i : a.Type, ∀ Δ : β, Δ ≤ Γ → Δ ≤ coefficient e x i →
      Δ ≤ z =ᴮ check (a.Func i) → Δ ≤ r) : Γ ≤ r := by
  apply (le_inf le_rfl h).trans
  unfold relation
  rw [inf_iSup_eq]
  apply iSup_le; intro i
  exact hs i _ inf_le_left (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right)

theorem relation_unique (a : PSet.{u}) (e : a.Type → bSet β)
    {x y z : bSet β} {Γ : β} (hy : Γ ≤ relation a e x y) (hz : Γ ≤ relation a e x z) :
    Γ ≤ y =ᴮ z := by
  apply relation_elim hy
  intro i Δ hΔ hi hyi
  apply relation_elim (hΔ.trans hz)
  intro j Θ hΘ hj hzj
  by_cases he : i = j
  · subst j
    exact bv_trans (hΘ.trans hyi) (bv_symm hzj)
  · exact ((le_inf (hΘ.trans hi) hj).trans (firstValue_disjoint _ he)).trans bot_le

theorem relation_injective (a : PSet.{u})
    (hinj : ∀ i j : a.Type, PSet.Equiv (a.Func i) (a.Func j) → i = j)
    (e : a.Type → bSet β) {x y z : bSet β} {Γ : β}
    (hx : Γ ≤ relation a e x z) (hy : Γ ≤ relation a e y z) : Γ ≤ x =ᴮ y := by
  apply relation_elim hx
  intro i Δ hΔ hi hzi
  apply relation_elim (hΔ.trans hy)
  intro j Θ hΘ hj hzj
  by_cases he : i = j
  · subst j
    exact bv_trans ((hΘ.trans hi).trans (firstValue_le _ _))
      (bv_symm (hj.trans (firstValue_le _ _)))
  · have hneq : ¬ PSet.Equiv (a.Func i) (a.Func j) := fun h => he (hinj i j h)
    have heq := bv_trans (bv_symm (hΘ.trans hzi)) hzj
    rw [check_bv_eq_bot_of_not_equiv hneq] at heq
    exact heq.trans bot_le

theorem relation_total (a : PSet.{u}) (e : a.Type → bSet β) (x : bSet β) :
    (x ∈ᴮ Scotts.Cohen.familyName e) ≤
      ⨆ z : bSet β, (z ∈ᴮ check a) ⊓ relation a e x z := by
  rw [Scotts.Cohen.mem_familyName, ← firstValue_cover (fun i => x =ᴮ e i)]
  apply iSup_le; intro i
  apply le_iSup_of_le (check (a.Func i))
  exact le_inf (check_mem PSet.mem_mk')
    (le_iSup_of_le i (le_inf le_rfl bv_refl))

/-- A catalogue with distinct ground index labels admits an actual internal
injection of its range back into its ground index set. -/
theorem family_injects_check (a : PSet.{u})
    (hinj : ∀ i j : a.Type, PSet.Equiv (a.Func i) (a.Func j) → i = j)
    (e : a.Type → bSet β) :
    (⊤ : β) ≤ injects_into (Scotts.Cohen.familyName e) (check a) := by
  apply injects_into_of_injection_into
  apply le_iSup_of_le (BooleanRelations.graph (Scotts.Cohen.familyName e) (check a) (relation a e))
  refine le_inf ?_ ?_
  · apply BooleanRelations.graph_is_function _ _ _ (relation_left_ext a e) (relation_right_ext a e)
    · intro x; exact inf_le_right.trans (relation_total a e x)
    · intro x y z
      exact relation_unique a e (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · apply BooleanRelations.graph_is_inj _ _ _ (relation_left_ext a e) (relation_right_ext a e)
    intro x y z
    exact relation_injective a hinj e (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right)

theorem check_injects_of_distinct (a : PSet.{u})
    (hinj : ∀ i j : a.Type, PSet.Equiv (a.Func i) (a.Func j) → i = j)
    (e : a.Type → bSet β) (B : bSet β)
    (hmem : ∀ i, (⊤ : β) ≤ e i ∈ᴮ B)
    (hdistinct : ∀ i j, i ≠ j → e i =ᴮ e j ≤ ⊥) :
    (⊤ : β) ≤ injects_into (check a) B := by
  classical
  cases a with
  | mk ι d =>
    let A : bSet β := check (PSet.mk ι d)
    have hcongr : ∀ i j : A.type, A.func i =ᴮ A.func j ≤ e i =ᴮ e j := by
      intro i j
      by_cases hij : i = j
      · subst j; exact le_top.trans_eq (bv_eq_refl _).symm
      · have hne : ¬ PSet.Equiv (d i) (d j) := fun h => hij (hinj i j h)
        change (check (d i) : bSet β) =ᴮ check (d j) ≤ _
        rw [check_bv_eq_bot_of_not_equiv hne]
        exact bot_le
    apply le_iSup_of_le (functionMk (u := A) e hcongr)
    refine le_inf (le_inf (functionMk_is_func (u := A) e hcongr) ?_)
      (functionMk_inj_of_inj (u := A) hdistinct hcongr)
    apply le_iInf; intro x; rw [← deduction, top_inf_eq, mem_unfold]
    change (⨆ i : ι, (⊤ : β) ⊓ (x =ᴮ check (d i))) ≤ _
    simp only [top_inf_eq]
    apply iSup_le; intro i
    apply le_iSup_of_le (e i)
    refine le_inf (le_top.trans (hmem i)) ?_
    exact bv_rw' le_rfl (ϕ := fun z => pair z (e i) ∈ᴮ functionMk (u := A) e hcongr)
      (h_congr := B_ext_pair_mem_left)
      (H_new := le_top.trans (functionMk_self (u := A) (F := e) (h_congr := hcongr) (i := i)))

end Scotts.Forcing.FamilyInjections
end Mod_Scotts_Forcing_FamilyInjections

section Mod_Scotts_Forcing_HereditaryPredicates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The hereditary part of a Boolean-valued class, witnessed by actual small
transitive sets. It is exactly the largest extensional transitive subpredicate.
These theorems construct a class predicate, not yet a model of all ZF axioms. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryPredicates

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

noncomputable def allValue (P : bSet β → β) (T : bSet β) : β :=
  ⨅ y : bSet β, imp (y ∈ᴮ T) (P y)

noncomputable def value (P : bSet β → β) (x : bSet β) : β :=
  ⨆ T : bSet β, (is_transitive T ⊓ allValue P T) ⊓ (x ∈ᴮ T)

theorem value_ext (P : bSet β → β) : B_ext (value P) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_mem_left)

theorem allValue_ext (P : bSet β → β) : B_ext (allValue P) :=
  B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const))

theorem allValue_member {P : bSet β → β} {T x : bSet β} {Γ : β}
    (hT : Γ ≤ allValue P T) (hx : Γ ≤ x ∈ᴮ T) : Γ ≤ P x :=
  (le_inf (hT.trans (iInf_le _ x)) hx).trans bv_imp_elim

theorem value_le (P : bSet β → β) (x : bSet β) : value P x ≤ P x := by
  apply iSup_le; intro T
  exact allValue_member (inf_le_left.trans inf_le_right) inf_le_right

theorem value_transitive (P : bSet β → β) (x y : bSet β) :
    value P x ⊓ (y ∈ᴮ x) ≤ value P y := by
  unfold value
  rw [iSup_inf_eq]
  apply iSup_le; intro T
  apply le_iSup_of_le T
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  exact mem_of_mem_subset
    (subset_of_mem_transitive (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_right)) inf_le_right

theorem value_mono {P Q : bSet β → β} (h : ∀ x, P x ≤ Q x) (x : bSet β) :
    value P x ≤ value Q x := by
  apply iSup_mono; intro T
  apply inf_le_inf_right
  apply inf_le_inf_left
  apply iInf_mono; intro y
  exact sup_le_sup_left (h y) _

/-- A bounded part of a transitive Boolean class is an actual transitive set. -/
theorem comprehend_stage_transitive (Q : bSet β → β) (hQ : B_ext Q)
    (htrans : ∀ x y, Q x ⊓ (y ∈ᴮ x) ≤ Q y) (θ : Ordinal.{u}) :
    (⊤ : β) ≤ is_transitive (comprehend Q (RankHierarchy.stage θ)) := by
  apply le_iInf; intro x; rw [← deduction]
  rw [subset_unfold']
  apply le_iInf; intro y; rw [← deduction]
  rw [BooleanRelations.mem_comprehend_eq Q hQ, BooleanRelations.mem_comprehend_eq Q hQ]
  refine le_inf ?_ ?_
  · exact mem_of_mem_subset
      ((inf_le_left.trans (inf_le_right.trans inf_le_left)).trans
        (RankHierarchy.stage_transitive θ x)) inf_le_right
  · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans
      (htrans x y)

/-- No class-sized transitive-closure witness is used: intersect with a rank
stage large enough for the given name, then apply actual comprehension. -/
theorem greatest (P Q : bSet β → β) (hQ : B_ext Q)
    (htrans : ∀ x y, Q x ⊓ (y ∈ᴮ x) ≤ Q y)
    (hsub : ∀ x, Q x ≤ P x) (x : bSet β) : Q x ≤ value P x := by
  let θ := Order.succ (dom x).rank
  let T : bSet β := comprehend Q (RankHierarchy.stage θ)
  apply le_iSup_of_le T
  refine le_inf (le_inf (le_top.trans (comprehend_stage_transitive Q hQ htrans θ)) ?_) ?_
  · apply le_iInf; intro y; rw [← deduction]
    rw [show y ∈ᴮ T = (y ∈ᴮ RankHierarchy.stage θ) ⊓ Q y from
      BooleanRelations.mem_comprehend_eq Q hQ _ y]
    exact (inf_le_right.trans inf_le_right).trans (hsub y)
  · rw [show x ∈ᴮ T = (x ∈ᴮ RankHierarchy.stage θ) ⊓ Q x from
      BooleanRelations.mem_comprehend_eq Q hQ _ x]
    exact le_inf (le_top.trans (RankHierarchy.name_mem_succ_rank x)) le_rfl

theorem value_idempotent (P : bSet β → β) (x : bSet β) :
    value (value P) x = value P x :=
  le_antisymm (value_le (value P) x)
    (greatest (value P) (value P) (value_ext P) (value_transitive P) (fun _ => le_rfl) x)

theorem ground_le_value (P : bSet β → β) (hground : ∀ x, GroundPredicate.value x ≤ P x)
    (x : bSet β) : GroundPredicate.value x ≤ value P x :=
  greatest P GroundPredicate.value GroundPredicate.value_ext GroundPredicate.transitive hground x

theorem value_ground (x : bSet β) : value GroundPredicate.value x = GroundPredicate.value x :=
  le_antisymm (value_le _ x) (ground_le_value _ (fun _ => le_rfl) x)

theorem check_mem_hereditary (P : bSet β → β) (hground : ∀ x, GroundPredicate.value x ≤ P x)
    (a : PSet.{u}) : (⊤ : β) ≤ value P (check a) := by
  rw [← GroundPredicate.value_check a]
  exact ground_le_value P hground (check a)

/-- Adjoining one locally specified set to a transitive class remains
transitive when every member of that set already belongs to the class. -/
theorem adjoin_le_value (P Q : bSet β → β) (hP : B_ext P) (hQ : B_ext Q)
    (htrans : ∀ x y, Q x ⊓ (y ∈ᴮ x) ≤ Q y) (hsub : ∀ x, Q x ≤ P x)
    (x : bSet β) {Γ : β} (hx : Γ ≤ P x)
    (hmembers : ∀ y, Γ ⊓ (y ∈ᴮ x) ≤ Q y) : Γ ≤ value P x := by
  let R : bSet β → β := fun y => Q y ⊔ (Γ ⊓ (y =ᴮ x))
  have hR : B_ext R := B_ext_sup (h₁ := hQ) (h₂ := B_ext_inf B_ext_const B_ext_bv_eq_left)
  have hRtrans : ∀ y z, R y ⊓ (z ∈ᴮ y) ≤ R z := by
    intro y z
    change (Q y ⊔ (Γ ⊓ (y =ᴮ x))) ⊓ (z ∈ᴮ y) ≤ _
    rw [inf_sup_right]
    apply sup_le
    · exact (htrans y z).trans le_sup_left
    · apply le_trans _ (le_sup_left : Q z ≤ R z)
      apply le_trans _ (hmembers z)
      exact le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans subst_congr_mem_right)
  have hRsub : ∀ y, R y ≤ P y := by
    intro y
    apply sup_le (hsub y)
    exact bv_rw' inf_le_right (h_congr := hP) (H_new := inf_le_left.trans hx)
  exact ((le_inf le_rfl bv_refl).trans le_sup_right).trans
    (greatest P R hR hRtrans hRsub x)

/-- The usual hereditary recursion law, proved through actual transitive-set
witnesses rather than postulated as an informal class recursion. -/
theorem value_eq (P : bSet β → β) (hP : B_ext P) (x : bSet β) :
    value P x = P x ⊓ allValue (value P) x := by
  apply le_antisymm
  · refine le_inf (value_le P x) ?_
    apply le_iInf; intro y; rw [← deduction]
    exact value_transitive P x y
  · exact adjoin_le_value P (value P) hP (value_ext P) (value_transitive P)
      (value_le P) x inf_le_left (fun y =>
        allValue_member (inf_le_left.trans inf_le_right) inf_le_right)

theorem value_of_ground_members (P : bSet β → β) (hP : B_ext P)
    (hground : ∀ x, GroundPredicate.value x ≤ P x) (x : bSet β) {Γ : β}
    (hx : Γ ≤ P x) (hmembers : ∀ y, Γ ⊓ (y ∈ᴮ x) ≤ GroundPredicate.value y) :
    Γ ≤ value P x :=
  adjoin_le_value P GroundPredicate.value hP GroundPredicate.value_ext
    GroundPredicate.transitive hground x hx hmembers

/-- Every relatively definable real is automatically hereditary when all
ground sets lie in the underlying definability class. -/
theorem value_eq_of_subset_omega (P : bSet β → β) (hP : B_ext P)
    (hground : ∀ x, GroundPredicate.value x ≤ P x) (x : bSet β)
    (hx : (⊤ : β) ≤ x ⊆ᴮ omega) : value P x = P x := by
  apply le_antisymm (value_le P x)
  apply value_of_ground_members P hP hground x le_rfl
  intro y
  exact (mem_of_mem_subset (le_top.trans hx) inf_le_right).trans
    (GroundPredicate.mem_check_le_value PSet.omega y)

theorem transitive_covariance (σ : β ≃o β) (T : bSet β) :
    is_transitive (mapName σ T) = σ (is_transitive T) := by
  unfold is_transitive
  rw [OrderIso.map_iInf, ← (nameEquiv σ).iInf_comp]
  apply iInf_congr; intro x
  exact (congrArg₂ imp (mapName_mem σ x T) (mapName_subset σ x T)).trans (map_imp σ _ _).symm

theorem allValue_covariance (σ : β ≃o β) (P : bSet β → β)
    (hP : ∀ x, P (mapName σ x) = σ (P x)) (T : bSet β) :
    allValue P (mapName σ T) = σ (allValue P T) := by
  unfold allValue
  rw [OrderIso.map_iInf, ← (nameEquiv σ).iInf_comp]
  apply iInf_congr; intro x
  exact (congrArg₂ imp (mapName_mem σ x T) (hP x)).trans (map_imp σ _ _).symm

theorem value_covariance (σ : β ≃o β) (P : bSet β → β)
    (hP : ∀ x, P (mapName σ x) = σ (P x)) (x : bSet β) :
    value P (mapName σ x) = σ (value P x) := by
  unfold value
  rw [OrderIso.map_iSup, ← (nameEquiv σ).iSup_comp]
  apply iSup_congr; intro T
  change (is_transitive (mapName σ T) ⊓ allValue P (mapName σ T)) ⊓
    (mapName σ x ∈ᴮ mapName σ T) = _
  simp only [transitive_covariance, allValue_covariance σ P hP,
    mapName_mem, map_inf]

end Scotts.Forcing.HereditaryPredicates
end Mod_Scotts_Forcing_HereditaryPredicates

section Mod_Scotts_Forcing_InternalFreeFilters
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean free-filter families and Zorn's lemma. The empty family is
admitted so unions of empty chains satisfy the precise upstream Zorn hypothesis.
The maximal family constructed here is internal: no checked external ultrafilter
is asserted to decide the new subsets of omega. Ultrafilter decision is a further
theorem, not part of the definition of maximality below. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalFreeFilters

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  classical
  by_contra hn
  have hz : Γ ⊓ (⨆ i, f i) ≤ ⊥ := by
    rw [inf_iSup_eq]
    apply iSup_le; intro i
    by_contra hi
    exact hn ⟨i, Γ ⊓ f i, bot_lt_iff_not_le_bot.mpr hi, inf_le_left, inf_le_right⟩
  exact (not_lt_of_ge ((le_inf le_rfl h).trans hz)) hΓ

noncomputable def upward (U : bSet β) : β :=
  ⨅ a : bSet β, ⨅ b : bSet β,
    imp (a ∈ᴮ U) (imp (b ⊆ᴮ omega) (imp (a ⊆ᴮ b) (b ∈ᴮ U)))

noncomputable def intersectionClosed (U : bSet β) : β :=
  ⨅ a : bSet β, ⨅ b : bSet β, imp ((a ∈ᴮ U) ⊓ (b ∈ᴮ U)) (a ∩ᴮ b ∈ᴮ U)

noncomputable def avoidsInitialSegments (U : bSet β) : β :=
  ⨅ n : bSet β, imp (n ∈ᴮ omega) (n ∈ᴮ U)ᶜ

/-- A possibly empty upward/intersection-closed family of subsets of omega
containing no finite initial segment. All quantifiers range over actual names. -/
noncomputable def free (U : bSet β) : β :=
  (U ⊆ᴮ bv_powerset omega) ⊓ (upward U ⊓ (intersectionClosed U ⊓ avoidsInitialSegments U))

theorem free_ext : B_ext (free (β := β)) := by
  unfold free upward intersectionClosed avoidsInitialSegments
  repeat' first
  | exact B_ext_const
  | exact B_ext_mem_right
  | exact B_ext_subset_left
  | apply B_ext_inf
  | apply B_ext_imp
  | apply B_ext_neg
  | apply B_ext_iInf
  | intro i

theorem upward_of_free {U a b : bSet β} {Γ : β} (hf : Γ ≤ free U)
    (ha : Γ ≤ a ∈ᴮ U) (hb : Γ ≤ b ⊆ᴮ omega) (hab : Γ ≤ a ⊆ᴮ b) : Γ ≤ b ∈ᴮ U := by
  have h := hf.trans (inf_le_right.trans inf_le_left)
  have h' := h.trans ((iInf_le _ a).trans (iInf_le _ b))
  exact (le_inf ((le_inf ((le_inf h' ha).trans bv_imp_elim) hb).trans bv_imp_elim) hab).trans bv_imp_elim

theorem intersection_of_free {U a b : bSet β} {Γ : β} (hf : Γ ≤ free U)
    (ha : Γ ≤ a ∈ᴮ U) (hb : Γ ≤ b ∈ᴮ U) : Γ ≤ a ∩ᴮ b ∈ᴮ U := by
  have h := hf.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact (le_inf (h.trans ((iInf_le _ a).trans (iInf_le _ b))) (le_inf ha hb)).trans bv_imp_elim

theorem avoids_of_free {U n : bSet β} {Γ : β} (hf : Γ ≤ free U)
    (hn : Γ ≤ n ∈ᴮ omega) : Γ ≤ (n ∈ᴮ U)ᶜ := by
  have h := hf.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  exact (le_inf (h.trans (iInf_le _ n)) hn).trans bv_imp_elim

noncomputable def families : bSet β := comprehend free (bv_powerset (bv_powerset omega))

theorem mem_families (U : bSet β) : U ∈ᴮ families = free U := by
  rw [families, BooleanRelations.mem_comprehend_eq _ free_ext]
  have h : U ∈ᴮ bv_powerset (bv_powerset omega) = U ⊆ᴮ bv_powerset omega :=
    le_antisymm (mem_powerset_iff.mp le_rfl) (mem_powerset_iff.mpr le_rfl)
  rw [h, free, ← inf_assoc, inf_idem]

theorem free_empty : (⊤ : β) ≤ free (∅ : bSet β) := by
  apply le_inf empty_subset
  apply le_inf
  · unfold upward
    apply le_iInf; intro a; apply le_iInf; intro b; rw [← deduction]
    exact (bot_of_mem_empty inf_le_right).trans bot_le
  · apply le_inf
    · unfold intersectionClosed
      apply le_iInf; intro a; apply le_iInf; intro b; rw [← deduction]
      exact (bot_of_mem_empty (inf_le_right.trans inf_le_left)).trans bot_le
    · unfold avoidsInitialSegments
      apply le_iInf; intro n; rw [← deduction]
      apply le_compl_iff_disjoint_left.mpr
      apply disjoint_iff_inf_le.mpr
      exact bot_of_mem_empty inf_le_left

theorem union_members (C a : bSet β) :
    a ∈ᴮ bv_union C = ⨆ U : bSet β, (U ∈ᴮ C) ⊓ (a ∈ᴮ U) :=
  le_antisymm ((bv_union_spec_split C a).mp le_rfl) ((bv_union_spec_split C a).mpr le_rfl)

theorem mem_union_of_mem {C U a : bSet β} {Γ : β}
    (hU : Γ ≤ U ∈ᴮ C) (ha : Γ ≤ a ∈ᴮ U) : Γ ≤ a ∈ᴮ bv_union C := by
  rw [union_members]
  exact le_iSup_of_le U (le_inf hU ha)

noncomputable def chain (C : bSet β) : β :=
  ⨅ U : bSet β, ⨅ W : bSet β, imp ((U ∈ᴮ C) ⊓ (W ∈ᴮ C)) ((U ⊆ᴮ W) ⊔ (W ⊆ᴮ U))

theorem comparable {C U W : bSet β} {Γ : β} (hC : Γ ≤ chain C)
    (hU : Γ ≤ U ∈ᴮ C) (hW : Γ ≤ W ∈ᴮ C) : Γ ≤ (U ⊆ᴮ W) ⊔ (W ⊆ᴮ U) :=
  (le_inf (hC.trans ((iInf_le _ U).trans (iInf_le _ W))) (le_inf hU hW)).trans bv_imp_elim

theorem member_free {C U : bSet β} {Γ : β} (hC : Γ ≤ C ⊆ᴮ families)
    (hU : Γ ≤ U ∈ᴮ C) : Γ ≤ free U :=
  (mem_of_mem_subset hC hU).trans_eq (mem_families U)

/-- Unions of internally comparable families remain free, including the empty
chain. This is the substantive closure hypothesis required by Boolean Zorn. -/
theorem free_union {C : bSet β} {Γ : β} (hC : Γ ≤ C ⊆ᴮ families)
    (hchain : Γ ≤ chain C) : Γ ≤ free (bv_union C) := by
  apply le_inf
  · rw [subset_unfold']; apply le_iInf; intro a; rw [← deduction]
    rw [union_members, inf_iSup_eq]
    apply iSup_le; intro U
    have hf := member_free (U := U) (Γ := Γ ⊓ ((U ∈ᴮ C) ⊓ (a ∈ᴮ U)))
      (inf_le_left.trans hC) (inf_le_right.trans inf_le_left)
    exact mem_of_mem_subset (hf.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · apply le_inf
    · unfold upward
      apply le_iInf; intro a; apply le_iInf; intro b
      rw [← deduction, ← deduction, ← deduction]
      apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
      have ham := (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      rw [union_members] at ham
      obtain ⟨U, Θ, hΘ, hΘΔ, hu⟩ := local_iSup _ hΔ ham
      have hc := hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hC))))
      have hf := member_free hc (hu.trans inf_le_left)
      exact ⟨Θ, hΘ, hΘΔ, mem_union_of_mem (hu.trans inf_le_left)
        (upward_of_free hf (hu.trans inf_le_right)
          (hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_right))) (hΘΔ.trans (hle.trans inf_le_right)))⟩
    · apply le_inf
      · unfold intersectionClosed
        apply le_iInf; intro a; apply le_iInf; intro b; rw [← deduction]
        apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
        have ham := hle.trans (inf_le_right.trans inf_le_left)
        rw [union_members] at ham
        obtain ⟨U, Θ, hΘ, hΘΔ, hu⟩ := local_iSup _ hΔ ham
        have hbm := hΘΔ.trans (hle.trans (inf_le_right.trans inf_le_right))
        rw [union_members] at hbm
        obtain ⟨W, Λ, hΛ, hΛΘ, hw⟩ := local_iSup _ hΘ hbm
        have hc := hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_left.trans hC)))
        have hcomp := comparable (hΛΘ.trans (hΘΔ.trans (hle.trans (inf_le_left.trans hchain))))
          (hΛΘ.trans (hu.trans inf_le_left)) (hw.trans inf_le_left)
        have hUf := member_free hc (hΛΘ.trans (hu.trans inf_le_left))
        have hWf := member_free hc (hw.trans inf_le_left)
        refine ⟨Λ, hΛ, hΛΘ.trans hΘΔ, (le_inf le_rfl hcomp).trans ?_⟩
        rw [inf_sup_left]
        apply sup_le
        · apply mem_union_of_mem (inf_le_left.trans (hw.trans inf_le_left))
          apply intersection_of_free (inf_le_left.trans hWf)
          · exact mem_of_mem_subset inf_le_right (inf_le_left.trans (hΛΘ.trans (hu.trans inf_le_right)))
          · exact inf_le_left.trans (hw.trans inf_le_right)
        · apply mem_union_of_mem (inf_le_left.trans (hΛΘ.trans (hu.trans inf_le_left)))
          apply intersection_of_free (inf_le_left.trans hUf)
          · exact inf_le_left.trans (hΛΘ.trans (hu.trans inf_le_right))
          · exact mem_of_mem_subset inf_le_right (inf_le_left.trans (hw.trans inf_le_right))
      · unfold avoidsInitialSegments
        apply le_iInf; intro n; rw [← deduction]
        apply le_compl_iff_disjoint_left.mpr
        apply disjoint_iff_inf_le.mpr
        rw [inf_comm, union_members, inf_iSup_eq]
        apply iSup_le; intro U
        have hf := member_free (U := U) (Γ := (Γ ⊓ (n ∈ᴮ omega)) ⊓ ((U ∈ᴮ C) ⊓ (n ∈ᴮ U)))
          (inf_le_left.trans (inf_le_left.trans hC))
          (inf_le_right.trans inf_le_left)
        have hn := avoids_of_free hf (inf_le_left.trans inf_le_right)
        exact (le_inf (inf_le_right.trans inf_le_right) hn).trans (by simp)

noncomputable def maximal (U : bSet β) : β :=
  free U ⊓ ⨅ W : bSet β, imp (free W) (imp (U ⊆ᴮ W) (U =ᴮ W))

theorem maximal_ext : B_ext (maximal (β := β)) := by
  unfold maximal
  exact B_ext_inf free_ext (B_ext_iInf (h := fun W => B_ext_imp (h₁ := B_ext_const)
    (h₂ := B_ext_imp (h₁ := B_ext_subset_left) (h₂ := B_ext_bv_eq_left))))

/-- A genuinely internal maximal free filter exists, by the proved Boolean
Zorn theorem and its proved maximum principle. -/
theorem exists_maximal : ∃ U : bSet β, (⊤ : β) ≤ maximal U := by
  have hnonempty : (families (β := β) =ᴮ ∅)ᶜ = ⊤ := by
    apply top_le_iff.mp
    apply nonempty_of_exists_mem
    apply le_iSup_of_le (∅ : bSet β)
    rw [mem_families]
    exact free_empty
  have hc : (⊤ : β) ≤ ⨅ C : bSet β,
      imp ((C ⊆ᴮ families) ⊓ chain C) (bv_union C ∈ᴮ families) := by
    apply le_iInf; intro C; rw [← deduction, mem_families]
    exact free_union (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have hz := bSet_zorns_lemma (families (β := β)) hnonempty hc
  simp_rw [mem_families] at hz
  obtain ⟨U, hU⟩ := maximum_principle (maximal (β := β)) maximal_ext
  exact ⟨U, hU ▸ hz⟩

end Scotts.Forcing.InternalFreeFilters
end Mod_Scotts_Forcing_InternalFreeFilters

section Mod_Scotts_Forcing_PartialUniformizationGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A genuine set graph cut out of the given relation. Functional countable
recipes are combined by the first-active rule. Its domain value is computed
exactly; no external set of pointwise chosen witnesses is used. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PartialUniformizationGraph

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def predicate (W : ℕ → bSet β → bSet β → β) (x y : bSet β) : β :=
  (x ⊆ᴮ omega) ⊓ FirstWitness.selected W x y

noncomputable def graph (R : bSet β) (W : ℕ → bSet β → bSet β → β) : bSet β :=
  comprehend (BooleanRelations.graphPredicate (predicate W)) R

theorem subset_relation (R : bSet β) (W : ℕ → bSet β → bSet β → β) :
    (⊤ : β) ≤ graph R W ⊆ᴮ R := comprehend_subset _

theorem pair_mem (R : bSet β) (W : ℕ → bSet β → bSet β → β)
    (hleft : ∀ n y, B_ext (fun x => W n x y)) (hright : ∀ n x, B_ext (W n x))
    (hR : ∀ n x y, W n x y ≤ pair x y ∈ᴮ R) (x y : bSet β) :
    pair x y ∈ᴮ graph R W = predicate W x y := by
  rw [graph, BooleanRelations.mem_comprehend_eq _ (BooleanRelations.graphPredicate_ext _)]
  rw [BooleanRelations.graphPredicate_pair (predicate W)
    (fun y => B_ext_inf (B_ext_subset_left (y := omega)) (FirstWitness.selected_ext_left W hleft y))
    (fun x => B_ext_inf B_ext_const (FirstWitness.selected_ext_right W hright x))]
  exact inf_eq_right.mpr (inf_le_right.trans (FirstWitness.selected_le_relation W R hR x y))

theorem domain_value (R : bSet β) (W : ℕ → bSet β → bSet β → β)
    (hleft : ∀ n y, B_ext (fun x => W n x y)) (hright : ∀ n x, B_ext (W n x))
    (hR : ∀ n x y, W n x y ≤ pair x y ∈ᴮ R) (x : bSet β) :
    (⨆ y : bSet β, pair x y ∈ᴮ graph R W) =
      (x ⊆ᴮ omega) ⊓ ⨆ n : ℕ, FirstWitness.available W n x := by
  simp only [pair_mem R W hleft hright hR, predicate, ← inf_iSup_eq]
  rw [FirstWitness.selected_domain]

theorem functional (R : bSet β) (W : ℕ → bSet β → bSet β → β)
    (hleft : ∀ n y, B_ext (fun x => W n x y)) (hright : ∀ n x, B_ext (W n x))
    (hR : ∀ n x y, W n x y ≤ pair x y ∈ᴮ R)
    (hunique : ∀ n x y z, W n x y ⊓ W n x z ≤ y =ᴮ z) :
    (⊤ : β) ≤ is_func (graph R W) := by
  apply le_iInf; intro x
  apply le_iInf; intro x'
  apply le_iInf; intro y
  apply le_iInf; intro y'
  rw [← deduction, ← deduction, pair_mem R W hleft hright hR,
    pair_mem R W hleft hright hR]
  apply le_trans _ (FirstWitness.selected_unique W hunique x y y')
  apply le_inf
  · exact inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  · exact bv_rw' inf_le_right (ϕ := fun z => FirstWitness.selected W z y')
      (h_congr := FirstWitness.selected_ext_left W hleft y')
      (H_new := inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem predicate_covariance (σ : β ≃o β) (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x y, W n (mapName σ x) (mapName σ y) = σ (W n x y)) (x y : bSet β) :
    predicate W (mapName σ x) (mapName σ y) = σ (predicate W x y) := by
  unfold predicate
  rw [FirstWitness.selected_covariance σ W hW, ← mapName_omega σ,
    mapName_subset, map_inf, mapName_omega]

theorem graphPredicate_covariance (σ : β ≃o β) (W : ℕ → bSet β → bSet β → β)
    (hW : ∀ n x y, W n (mapName σ x) (mapName σ y) = σ (W n x y)) (z : bSet β) :
    BooleanRelations.graphPredicate (predicate W) (mapName σ z) =
      σ (BooleanRelations.graphPredicate (predicate W) z) := by
  unfold BooleanRelations.graphPredicate
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  apply iSup_congr; intro x
  rw [← (nameEquiv σ).iSup_comp, OrderIso.map_iSup]
  apply iSup_congr; intro y
  change (mapName σ z =ᴮ pair (mapName σ x) (mapName σ y)) ⊓
    predicate W (mapName σ x) (mapName σ y) = _
  rw [← Expanded.mapName_pair, mapName_bv_eq, predicate_covariance σ W hW, map_inf]

theorem graph_fixed (σ : β ≃o β) (R : bSet β) (W : ℕ → bSet β → bSet β → β)
    (hR : (⊤ : β) ≤ mapName σ R =ᴮ R)
    (hW : ∀ n x y, W n (mapName σ x) (mapName σ y) = σ (W n x y)) :
    (⊤ : β) ≤ mapName σ (graph R W) =ᴮ graph R W := by
  have hm (z : bSet β) : mapName σ z ∈ᴮ graph R W = σ (z ∈ᴮ graph R W) := by
    have hr : mapName σ z ∈ᴮ R = mapName σ z ∈ᴮ mapName σ R :=
      le_antisymm (subst_congr_mem_right' (le_top.trans (bv_symm hR)) le_rfl)
        (subst_congr_mem_right' (le_top.trans hR) le_rfl)
    simp only [graph, BooleanRelations.mem_comprehend_eq _ (BooleanRelations.graphPredicate_ext _)]
    rw [hr, mapName_mem, graphPredicate_covariance σ W hW, map_inf]
  apply le_trans _ (bSet_axiom_of_extensionality _ _)
  apply le_iInf; intro z
  obtain ⟨w, rfl⟩ := (nameEquiv σ).surjective z
  change (⊤ : β) ≤ imp (mapName σ w ∈ᴮ mapName σ (graph R W)) (mapName σ w ∈ᴮ graph R W) ⊓
    imp (mapName σ w ∈ᴮ graph R W) (mapName σ w ∈ᴮ mapName σ (graph R W))
  rw [hm, mapName_mem, ba_imp_self, inf_top_eq]

end Scotts.Forcing.PartialUniformizationGraph
end Mod_Scotts_Forcing_PartialUniformizationGraph

section Mod_Scotts_Forcing_SchroederBernstein
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! An actual Boolean-valued Schroeder--Bernstein construction.  The auxiliary
fixed predicate is external; comprehension realizes it as a small subset name.
No internal recursion or choice of representatives of forced-equality classes
is assumed. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SchroederBernstein

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

noncomputable def rangeValue (B g x : bSet β) : β :=
  ⨆ b : bSet β, (b ∈ᴮ B) ⊓ (pair b x ∈ᴮ g)

noncomputable def forwardValue (A B f g : bSet β) (P : bSet β → β) (x : bSet β) : β :=
  ⨆ a : bSet β, ((a ∈ᴮ A) ⊓ P a) ⊓
    ⨆ b : bSet β, ((b ∈ᴮ B) ⊓ (pair a b ∈ᴮ f)) ⊓ (pair b x ∈ᴮ g)

noncomputable def step (A B f g : bSet β) (P : bSet β → β) (x : bSet β) : β :=
  (x ∈ᴮ A) ⊓ ((rangeValue B g x)ᶜ ⊔ forwardValue A B f g P x)

theorem step_mono (A B f g : bSet β) : Monotone (step A B f g) := by
  intro P Q h x
  apply inf_le_inf_left
  apply sup_le_sup_left
  apply iSup_mono; intro a
  exact inf_le_inf_right _ (inf_le_inf_left _ (h a))

theorem step_ext (A B f g : bSet β) (P : bSet β → β) : B_ext (step A B f g P) :=
  B_ext_inf B_ext_mem_left
    (B_ext_sup
      (h₁ := B_ext_neg (h := B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_pair_mem_right)))
      (h₂ := B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
        (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_pair_mem_right)))))

noncomputable def stepHom (A B f g : bSet β) : (bSet β → β) →o (bSet β → β) :=
  ⟨step A B f g, step_mono A B f g⟩

noncomputable def color (A B f g : bSet β) : bSet β → β := (stepHom A B f g).lfp

theorem color_eq (A B f g x : bSet β) :
    color A B f g x = step A B f g (color A B f g) x :=
  congrFun (stepHom A B f g).map_lfp.symm x

theorem color_ext (A B f g : bSet β) : B_ext (color A B f g) := by
  have h : color A B f g = step A B f g (color A B f g) := funext (color_eq A B f g)
  rw [h]
  exact step_ext A B f g _

theorem color_le_mem (A B f g x : bSet β) : color A B f g x ≤ x ∈ᴮ A := by
  rw [color_eq]
  exact inf_le_left

noncomputable def colorName (A B f g : bSet β) : bSet β :=
  comprehend (color A B f g) A

theorem mem_colorName (A B f g x : bSet β) :
    x ∈ᴮ colorName A B f g = color A B f g x := by
  rw [colorName, BooleanRelations.mem_comprehend_eq _ (color_ext A B f g)]
  exact inf_eq_right.mpr (color_le_mem A B f g x)

theorem outside_range_le_color (A B f g x : bSet β) :
    (x ∈ᴮ A) ⊓ (rangeValue B g x)ᶜ ≤ color A B f g x := by
  rw [color_eq]
  exact inf_le_inf_left _ le_sup_left

theorem forward_le_color (A B f g x : bSet β) :
    (x ∈ᴮ A) ⊓ forwardValue A B f g (color A B f g) x ≤ color A B f g x := by
  rw [color_eq A B f g x]
  exact inf_le_inf_left _ le_sup_right

theorem color_forward {A B f g a b c : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) (hg : Γ ≤ is_function B A g)
    (hc : Γ ≤ color A B f g c) (hcb : Γ ≤ pair c b ∈ᴮ f)
    (hba : Γ ≤ pair b a ∈ᴮ g) : Γ ≤ color A B f g a := by
  apply le_trans _ (forward_le_color A B f g a)
  refine le_inf (mem_codomain_of_is_function hba hg) ?_
  apply le_iSup_of_le c
  refine le_inf (le_inf (hc.trans (color_le_mem A B f g c)) hc) ?_
  exact le_iSup_of_le b
    (le_inf (le_inf (mem_codomain_of_is_function hcb hf) hcb) hba)

theorem range_of_not_color {A B f g a : bSet β} {Γ : β}
    (ha : Γ ≤ a ∈ᴮ A) (hc : Γ ≤ (color A B f g a)ᶜ) :
    Γ ≤ rangeValue B g a := by
  have h : Γ ≤ imp (rangeValue B g a)ᶜ ⊥ := by
    rw [← deduction]
    apply bv_absurd (color A B f g a)
    · exact (le_inf (inf_le_left.trans ha) inf_le_right).trans
        (outside_range_le_color A B f g a)
    · exact inf_le_left.trans hc
  simpa only [imp_bot, compl_compl] using h

theorem color_reverse {A B f g a b : bSet β} {Γ : β}
    (hg : Γ ≤ is_injective_function B A g)
    (hba : Γ ≤ pair b a ∈ᴮ g) (hc : Γ ≤ color A B f g a) :
    Γ ≤ ⨆ c : bSet β, color A B f g c ⊓ (pair c b ∈ᴮ f) := by
  have hr : Γ ≤ rangeValue B g a :=
    le_iSup_of_le b (le_inf (mem_domain_of_is_function hba (hg.trans inf_le_left)) hba)
  have himp : Γ ≤ imp (rangeValue B g a)
      (forwardValue A B f g (color A B f g) a) :=
    (hc.trans_eq (color_eq A B f g a)).trans inf_le_right
  have hforward := (le_inf himp hr).trans bv_imp_elim
  apply (le_inf le_rfl hforward).trans
  unfold forwardValue
  rw [inf_iSup_eq]
  apply iSup_le; intro c
  rw [← inf_assoc, inf_iSup_eq]
  apply iSup_le; intro y
  have hctx : (Γ ⊓ ((c ∈ᴮ A) ⊓ color A B f g c)) ⊓
      (((y ∈ᴮ B) ⊓ (pair c y ∈ᴮ f)) ⊓ (pair y a ∈ᴮ g)) ≤ Γ :=
    inf_le_left.trans inf_le_left
  have hya : (Γ ⊓ ((c ∈ᴮ A) ⊓ color A B f g c)) ⊓
      (((y ∈ᴮ B) ⊓ (pair c y ∈ᴮ f)) ⊓ (pair y a ∈ᴮ g)) ≤ pair y a ∈ᴮ g :=
    inf_le_right.trans inf_le_right
  have he : (Γ ⊓ ((c ∈ᴮ A) ⊓ color A B f g c)) ⊓
      (((y ∈ᴮ B) ⊓ (pair c y ∈ᴮ f)) ⊓ (pair y a ∈ᴮ g)) ≤ y =ᴮ b :=
    eq_of_is_inj_of_eq (hctx.trans (hg.trans inf_le_right)) bv_refl hya (hctx.trans hba)
  apply le_iSup_of_le c
  exact le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
    (bv_rw' (bv_symm he) (h_congr := B_ext_pair_mem_right)
      (H_new := inf_le_right.trans (inf_le_left.trans inf_le_right)))

noncomputable def selected (A B f g a b : bSet β) : β :=
  (color A B f g a ⊓ (pair a b ∈ᴮ f)) ⊔
    ((color A B f g a)ᶜ ⊓ (pair b a ∈ᴮ g))

theorem selected_left_ext (A B f g b : bSet β) : B_ext (fun a => selected A B f g a b) :=
  B_ext_sup (h₁ := B_ext_inf (color_ext A B f g) B_ext_pair_mem_left)
    (h₂ := B_ext_inf (B_ext_neg (h := color_ext A B f g)) B_ext_pair_mem_right)

theorem selected_right_ext (A B f g a : bSet β) : B_ext (selected A B f g a) :=
  B_ext_sup (h₁ := B_ext_inf B_ext_const B_ext_pair_mem_right)
    (h₂ := B_ext_inf B_ext_const B_ext_pair_mem_left)

theorem selected_cases {A B f g a b : bSet β} {Γ r : β}
    (h : Γ ≤ selected A B f g a b)
    (hleft : ∀ Δ : β, Δ ≤ Γ → Δ ≤ color A B f g a → Δ ≤ pair a b ∈ᴮ f → Δ ≤ r)
    (hright : ∀ Δ : β, Δ ≤ Γ → Δ ≤ (color A B f g a)ᶜ → Δ ≤ pair b a ∈ᴮ g → Δ ≤ r) :
    Γ ≤ r := by
  apply (le_inf le_rfl h).trans
  apply bv_or_elim_right
  · exact hleft _ inf_le_left (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right)
  · exact hright _ inf_le_left (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right)

theorem selected_unique {A B f g a b c : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) (hg : Γ ≤ is_injective_function B A g)
    (hb : Γ ≤ selected A B f g a b) (hc : Γ ≤ selected A B f g a c) : Γ ≤ b =ᴮ c := by
  apply selected_cases hb
  · intro Δ hΔ hcol hfb
    apply selected_cases (hΔ.trans hc)
    · intro Θ hΘ _ hfc
      exact eq_of_is_function_of_eq ((hΘ.trans hΔ).trans hf) bv_refl (hΘ.trans hfb) hfc
    · intro Θ hΘ hn _
      exact (bv_absurd _ (hΘ.trans hcol) hn).trans bot_le
  · intro Δ hΔ hn hgb
    apply selected_cases (hΔ.trans hc)
    · intro Θ hΘ hcol _
      exact (bv_absurd _ hcol (hΘ.trans hn)).trans bot_le
    · intro Θ hΘ _ hgc
      exact eq_of_is_inj_of_eq ((hΘ.trans hΔ).trans (hg.trans inf_le_right)) bv_refl
        (hΘ.trans hgb) hgc

theorem selected_injective {A B f g a c b : bSet β} {Γ : β}
    (hf : Γ ≤ is_injective_function A B f) (hg : Γ ≤ is_function B A g)
    (ha : Γ ≤ selected A B f g a b) (hc : Γ ≤ selected A B f g c b) : Γ ≤ a =ᴮ c := by
  apply selected_cases ha
  · intro Δ hΔ hca hfa
    apply selected_cases (hΔ.trans hc)
    · intro Θ hΘ _ hfc
      exact eq_of_is_inj_of_eq ((hΘ.trans hΔ).trans (hf.trans inf_le_right)) bv_refl
        (hΘ.trans hfa) hfc
    · intro Θ hΘ hnc hgc
      have hcc := color_forward ((hΘ.trans hΔ).trans (hf.trans inf_le_left))
        ((hΘ.trans hΔ).trans hg) (hΘ.trans hca) (hΘ.trans hfa) hgc
      exact (bv_absurd _ hcc hnc).trans bot_le
  · intro Δ hΔ hna hga
    apply selected_cases (hΔ.trans hc)
    · intro Θ hΘ hcc hfc
      have hca := color_forward ((hΘ.trans hΔ).trans (hf.trans inf_le_left))
        ((hΘ.trans hΔ).trans hg) hcc hfc (hΘ.trans hga)
      exact (bv_absurd _ hca (hΘ.trans hna)).trans bot_le
    · intro Θ hΘ _ hgc
      exact eq_of_is_function_of_eq ((hΘ.trans hΔ).trans hg) bv_refl (hΘ.trans hga) hgc

theorem boolean_cases {p Γ r : β}
    (hpos : Γ ⊓ p ≤ r) (hneg : Γ ⊓ pᶜ ≤ r) : Γ ≤ r := by
  calc
    Γ = Γ ⊓ (p ⊔ pᶜ) := by simp
    _ = (Γ ⊓ p) ⊔ (Γ ⊓ pᶜ) := inf_sup_left _ _ _
    _ ≤ r := sup_le hpos hneg

theorem selected_total {A B f g a : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) (ha : Γ ≤ a ∈ᴮ A) :
    Γ ≤ ⨆ b : bSet β, (b ∈ᴮ B) ⊓ selected A B f g a b := by
  apply boolean_cases (p := color A B f g a)
  · let b := function_eval (Γ := Γ ⊓ color A B f g a)
      (inf_le_left.trans hf) a (inf_le_left.trans ha)
    apply le_iSup_of_le b
    exact le_inf function_eval_mem_codomain
      ((le_inf inf_le_right function_eval_pair_mem).trans le_sup_left)
  · obtain ⟨b, hb⟩ := exists_convert
      (range_of_not_color (inf_le_left.trans ha) inf_le_right)
      (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)
    apply le_iSup_of_le b
    exact le_inf (hb.trans inf_le_left)
      ((le_inf inf_le_right (hb.trans inf_le_right)).trans le_sup_right)

theorem selected_surjective {A B f g b : bSet β} {Γ : β}
    (hg : Γ ≤ is_injective_function B A g) (hb : Γ ≤ b ∈ᴮ B) :
    Γ ≤ ⨆ a : bSet β, (a ∈ᴮ A) ⊓ selected A B f g a b := by
  let a := function_eval (hg.trans inf_le_left) b hb
  have ha : Γ ≤ a ∈ᴮ A := function_eval_mem_codomain
  have hba : Γ ≤ pair b a ∈ᴮ g := function_eval_pair_mem
  apply boolean_cases (p := color A B f g a)
  · obtain ⟨c, hc⟩ := exists_convert
      (color_reverse (inf_le_left.trans hg) (inf_le_left.trans hba) inf_le_right)
      (B_ext_inf (color_ext A B f g) B_ext_pair_mem_left)
    apply le_iSup_of_le c
    exact le_inf ((hc.trans inf_le_left).trans (color_le_mem A B f g c))
      (hc.trans le_sup_left)
  · apply le_iSup_of_le a
    exact le_inf (inf_le_left.trans ha)
      ((le_inf inf_le_right (inf_le_left.trans hba)).trans le_sup_right)

noncomputable def bijection (A B f g : bSet β) : bSet β :=
  BooleanRelations.graph A B (selected A B f g)

theorem pair_mem_bijection (A B f g a b : bSet β) :
    pair a b ∈ᴮ bijection A B f g =
      ((a ∈ᴮ A) ⊓ (b ∈ᴮ B)) ⊓ selected A B f g a b :=
  BooleanRelations.pair_mem_graph A B _ (selected_left_ext A B f g)
    (selected_right_ext A B f g) a b

theorem bijection_is_func {A B f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) (hg : Γ ≤ is_injective_function B A g) :
    Γ ≤ is_func (bijection A B f g) := by
  apply le_iInf; intro a
  apply le_iInf; intro c
  apply le_iInf; intro b
  apply le_iInf; intro d
  rw [← deduction, ← deduction, pair_mem_bijection, pair_mem_bijection]
  apply selected_unique (a := a) (b := b) (c := d)
    ((inf_le_left.trans inf_le_left).trans hf)
    ((inf_le_left.trans inf_le_left).trans hg)
    (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  exact bv_rw' inf_le_right (ϕ := fun x => selected A B f g x d)
    (h_congr := selected_left_ext A B f g d)
    (H_new := inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem bijection_is_total {A B f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) : Γ ≤ is_total A B (bijection A B f g) := by
  apply le_iInf; intro a
  rw [← deduction]
  have ht := selected_total (g := g) (inf_le_left.trans hf)
    (show Γ ⊓ (a ∈ᴮ A) ≤ a ∈ᴮ A from inf_le_right)
  apply (le_inf le_rfl ht).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro b
  apply le_iSup_of_le b
  rw [pair_mem_bijection]
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right))

theorem bijection_is_function {A B f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_function A B f) (hg : Γ ≤ is_injective_function B A g) :
    Γ ≤ is_function A B (bijection A B f g) :=
  le_inf (le_inf (bijection_is_func hf hg) (bijection_is_total hf))
    (le_top.trans (BooleanRelations.graph_subset_prod A B _))

theorem bijection_is_inj {A B f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_injective_function A B f) (hg : Γ ≤ is_function B A g) :
    Γ ≤ is_inj (bijection A B f g) := by
  apply le_iInf; intro a
  apply le_iInf; intro c
  apply le_iInf; intro b
  apply le_iInf; intro d
  rw [← deduction, pair_mem_bijection, pair_mem_bijection]
  apply selected_injective (inf_le_left.trans hf) (inf_le_left.trans hg)
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  exact bv_rw' (inf_le_right.trans inf_le_right)
    (h_congr := selected_right_ext A B f g c)
    (H_new := inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))

theorem bijection_is_surj {A B f g : bSet β} {Γ : β}
    (hg : Γ ≤ is_injective_function B A g) : Γ ≤ is_surj A B (bijection A B f g) := by
  apply le_iInf; intro b
  rw [← deduction]
  have ht := selected_surjective (f := f) (inf_le_left.trans hg)
    (show Γ ⊓ (b ∈ᴮ B) ≤ b ∈ᴮ B from inf_le_right)
  apply (le_inf le_rfl ht).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro a
  apply le_iSup_of_le a
  rw [pair_mem_bijection]
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right))

theorem bijection_spec {A B f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_injective_function A B f) (hg : Γ ≤ is_injective_function B A g) :
    Γ ≤ is_injective_function A B (bijection A B f g) ⊓
      is_surj A B (bijection A B f g) :=
  le_inf (le_inf (bijection_is_function (hf.trans inf_le_left) hg)
    (bijection_is_inj hf (hg.trans inf_le_left))) (bijection_is_surj hg)

/-- Actual injections in both directions yield a genuine internal bijection. -/
theorem exists_bijection {A B : bSet β} {Γ : β}
    (hAB : Γ ≤ injects_into A B) (hBA : Γ ≤ injects_into B A) :
    Γ ≤ ⨆ h : bSet β, is_injective_function A B h ⊓ is_surj A B h := by
  have hAB' := injection_into_of_injects_into hAB
  have hBA' := injection_into_of_injects_into hBA
  apply (le_inf le_rfl hAB').trans
  unfold injection_into
  rw [inf_iSup_eq]
  apply iSup_le; intro f
  apply (le_inf le_rfl (inf_le_left.trans hBA')).trans
  rw [injection_into, inf_iSup_eq]
  apply iSup_le; intro g
  exact le_iSup_of_le (bijection A B f g)
    (bijection_spec (inf_le_left.trans inf_le_right) inf_le_right)

end Scotts.Forcing.SchroederBernstein
end Mod_Scotts_Forcing_SchroederBernstein

section Mod_Scotts_Forcing_InternalRealUncountability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Cantor diagonalization in the actual Boolean universe. An internal
injection of all reals into checked ground omega-one already implies that
this checked ordinal remains the first uncountable ordinal. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalRealUncountability

open Scotts.Cohen

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def diagonal (e : ULift ℕ → bSet β) : bSet β :=
  realName (fun n => (nameBits (e (ULift.up n)) n)ᶜ)

theorem diagonal_ne_entry (e : ULift ℕ → bSet β) (n : ULift ℕ) :
    diagonal e =ᴮ e n ≤ ⊥ := by
  let q := diagonal e =ᴮ e n
  let p := nameBits (e n) n.down
  have hd : nameBits (diagonal e) n.down = pᶜ := nameBits_realName _ _
  have h₁ : q ⊓ pᶜ ≤ p := by
    rw [← hd]
    exact mem_congr bv_refl inf_le_left inf_le_right
  have h₂ : q ⊓ p ≤ pᶜ := by
    rw [← hd]
    exact mem_congr bv_refl (bv_symm inf_le_left) inf_le_right
  calc
    q = (q ⊓ p) ⊔ (q ⊓ pᶜ) := sup_inf_inf_compl.symm
    _ ≤ ⊥ := sup_le (bv_absurd p inf_le_right h₂) (bv_absurd p h₁ inf_le_right)

theorem no_countable_real_family (e : ULift ℕ → bSet β) {Γ : β}
    (he : Γ ≤ bv_powerset omega =ᴮ familyName e) : Γ ≤ ⊥ := by
  have hm : Γ ≤ diagonal e ∈ᴮ familyName e := subst_congr_mem_right' he
    (le_top.trans (realName_mem_powerset_omega _))
  rw [mem_familyName] at hm
  exact hm.trans (iSup_le (diagonal_ne_entry e))

theorem reals_not_injects_omega : injects_into (bv_powerset (omega : bSet β)) omega ≤ ⊥ := by
  obtain ⟨e, he⟩ := Enumeration.exists_familyName_of_injects_into PSet.omega
    (bv_powerset (omega : bSet β)) (realName (fun _ => ⊥)) le_rfl
    (le_top.trans (realName_mem_powerset_omega _))
  exact no_countable_real_family e he

/-- The conclusion is local, at the same condition as the internal real bound.
No chain condition, native CH, or native size bound on the Boolean algebra is used. -/
theorem omegaOneValue_of_real_bound {Γ : β}
    (hreal : Γ ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    Γ ≤ CardinalityPredicates.omegaOneValue (check (PSet.card_ex (Cardinal.aleph 1))) := by
  refine le_inf (Ord_card_ex (Cardinal.aleph 1)) (le_inf ?_ ?_)
  · rw [← imp_bot, ← deduction]
    exact (injects_into_trans (inf_le_left.trans hreal) inf_le_right).trans reals_not_injects_omega
  · apply le_iInf; intro x; rw [← deduction]
    exact injects_into_omega_of_mem_aleph_one_check inf_le_right

theorem omegaOneFormula_of_real_bound {Γ : β}
    (hreal : Γ ≤ injects_into (bv_powerset omega)
      (check (PSet.card_ex (Cardinal.aleph 1)))) :
    Γ ≤ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (check (PSet.card_ex (Cardinal.aleph 1))) .nil)
      (Erdos501.FOL.tr Scotts.FOL.SetCardinality.omegaOneFormula) .nil := by
  rw [CardinalityPredicates.omegaOneFormula_realize]
  exact omegaOneValue_of_real_bound hreal

end Scotts.Forcing.InternalRealUncountability
end Mod_Scotts_Forcing_InternalRealUncountability

section Mod_Scotts_Forcing_ArithmeticCheckSets
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Checked ground sets and local finite assignments, in genuine Boolean semantics. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticCheckSets

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def name (a : ZFSet.{0}) : bSet β := check a.out

noncomputable def truth (p : Prop) : β := by
  classical
  exact if p then ⊤ else ⊥

@[simp] theorem truth_true : truth (β := β) True = ⊤ := by simp [truth]
@[simp] theorem truth_false : truth (β := β) False = ⊥ := by simp [truth]

theorem truth_iff {p q : Prop} (h : p ↔ q) : truth (β := β) p = truth q := by rw [h]

theorem name_eq (a b : ZFSet.{0}) : (name a : bSet β) =ᴮ name b = truth (a = b) := by
  classical
  by_cases h : a = b
  · subst b
    simp only [truth, ↓reduceIte]
    exact top_le_iff.mp bv_refl
  · simp only [truth, if_neg h]
    apply check_bv_eq_bot_of_not_equiv
    intro he
    exact h ((ZFSet.mk_out a).symm.trans ((ZFSet.sound he).trans (ZFSet.mk_out b)))

theorem name_mem (a b : ZFSet.{0}) : (name a : bSet β) ∈ᴮ name b = truth (a ∈ b) := by
  classical
  have he : a.out ∈ b.out ↔ a ∈ b := by
    change ZFSet.mk a.out ∈ ZFSet.mk b.out ↔ _
    rw [ZFSet.mk_out, ZFSet.mk_out]
  by_cases h : a ∈ b
  · exact (check_mem_iff.mp (he.mpr h)).trans (by simp [truth, h])
  · exact (not_check_mem_iff.mp (mt he.mp h)).trans (by simp [truth, h])

theorem name_mem_of_mem {a D : ZFSet.{0}} (h : a ∈ D) : (⊤ : β) ≤ name a ∈ᴮ name D := by
  rw [name_mem]
  simp [truth, h]

theorem name_pair (a b : ZFSet.{0}) :
    (⊤ : β) ≤ pair (name a) (name b) =ᴮ name (ZFSet.pair a b) := by
  apply bv_trans (bv_symm check_pset_pair)
  apply check_bv_eq
  apply ZFSet.exact
  rw [PSet.pSet_pair_sound, ZFSet.mk_out, ZFSet.mk_out, ZFSet.mk_out]

theorem name_mem_reflect {a D : ZFSet.{0}} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ name a ∈ᴮ name D) : a ∈ D := by
  classical
  by_contra hn
  rw [name_mem, truth, if_neg hn] at h
  exact (not_lt_of_ge h) hΓ

theorem name_eq_reflect {a b : ZFSet.{0}} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ name a =ᴮ name b) : a = b := by
  classical
  by_contra hn
  rw [name_eq, truth, if_neg hn] at h
  exact (not_lt_of_ge h) hΓ

theorem exists_local_name (D : ZFSet.{0}) (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ x ∈ᴮ name D) :
    ∃ (a : D) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ name a.val := by
  obtain ⟨i, Δ, hΔ, hΔΓ, hi⟩ := eq_check_of_mem_check hΓ hx
  let a := ZFSet.mk (D.out.Func i)
  have ha : a ∈ D := by
    rw [← ZFSet.mk_out D]
    exact ⟨i, PSet.Equiv.refl _⟩
  refine ⟨⟨a, ha⟩, Δ, hΔ, hΔΓ, bv_trans hi ?_⟩
  exact check_bv_eq (ZFSet.exact (ZFSet.mk_out a).symm)

theorem exists_local_tuple (D : ZFSet.{0}) :
    ∀ {n : ℕ} (v : Fin n → bSet β) {Γ : β}, ⊥ < Γ →
      (∀ i, Γ ≤ v i ∈ᴮ name D) →
      ∃ (w : Fin n → D) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ ∀ i, Δ ≤ v i =ᴮ name (w i).val
  | 0, _, Γ, hΓ, _ => ⟨Fin.elim0, Γ, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, v, Γ, hΓ, hv => by
    obtain ⟨a, Θ, hΘ, hΘΓ, ha⟩ := exists_local_name D (v 0) hΓ (hv 0)
    obtain ⟨w, Δ, hΔ, hΔΘ, hw⟩ := exists_local_tuple D (v ∘ Fin.succ) hΘ
      (fun i => hΘΓ.trans (hv i.succ))
    refine ⟨Fin.cons a w, Δ, hΔ, hΔΘ.trans hΘΓ, ?_⟩
    intro i
    exact Fin.cases (hΔΘ.trans ha) hw i

/-- A bounded universal over a check set can be evaluated on actual ground members.
Extensionality, proved for the predicate in each application, controls mixed names. -/
theorem bounded_forall_name (D : ZFSet.{0}) (p : bSet β → β) (hp : B_ext p) :
    (⨅ x : bSet β, imp (x ∈ᴮ name D) (p x)) = ⨅ a : D, p (name a.val) := by
  apply le_antisymm
  · apply le_iInf; intro a
    exact (le_inf (iInf_le _ (name a.val)) (le_top.trans (name_mem_of_mem a.property))).trans
      bv_imp_elim
  · apply le_iInf; intro x; rw [← deduction]
    apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hΓle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name D x hΓ (hΓle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, bv_rw' ha (h_congr := hp)
      (H_new := hΔΓ.trans (hΓle.trans (inf_le_left.trans (iInf_le _ a))))⟩

theorem bounded_exists_name (D : ZFSet.{0}) (p : bSet β → β) (hp : B_ext p) :
    (⨆ x : bSet β, (x ∈ᴮ name D) ⊓ p x) = ⨆ a : D, p (name a.val) := by
  apply le_antisymm
  · apply iSup_le; intro x
    apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hΓle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name D x hΓ (hΓle.trans inf_le_left)
    exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le a
      (bv_rw' (bv_symm ha) (h_congr := hp) (H_new := hΔΓ.trans (hΓle.trans inf_le_right)))⟩
  · apply iSup_le; intro a
    exact le_iSup_of_le (name a.val) (le_inf (le_top.trans (name_mem_of_mem a.property)) le_rfl)

theorem truth_imp (p q : Prop) : truth (β := β) (p → q) = imp (truth p) (truth q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truth, hp, hq, imp]

theorem truth_and (p q : Prop) : truth (β := β) (p ∧ q) = truth p ⊓ truth q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truth, hp, hq]

theorem truth_or (p q : Prop) : truth (β := β) (p ∨ q) = truth p ⊔ truth q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truth, hp, hq]

theorem truth_not (p : Prop) : truth (β := β) (¬p) = (truth p)ᶜ := by
  classical
  by_cases hp : p <;> simp [truth, hp]

theorem truth_exists {ι : Sort*} (p : ι → Prop) : truth (β := β) (∃ i, p i) = ⨆ i, truth (p i) := by
  classical
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have he : (∃ i, p i) := ⟨i, hi⟩
    rw [truth, if_pos he]
    apply le_antisymm _ le_top
    exact le_iSup_of_le i (by simp [truth, hi])
  · simp only [truth, if_neg h]
    apply le_antisymm bot_le
    apply iSup_le; intro i
    exact le_of_eq (if_neg (fun hi => h ⟨i, hi⟩))

theorem restricted_extensional {P : bSet β → β} (hP : B_ext P) {Γ : β} {x y : bSet β}
    (h : Γ ≤ x =ᴮ y) : Γ ⊓ P x = Γ ⊓ P y := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans (hP x y))
  · exact le_inf inf_le_left ((le_inf (bv_symm (inf_le_left.trans h)) inf_le_right).trans (hP y x))

theorem extensional_top {P : bSet β → β} (hP : B_ext P) {x y : bSet β}
    (h : (⊤ : β) ≤ x =ᴮ y) : P x = P y := by
  simpa only [top_inf_eq] using restricted_extensional hP h

theorem biimp_of_restricted {Γ a b : β} (h : Γ ⊓ a = Γ ⊓ b) : Γ ≤ _root_.biimp a b := by
  apply le_inf
  · rw [← deduction]
    exact h.le.trans inf_le_right
  · rw [← deduction]
    exact h.ge.trans inf_le_right

theorem truth_forall {ι : Sort*} (p : ι → Prop) : truth (β := β) (∀ i, p i) = ⨅ i, truth (p i) := by
  classical
  by_cases h : ∀ i, p i
  · simp [truth, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [truth, if_neg h]
    apply le_antisymm bot_le
    exact (iInf_le _ i).trans (by simp [truth, hi])

end Scotts.Forcing.ArithmeticCheckSets
end Mod_Scotts_Forcing_ArithmeticCheckSets


