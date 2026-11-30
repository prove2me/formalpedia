-- Prove2me | Definitions.hex_6c.hex_b2.Def_definable_saturated_scotts_23
-- name    : definable_saturated_scotts_23
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:41:32.165541+00:00
-- url     : https://prove2.me/theorems/6cb2d0ed-caab-5952-9d85-befb43cff73c
-- title:
--   Definable saturated arithmetic: forcing and category library (part 23)
-- statement:
--   Part 23 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.RelativeInvariantDefinition, Scotts.FOL.ScottStatement, Scotts.Arithmetic.PowerTwoPositions, Scotts.Forcing.InternalUltrafilter, Scotts.Forcing.ArithmeticCertificateValues, Scotts.Forcing.RelativeDefinitionTruth, Scotts.Cohen.CoordinateIntertwiners, Scotts.Cohen.LocalEmbeddingConjugacy, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_a2.hex_a8.Def_definable_saturated_scotts_22
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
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
import Mathlib.Tactic.FinCases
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

section Mod_Scotts_Forcing_RelativeInvariantDefinition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Actual first-order definability from the restricted generic filter. The
target may have arbitrary rank and need only be invariant under the pointwise
fixer of the specified ground Boolean family. Finite ground parameters and the
given restricted-filter name are the only parameters in the final pure formula. -/

namespace Scotts.Forcing.RelativeInvariantDefinition

open Fol bSet Lattice Erdos501.FOL GroundStructure EvaluationCertificates InvariantDefinitionFormula
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def definitionValue (S : Set β) (R c y : bSet β) : β :=
  ⨆ H : bSet β, genericPresentationValue H ⊓
    (factorAgreementValue S R H ⊓ (generatesValue H ⊓ evaluatesValue H c y))

theorem definitionValue_eq (S : Set β) (R x : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x)
    (y : bSet β) : definitionValue S R (check (nameCode x)) y = y =ᴮ x := by
  apply le_antisymm
  · apply iSup_le
    intro H
    let p := genericPresentationValue H ⊓
      (factorAgreementValue S R H ⊓ (generatesValue H ⊓ evaluatesValue H (check (nameCode x)) y))
    obtain ⟨K, hK, hfix, hHK⟩ := exists_global_generic_agreeing S R H hR p
      inf_le_left (inf_le_right.trans inf_le_left)
    have hgen : p ≤ generatesValue K :=
      (le_inf hHK (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
        (generates_ext_filter H K)
    have heval : p ≤ evaluatesValue K (check (nameCode x)) y :=
      (le_inf hHK (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
        (evaluates_ext_filter (check (nameCode x)) y H K)
    rw [evaluates_check_value K y (nameCode x) hK.1] at heval
    exact bv_trans heval (relative_invariant_evaluation_of_internal_generation S x hx K hK hfix p hgen)
  · apply le_iSup_of_le (genericFilterName (β := β))
    apply le_inf (le_top.trans GenericPresentationFormula.genericFilterName_value)
    apply le_inf (le_top.trans (canonical_factorAgreement S R hR))
    apply le_inf (le_top.trans genericFilterName_generates)
    rw [evaluates_generic_nameCode]

/-- Context: candidate presentation, restricted generic, ground carrier of the factor. -/
def agreementFormula : bounded_formula language 3 :=
  embedPureFormula (tr (allIn (varT 0) (fun b =>
    iffF (memF (varT b) (varT 2)) (memF (varT b) (varT 1))) 3))

/-- Context: candidate, restricted generic, code, Boolean carrier, meet table,
complement table, cover table, factor carrier. -/
def relativeFormula : bounded_formula language 8 :=
  bd_ex (bd_and (NativeRenaming.formula genericFormula ![7, 6, 5, 4, 0])
    (bd_and (NativeRenaming.formula agreementFormula ![0, 2, 8])
      (bd_and (NativeRenaming.formula generationFormula ![0])
        (NativeRenaming.formula evaluationFormula ![1, 3, 0]))))

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem agreementFormula_realize (S : Set β) (R H : bSet β) :
    realize agreementFormula (.cons H (.cons R (.cons (check (GenericPresentationFormula.coverCode S)) .nil))) =
      factorAgreementValue S R H := by
  unfold realize agreementFormula
  erw [embedPureFormula_realize]
  simp only [allIn, allF, impF, iffF, memF, varT,
    tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall]
  simp only [← material_biimp]
  change (⨅ b : bSet β, imp (b ∈ᴮ check (GenericPresentationFormula.coverCode S))
    (_root_.biimp (b ∈ᴮ H) (b ∈ᴮ R))) = _
  have hb : B_ext (fun b : bSet β => _root_.biimp (b ∈ᴮ H) (b ∈ᴮ R)) :=
    B_ext_inf (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
      (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
  rw [← bounded_forall (h_congr := hb)]
  change (⨅ b : S, imp (⊤ : β)
    (_root_.biimp (check (coefficientCode b.val) ∈ᴮ H) (check (coefficientCode b.val) ∈ᴮ R))) = _
  simp only [imp, compl_top, bot_sup_eq]
  rfl

noncomputable def groundParameters (S : Set β) (x : bSet β) : DVec PSet 6 :=
  .cons (nameCode x) (.cons (coefficientCarrier β)
    (.cons (GenericPresentationFormula.meetTable β)
      (.cons (GenericPresentationFormula.complTable β)
        (.cons (GenericPresentationFormula.coverTable β)
          (.cons (GenericPresentationFormula.coverCode S) .nil)))))

theorem relativeFormula_realize (S : Set β) (R x y : bSet β) :
    realize relativeFormula (.cons y (.cons R ((groundParameters S x).map check))) =
      definitionValue S R (check (nameCode x)) y := by
  unfold realize relativeFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold definitionValue
  apply iSup_congr
  intro H
  let v := DVec.cons H (.cons y (.cons R ((groundParameters S x).map check)))
  have hg := NativeRenaming.formula_realize (S := model β) genericFormula ![7, 6, 5, 4, 0]
    v (.cons (check (GenericPresentationFormula.coverTable β))
      (.cons (check (GenericPresentationFormula.complTable β))
        (.cons (check (GenericPresentationFormula.meetTable β))
          (.cons (check (coefficientCarrier β)) (.cons H .nil))))) .nil
    (fun i => by fin_cases i <;> rfl)
  have ha := NativeRenaming.formula_realize (S := model β) agreementFormula ![0, 2, 8]
    v (.cons H (.cons R (.cons (check (GenericPresentationFormula.coverCode S)) .nil))) .nil
    (fun i => by fin_cases i <;> rfl)
  have hc := NativeRenaming.formula_realize (S := model β) generationFormula ![0]
    v (.cons H .nil) .nil (fun i => by fin_cases i; rfl)
  have he := NativeRenaming.formula_realize (S := model β) evaluationFormula ![1, 3, 0]
    v (.cons y (.cons (check (nameCode x)) (.cons H .nil))) .nil
    (fun i => by fin_cases i <;> rfl)
  have hg' := hg.trans (genericFormula_realize H _ _ _ _)
  have ha' := ha.trans (agreementFormula_realize S R H)
  have hc' := hc.trans (generationFormula_realize H)
  have he' := he.trans (evaluationFormula_realize H _ y)
  erw [boolean_realize_bounded_formula_and, hg']
  erw [boolean_realize_bounded_formula_and, ha']
  erw [boolean_realize_bounded_formula_and, hc', he']
  rfl

theorem relativeFormula_value (S : Set β) (R x : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x)
    (y : bSet β) :
    realize relativeFormula (.cons y (.cons R ((groundParameters S x).map check))) = y =ᴮ x := by
  rw [relativeFormula_realize]
  exact definitionValue_eq S R x hR hx y

theorem relative_invariant_expandedGroundRealValue (S : Set β) (R x : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ expandedGroundRealValue R x := by
  apply le_iSup_of_le 6
  apply le_iSup_of_le (groundParameters S x)
  apply le_iSup_of_le relativeFormula
  apply le_inf
  · change (⊤ : β) ≤ realize relativeFormula (.cons x (.cons R ((groundParameters S x).map check)))
    rw [relativeFormula_value S R x hR hx]
    exact bv_refl
  · apply le_iInf
    intro y
    change (⊤ : β) ≤ imp
      (realize relativeFormula (.cons y (.cons R ((groundParameters S x).map check)))) (y =ᴮ x)
    rw [relativeFormula_value S R x hR hx, ← _root_.deduction]
    exact inf_le_right

/-- The arbitrary-rank target is definable from the restricted generic and
finite ground parameters in the pure set language. -/
theorem relative_invariant_pureGroundRealValue (S : Set β) (R x : bSet β)
    (hR : ∀ b : S, check (coefficientCode b.val) ∈ᴮ R = b.val)
    (hx : ∀ σ : β ≃o β, (∀ b : S, σ b.val = b.val) → (⊤ : β) ≤ mapName σ x =ᴮ x) :
    (⊤ : β) ≤ pureGroundRealValue R x := by
  rw [← expandedGroundReal_eq_pure]
  exact relative_invariant_expandedGroundRealValue S R x hR hx

end Scotts.Forcing.RelativeInvariantDefinition
end Mod_Scotts_Forcing_RelativeInvariantDefinition

section Mod_Scotts_FOL_ScottStatement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual first-order Scott target

The presentation is the ordered tuple of the domain, two constants, and two
operation graphs. Domains are arbitrary sets. Uniqueness means isomorphism,
and the nondefinability clause concerns exactly these saturated presentations.

This file supplies syntax and its standard-universe interpretation. It does
not assert that a Boolean universe forces the sentence.
-/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.FOL.ScottStatement

open Scotts.Arithmetic Scotts.Arithmetic.SetCodes Scotts.Arithmetic.Isomorphisms
open Scotts.FOL.Composition OrdinalDefinitions OrdinalDefinitionEquivalence
open Scotts.SetTheory Scotts.ModelTheory

attribute [local instance] Code.decodedStructure

def fields (c : Code.{0}) : Fin 5 → ZFSet.{0} :=
  ![c.domain, c.zero, c.one, c.add, c.mul]

def packed (c : Code.{0}) : ZFSet.{0} :=
  ZFSet.pair c.domain (ZFSet.pair c.zero (ZFSet.pair c.one (ZFSet.pair c.add c.mul)))

def Candidate (c : Code.{0}) : Prop :=
  Nonempty (ℕ ↪ₑ[language] c.domain) ∧ CountablySaturated language c.domain ∧
    Cardinal.mk c.domain = Cardinal.aleph 1

def SemanticStatement : Prop :=
  (∃ c : Code.{0}, Candidate c) ∧
    (∀ c d : Code.{0}, Candidate c → Candidate d → Nonempty (c.domain ≃[language] d.domain)) ∧
    (∀ c : Code.{0}, Candidate c → ¬ ExternallyOrdinalDefinable (packed c))

theorem candidate_realize_iff (c : Code.{0}) :
    saturatedAlephOneFormula.Realize default (fields c) ↔ Candidate c :=
  saturatedAlephOneFormula_iff c

theorem fields_eta (v : Fin 5 → ZFSet.{0}) : ![v 0, v 1, v 2, v 3, v 4] = v := by
  funext i
  fin_cases i <;> rfl

theorem candidate_valid {v : Fin 5 → ZFSet.{0}}
    (h : saturatedAlephOneFormula.Realize default v) :
    Valid (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have hv := ((BoundedFormula.realize_inf.mp h).1)
  have hvalid := (BoundedFormula.realize_inf.mp hv).1
  rw [← fields_eta v] at hvalid
  exact (validFormula_realize_iff _ _ _ _ _).mp hvalid

def codeOfCandidate {v : Fin 5 → ZFSet.{0}}
    (h : saturatedAlephOneFormula.Realize default v) : Code.{0} :=
  ⟨v 0, v 1, v 2, v 3, v 4, candidate_valid h⟩

theorem codeOfCandidate_fields {v : Fin 5 → ZFSet.{0}}
    (h : saturatedAlephOneFormula.Realize default v) : fields (codeOfCandidate h) = v :=
  fields_eta v

theorem sentence_realize_env (φ : L.Sentence) (e : Empty → ZFSet.{0}) :
    (ZFSet.{0} ⊨ φ) ↔ Formula.Realize φ e := by
  unfold Sentence.Realize
  exact Iff.of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

theorem existsSentence_realize_iff :
    (ZFSet.{0} ⊨ existsSentence) ↔ ∃ c : Code.{0}, Candidate c := by
  rw [sentence_realize_env existsSentence (default : Empty → ZFSet.{0}),
    existsSentence, BoundedFormula.realize_exs]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨codeOfCandidate hv, (candidate_realize_iff _).mp ?_⟩
    rwa [codeOfCandidate_fields]
  · rintro ⟨c, hc⟩
    exact ⟨fields c, (candidate_realize_iff c).mpr hc⟩

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl

theorem noODFormula_realize_iff (c : Code.{0}) :
    noODFormula.Realize default (fields c) ↔
      Candidate c → ¬ ExternallyOrdinalDefinable (packed c) := by
  rw [noODFormula, BoundedFormula.realize_imp, candidate_realize_iff,
    BoundedFormula.realize_not, predicateF_realize_env]
  have hv : (fun i : Fin 1 => (![presentationT] i 5).realize
      (Sum.elim (default : Empty → ZFSet.{0}) (fields c))) = ![packed c] := by
    funext i
    fin_cases i
    rfl
  rw [hv, definitionFormula_iff_externalOD]

theorem noODSentence_realize_iff :
    (ZFSet.{0} ⊨ noODSentence) ↔
      ∀ c : Code.{0}, Candidate c → ¬ ExternallyOrdinalDefinable (packed c) := by
  rw [sentence_realize_env noODSentence (default : Empty → ZFSet.{0}),
    noODSentence, BoundedFormula.realize_alls]
  constructor
  · intro h c
    exact (noODFormula_realize_iff c).mp (h (fields c))
  · intro h v
    apply BoundedFormula.realize_imp.mpr
    intro hv
    have hformula := (noODFormula_realize_iff _).mpr (h (codeOfCandidate hv))
    rw [codeOfCandidate_fields] at hformula
    exact (BoundedFormula.realize_imp.mp hformula) hv

def firstFields (v : Fin 10 → ZFSet.{0}) : Fin 5 → ZFSet.{0} :=
  fun i => v ⟨i.val, by omega⟩

def lastFields (v : Fin 10 → ZFSet.{0}) : Fin 5 → ZFSet.{0} :=
  fun i => v ⟨5 + i.val, by omega⟩

def bothFields (c d : Code.{0}) : Fin 10 → ZFSet.{0} :=
  ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul]

theorem first_bothFields (c d : Code.{0}) : firstFields (bothFields c d) = fields c := by
  funext i; fin_cases i <;> rfl

theorem last_bothFields (c d : Code.{0}) : lastFields (bothFields c d) = fields d := by
  funext i; fin_cases i <;> rfl

theorem both_codeOfCandidate {v : Fin 10 → ZFSet.{0}}
    (hc : saturatedAlephOneFormula.Realize default (firstFields v))
    (hd : saturatedAlephOneFormula.Realize default (lastFields v)) :
    bothFields (codeOfCandidate hc) (codeOfCandidate hd) = v := by
  funext i; fin_cases i <;> rfl

theorem uniquenessFormula_realize (v : Fin 10 → ZFSet.{0}) :
    uniquenessFormula.Realize default v ↔
      saturatedAlephOneFormula.Realize default (firstFields v) →
      saturatedAlephOneFormula.Realize default (lastFields v) →
      isomorphicFormula.Realize default v := by
  simp only [uniquenessFormula, andF, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, predicateF_realize_env]
  have hfirst : (fun i : Fin 5 =>
      (![varT 0, varT 1, varT 2, varT 3, varT 4] i 10).realize
        (Sum.elim (default : Empty → ZFSet.{0}) v)) = firstFields v := by
    funext i; fin_cases i <;> rfl
  have hlast : (fun i : Fin 5 =>
      (![varT 5, varT 6, varT 7, varT 8, varT 9] i 10).realize
        (Sum.elim (default : Empty → ZFSet.{0}) v)) = lastFields v := by
    funext i; fin_cases i <;> rfl
  rw [hfirst, hlast]
  exact and_imp

theorem uniquenessSentence_realize_iff :
    (ZFSet.{0} ⊨ uniquenessSentence) ↔
      ∀ c d : Code.{0}, Candidate c → Candidate d → Nonempty (c.domain ≃[language] d.domain) := by
  rw [sentence_realize_env uniquenessSentence (default : Empty → ZFSet.{0}),
    uniquenessSentence, BoundedFormula.realize_alls]
  constructor
  · intro h c d hc hd
    apply (isomorphicFormula_iff c d).mp
    apply (uniquenessFormula_realize (bothFields c d)).mp (h _) <;>
      first | rw [first_bothFields]; exact (candidate_realize_iff c).mpr hc
            | rw [last_bothFields]; exact (candidate_realize_iff d).mpr hd
  · intro h v
    apply (uniquenessFormula_realize v).mpr
    intro hc hd
    have hcc := (candidate_realize_iff _).mp (codeOfCandidate_fields hc ▸ hc)
    have hcd := (candidate_realize_iff _).mp (codeOfCandidate_fields hd ▸ hd)
    have hi := (isomorphicFormula_iff (codeOfCandidate hc) (codeOfCandidate hd)).mpr
      (h _ _ hcc hcd)
    change isomorphicFormula.Realize default (bothFields (codeOfCandidate hc) (codeOfCandidate hd)) at hi
    rwa [both_codeOfCandidate hc hd] at hi

theorem scottSentence_realize_iff : (ZFSet.{0} ⊨ scottSentence) ↔ SemanticStatement := by
  change (ZFSet.{0} ⊨ existsSentence ⊓ (uniquenessSentence ⊓ noODSentence)) ↔ _
  simp only [Sentence.realize_inf, existsSentence_realize_iff, uniquenessSentence_realize_iff,
    noODSentence_realize_iff, SemanticStatement]

/-- The standard-model semantics of the existence clause follows from CH. -/
theorem existsSentence_of_CH (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ZFSet.{0} ⊨ existsSentence := by
  obtain ⟨c, hc⟩ := exists_saturatedAlephOneFormula hCH
  exact existsSentence_realize_iff.mpr ⟨c, (candidate_realize_iff c).mp hc⟩

/-- Standard-model semantics of uniqueness uses the proved back-and-forth theorem. -/
theorem uniquenessSentence_true : ZFSet.{0} ⊨ uniquenessSentence := by
  apply uniquenessSentence_realize_iff.mpr
  intro c d hc hd
  exact (isomorphicFormula_iff c d).mp (saturatedAlephOneFormula_unique c d
    ((candidate_realize_iff c).mpr hc) ((candidate_realize_iff d).mpr hd))

end Scotts.FOL.ScottStatement
end Mod_Scotts_FOL_ScottStatement

section Mod_Scotts_Arithmetic_PowerTwoPositions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The definable power-of-two position sort, without adding exponentiation
to the arithmetic language. All predicates below are actual arithmetic formulas. -/

open FirstOrder FirstOrder.Language Scotts.ModelTheory

namespace Scotts.Arithmetic.PowerTwoPositions

open NoCoinitialSequence UniformDigits SyntaxTrees Scotts.FOL.Composition

noncomputable section

def avariable {n : ℕ} (i : Fin n) : language.Term (Empty ⊕ Fin n) := .var (.inr i)
def zero {n : ℕ} : language.Term (Empty ⊕ Fin n) := .func (.inl .zero) Fin.elim0
def one {n : ℕ} : language.Term (Empty ⊕ Fin n) := .func (.inl .one) Fin.elim0
def add {n : ℕ} (t s : language.Term (Empty ⊕ Fin n)) : language.Term (Empty ⊕ Fin n) := Term.func (.inl .add) ![t, s]
def mul {n : ℕ} (t s : language.Term (Empty ⊕ Fin n)) : language.Term (Empty ⊕ Fin n) := Term.func (.inr .mul) ![t, s]

def oddBounded {n : ℕ} (i : Fin n) : language.BoundedFormula Empty n :=
  ((avariable i.castSucc).bdEqual
    (add (add (avariable (Fin.last n)) (avariable (Fin.last n))) one)).ex

def dividesBounded {n : ℕ} (i j : Fin n) : language.BoundedFormula Empty n :=
  ((avariable j.castSucc).bdEqual (mul (avariable i.castSucc) (avariable (Fin.last n)))).ex

def powerTwoBounded : language.BoundedFormula Empty 1 :=
  ((avariable 0).bdEqual zero).not ⊓
    (((oddBounded (1 : Fin 2)) ⊓ dividesBounded 1 0).imp ((avariable 1).bdEqual one)).all

/-- Nonzero, and every odd divisor is one. -/
def powerTwoFormula : language.Formula Unit :=
  (freeFormula powerTwoBounded).relabel (fun _ => ())

def IsPowerTwo {M : Type*} [language.Structure M] (x : M) : Prop :=
  powerTwoFormula.Realize (fun _ => x)

@[simp] private theorem nat_add (v : Fin 2 → ℕ) :
    Structure.funMap (L := language) (.inl .add) v = v 0 + v 1 := rfl
@[simp] private theorem nat_mul (v : Fin 2 → ℕ) :
    Structure.funMap (L := language) (.inr .mul) v = v 0 * v 1 := rfl
@[simp] private theorem nat_zero (v : Fin 0 → ℕ) :
    Structure.funMap (L := language) (.inl .zero) v = 0 := rfl
@[simp] private theorem nat_one (v : Fin 0 → ℕ) :
    Structure.funMap (L := language) (.inl .one) v = 1 := rfl

theorem powerTwoFormula_nat_criterion (t : ℕ) :
    IsPowerTwo t ↔ t ≠ 0 ∧ ∀ d : ℕ, Odd d → d ∣ t → d = 1 := by
  simp only [IsPowerTwo, powerTwoFormula, Formula.realize_relabel, freeFormula_realize]
  simp [powerTwoBounded, oddBounded, dividesBounded, avariable, zero, one, add, mul,
    BoundedFormula.Realize, BoundedFormula.realize_inf, Term.bdEqual, Term.realize,
    Odd, dvd_def, Fin.snoc, two_mul]

theorem powerTwo_nat_iff (t : ℕ) : IsPowerTwo t ↔ ∃ n : ℕ, t = 2 ^ n := by
  rw [powerTwoFormula_nat_criterion]
  constructor
  · rintro ⟨ht, hd⟩
    obtain ⟨n, d, hodd, he⟩ := Nat.exists_eq_two_pow_mul_odd ht
    have hd1 := hd d hodd (he ▸ dvd_mul_left d (2 ^ n))
    exact ⟨n, by simpa only [hd1, mul_one] using he⟩
  · rintro ⟨n, rfl⟩
    refine ⟨Nat.two_pow_pos n |>.ne', ?_⟩
    intro d hd hdiv
    obtain ⟨k, _, rfl⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hdiv
    cases k with
    | zero => rfl
    | succ k => simp [Nat.odd_iff, pow_succ] at hd

theorem powerTwo_elementary {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (n : ℕ) : IsPowerTwo (e n) ↔ ∃ k : ℕ, n = 2 ^ k :=
  (e.map_formula powerTwoFormula (fun _ => n)).trans (powerTwo_nat_iff n)

/-- Here the context before quantifying is `(x,t)`, so the newly quantified
variables `(q,r,s)` have indices `(2,3,4)`. -/
def bitAtTree : FormulaTree := exTree (exTree (exTree (andTree
  (.equal (.var 0) (.add (.mul (.add (.var 1) (.var 1)) (.var 2))
    (.add (.var 1) (.var 3))))
  (.equal (.add (.add (.var 3) (.var 4)) .one) (.var 1)))))

def bitAtFormula : language.Formula (Fin 2) := freeFormula (bitAtTree.toFormula 2)

def BitAt {M : Type*} [language.Structure M] (x t : M) : Prop := bitAtFormula.Realize ![x, t]

theorem bitAt_nat_iff (x t : ℕ) :
    BitAt x t ↔ ∃ q r s : ℕ, x = (t + t) * q + (t + r) ∧ r + s + 1 = t := by
  rw [BitAt, bitAtFormula, freeFormula_realize]
  simp [bitAtTree, exTree, andTree, notTree, FormulaTree.toFormula,
    BoundedFormula.Realize, TermTree.toTerm, Term.realize, not_forall]

theorem bitAt_two_pow_nat (x n : ℕ) : BitAt x (2 ^ n) ↔ x.testBit n = true :=
  (bitAt_nat_iff x (2 ^ n)).trans ((compactDigitFormula_realize_nat_exists n x).symm.trans
    (compactDigitFormula_realize_nat n x))

/-- The nonstandard part of the definable power-of-two sort. -/
def NonstandardPosition {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x : M) : Prop := IsPowerTwo x ∧ InfinitelyLarge e x

theorem exists_nonstandardPosition {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M) :
    ∃ x : M, NonstandardPosition e x := by
  classical
  let φ : ℕ → language.Formula (M ⊕ Unit) := fun i =>
    powerTwoFormula.relabel Sum.inr ⊓ parameterLess (Sum.inl (e i)) (Sum.inr ())
  have hφ (i : ℕ) (x : M) : RealizesWithParameters x (φ i) ↔
      IsPowerTwo x ∧ Less (e i) x := by
    change (φ i).Realize (Sum.elim id (fun _ : Unit => x)) ↔ _
    simp only [φ, Formula.realize_inf, Formula.realize_relabel]
    exact and_congr Iff.rfl (parameterLess_realize _ _ x)
  have hf : ∀ s : Finset ℕ, ∃ x : M, ∀ i ∈ s, RealizesWithParameters x (φ i) := by
    intro s
    let k := s.sup id + 1
    refine ⟨e (2 ^ k), fun i hi => (hφ i _).mpr ⟨?_, ?_⟩⟩
    · exact (powerTwo_elementary e _).mpr ⟨k, rfl⟩
    · exact (less_elementary e i (2 ^ k)).mpr
        ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans (Nat.lt_two_pow_self : k < 2 ^ k))
  obtain ⟨x, hx⟩ := hs.realize_sequence φ hf
  exact ⟨x, ((hφ 0 x).mp (hx 0)).1, fun i => ((hφ i x).mp (hx i)).2⟩

theorem exists_nonstandardPosition_below_sequence {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M)
    (c : ℕ → M) (hc : ∀ i, NonstandardPosition e (c i)) :
    ∃ x : M, NonstandardPosition e x ∧ ∀ i, Less x (c i) := by
  classical
  let φ : ℕ → language.Formula (M ⊕ Unit) := fun i =>
    powerTwoFormula.relabel Sum.inr ⊓
      (parameterLess (Sum.inl (e i)) (Sum.inr ()) ⊓
        parameterLess (Sum.inr ()) (Sum.inl (c i)))
  have hφ (i : ℕ) (x : M) : RealizesWithParameters x (φ i) ↔
      IsPowerTwo x ∧ Less (e i) x ∧ Less x (c i) := by
    change (φ i).Realize (Sum.elim id (fun _ : Unit => x)) ↔ _
    simp only [φ, Formula.realize_inf, Formula.realize_relabel]
    exact and_congr Iff.rfl (and_congr
      (parameterLess_realize _ _ x) (parameterLess_realize _ _ x))
  have hf : ∀ s : Finset ℕ, ∃ x : M, ∀ i ∈ s, RealizesWithParameters x (φ i) := by
    intro s
    let k := s.sup id + 1
    refine ⟨e (2 ^ k), fun i hi => (hφ i _).mpr ⟨?_, ?_, hc i |>.2 (2 ^ k)⟩⟩
    · exact (powerTwo_elementary e _).mpr ⟨k, rfl⟩
    · apply (less_elementary e i (2 ^ k)).mpr
      exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans (Nat.lt_two_pow_self : k < 2 ^ k)
  obtain ⟨x, hx⟩ := hs.realize_sequence φ hf
  exact ⟨x, ⟨((hφ 0 x).mp (hx 0)).1, fun i => ((hφ i x).mp (hx i)).2.1⟩,
    fun i => ((hφ i x).mp (hx i)).2.2⟩

theorem no_countable_coinitial_positions {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M)
    (c : ℕ → M) (hc : ∀ i, NonstandardPosition e (c i)) :
    ¬ (∀ x : M, NonstandardPosition e x → ∃ i, c i = x ∨ Less (c i) x) := by
  intro hcoin
  obtain ⟨x, hx, hxc⟩ := exists_nonstandardPosition_below_sequence e hs c hc
  obtain ⟨i, hi | hi⟩ := hcoin x hx
  · exact less_irrefl e x (hi ▸ hxc i)
  · exact less_asymm e (hxc i) hi

def oneValue {M : Type*} [language.Structure M] : M :=
  Structure.funMap (L := language) (.inl .one) Fin.elim0

def doubleValue {M : Type*} [language.Structure M] (x : M) : M :=
  Structure.funMap (L := language) (.inl .add) ![x, x]

theorem oneValue_elementary {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) : oneValue = e 1 := by
  have h := e.map_fun (.inl .one) Fin.elim0
  have hv : e ∘ (Fin.elim0 : Fin 0 → ℕ) = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
  rw [hv] at h
  exact h.symm

theorem doubleValue_elementary {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (n : ℕ) : doubleValue (e n) = e (n + n) := by
  have h := e.map_fun (.inl .add) ![n, n]
  have hv : e ∘ ![n, n] = ![e n, e n] := by funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h.symm

def powerAt {n : ℕ} (i : Fin n) : language.Formula (Fin n) :=
  powerTwoFormula.relabel (fun _ => i)

theorem powerAt_realize {M : Type*} [language.Structure M]
    {n : ℕ} (i : Fin n) (v : Fin n → M) :
    (powerAt i).Realize v ↔ IsPowerTwo (v i) := by
  rw [powerAt, Formula.realize_relabel]
  rfl

def doubleAt {n : ℕ} (i j : Fin n) : language.Formula (Fin n) :=
  (Term.func (.inl .add) ![Term.var j, Term.var j] : language.Term (Fin n)).equal (Term.var i)

theorem doubleAt_realize {M : Type*} [language.Structure M]
    {n : ℕ} (i j : Fin n) (v : Fin n → M) :
    (doubleAt i j).Realize v ↔ doubleValue (v j) = v i := by
  rw [doubleAt, Formula.realize_equal]
  simp only [Term.realize]
  have hv : (fun k : Fin 2 => Term.realize v
      ((![Term.var j, Term.var j] : Fin 2 → language.Term (Fin n)) k)) = ![v j, v j] := by
    funext k; fin_cases k <;> rfl
  rw [hv]
  rfl

def predecessorRelation : language.Formula (Fin 2) :=
  powerAt 1 ⊓ (doubleAt 0 1 ⊓ Order.lessAt 1 0)

theorem predecessorRelation_realize {M : Type*} [language.Structure M] (v : Fin 2 → M) :
    predecessorRelation.Realize v ↔
      IsPowerTwo (v 1) ∧ doubleValue (v 1) = v 0 ∧ Less (v 1) (v 0) := by
  simp only [predecessorRelation, Formula.realize_inf, powerAt_realize,
    doubleAt_realize, Order.lessAt_realize]

def predecessorExists : language.Formula (Fin 1) :=
  (BoundedFormula.relabel ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] predecessorRelation).ex

theorem predecessorExists_realize {M : Type*} [language.Structure M] (v : Fin 1 → M) :
    predecessorExists.Realize v ↔
      ∃ y : M, IsPowerTwo y ∧ doubleValue y = v 0 ∧ Less y (v 0) := by
  simp only [predecessorExists, Formula.Realize, BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rw [BoundedFormula.realize_relabel]
  have h₀ : (Fin.snoc (default : Fin 0 → M) y ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
    Subsingleton.elim _ _
  have h₁ : Sum.elim v (Fin.snoc (default : Fin 0 → M) y ∘ Fin.castAdd 0) ∘
      ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] = ![v 0, y] := by
    funext i; fin_cases i <;> rfl
  rw [h₀, h₁]
  exact predecessorRelation_realize ![v 0, y]

def predecessorAxiom : language.Formula (Fin 1) :=
  (powerAt 0 ⊓ ((Term.var 0 : language.Term (Fin 1)).equal
    (.func (.inl .one) Fin.elim0)).not).imp predecessorExists

theorem predecessorAxiom_realize {M : Type*} [language.Structure M] (v : Fin 1 → M) :
    predecessorAxiom.Realize v ↔
      ((IsPowerTwo (v 0) ∧ v 0 ≠ oneValue) →
        ∃ y : M, IsPowerTwo y ∧ doubleValue y = v 0 ∧ Less y (v 0)) := by
  rw [predecessorAxiom, Formula.realize_imp, Formula.realize_inf,
    powerAt_realize, Formula.realize_not, Formula.realize_equal, predecessorExists_realize]
  have ht : (Term.func (.inl .one) Fin.elim0 : language.Term (Fin 1)).realize v =
      (oneValue : M) := by
    change Structure.funMap (L := language) (.inl .one) _ = _
    congr 1
    funext i
    exact Fin.elim0 i
  rw [ht]
  rfl

theorem exists_predecessor_nat {t : ℕ} (ht : IsPowerTwo t) (hne : t ≠ 1) :
    ∃ y : ℕ, IsPowerTwo y ∧ doubleValue y = t ∧ Less y t := by
  obtain ⟨n, rfl⟩ := (powerTwo_nat_iff t).mp ht
  cases n with
  | zero => exact (hne rfl).elim
  | succ n =>
    refine ⟨2 ^ n, (powerTwo_nat_iff _).mpr ⟨n, rfl⟩, ?_, ?_⟩
    · change 2 ^ n + 2 ^ n = 2 ^ (n + 1)
      rw [pow_succ]
      omega
    · rw [less_nat, pow_succ]
      have := Nat.two_pow_pos n
      omega

/-- Every nonstandard position has a smaller nonstandard position, defined
by the arithmetic equation `y+y=x`. No external arbitrary lowering function
is assumed. -/
theorem exists_predecessor {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) {x : M} (hx : NonstandardPosition e x) :
    ∃ y : M, NonstandardPosition e y ∧ doubleValue y = x ∧ Less y x := by
  have h := forall_formula_of_elementaryEmbedding e predecessorAxiom (fun v =>
    (predecessorAxiom_realize v).mpr fun hv => exists_predecessor_nat hv.1 hv.2)
  have hne : x ≠ (oneValue : M) := by
    rw [oneValue_elementary e]
    intro he
    exact ((Order.infinitelyLarge_iff_not_mem_range e x).mp hx.2) ⟨1, he.symm⟩
  obtain ⟨y, hy, heq, hlt⟩ := ((predecessorAxiom_realize ![x]).mp (h ![x])) ⟨hx.1, hne⟩
  refine ⟨y, ⟨hy, (Order.infinitelyLarge_iff_not_mem_range e y).mpr ?_⟩, heq, hlt⟩
  rintro ⟨n, rfl⟩
  rw [doubleValue_elementary e n] at heq
  exact ((Order.infinitelyLarge_iff_not_mem_range e x).mp hx.2) ⟨n + n, heq⟩

def doublingInjectivityFormula : language.Formula (Fin 3) :=
  (doubleAt 0 1 ⊓ doubleAt 0 2).imp ((Term.var 1).equal (Term.var 2))

theorem doublingInjectivityFormula_realize {M : Type*} [language.Structure M]
    (v : Fin 3 → M) : doublingInjectivityFormula.Realize v ↔
      (doubleValue (v 1) = v 0 ∧ doubleValue (v 2) = v 0 → v 1 = v 2) := by
  simp [doublingInjectivityFormula, Formula.realize_imp, Formula.realize_inf,
    doubleAt_realize, Formula.realize_equal]

theorem doubleValue_injective {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) : Function.Injective (doubleValue : M → M) := by
  have h := forall_formula_of_elementaryEmbedding e doublingInjectivityFormula (fun v =>
    (doublingInjectivityFormula_realize v).mpr fun hv => by
      change v 1 + v 1 = v 0 ∧ v 2 + v 2 = v 0 at hv
      omega)
  intro x y hxy
  exact ((doublingInjectivityFormula_realize ![doubleValue x, x, y]).mp
    (h ![doubleValue x, x, y])) ⟨rfl, hxy.symm⟩

/-- A canonical operation determined by arithmetic alone: the unique exact
half when it exists, and zero otherwise. It does not inspect nonstandardness
or choose a new arbitrary function on the nonstandard part. -/
def halve {M : Type*} [language.Structure M] (x : M) : M := by
  classical
  exact if h : ∃ y : M, doubleValue y = x then Classical.choose h
    else Structure.funMap (L := language) (.inl .zero) Fin.elim0

theorem halve_eq_of_double {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) {x y : M} (h : doubleValue y = x) : halve x = y := by
  classical
  have he : ∃ z : M, doubleValue z = x := ⟨y, h⟩
  rw [halve, dif_pos he]
  exact doubleValue_injective e ((Classical.choose_spec he).trans h.symm)

theorem halve_nonstandardPosition {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) {x : M} (hx : NonstandardPosition e x) :
    NonstandardPosition e (halve x) ∧ Less (halve x) x := by
  obtain ⟨y, hy, hdouble, hlt⟩ := exists_predecessor e hx
  rw [halve_eq_of_double e hdouble]
  exact ⟨hy, hlt⟩

def nonstandardPositions {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) : Set M := {x | NonstandardPosition e x}

theorem nonstandardPositions_nonempty {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M) :
    (nonstandardPositions e).Nonempty := exists_nonstandardPosition e hs

theorem halve_nonstandardPositions {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) :
    letI := Order.linearOrder e
    ∀ a ∈ nonstandardPositions e, halve a ∈ nonstandardPositions e ∧ halve a < a := by
  exact fun _ ha => halve_nonstandardPosition e ha

/-- Exact set-form interface for the category argument: a countable subset
of the nonstandard power positions cannot be strictly coinitial there. -/
theorem no_countable_coinitial_set {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M) :
    letI := Order.linearOrder e
    ¬ ∃ C : Set M, C.Countable ∧ C ⊆ nonstandardPositions e ∧
      ∀ d ∈ nonstandardPositions e, ∃ c ∈ C, c < d := by
  let := Order.linearOrder e
  rintro ⟨C, hC, hsub, hcoin⟩
  obtain ⟨x, hx⟩ := nonstandardPositions_nonempty e hs
  obtain ⟨c, hc, _⟩ := hcoin x hx
  obtain ⟨f, hf⟩ := hC.exists_surjective ⟨c, hc⟩
  apply no_countable_coinitial_positions e hs (fun i => (f i).val)
    (fun i => hsub (f i).property)
  intro d hd
  obtain ⟨a, ha, had⟩ := hcoin d hd
  obtain ⟨i, hi⟩ := hf ⟨a, ha⟩
  have had' := (Order.linearOrder_lt_iff e a d).mp had
  exact ⟨i, Or.inr (by simpa only [hi] using had')⟩

end

end Scotts.Arithmetic.PowerTwoPositions
end Mod_Scotts_Arithmetic_PowerTwoPositions

section Mod_Scotts_Forcing_InternalUltrafilter
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A nonprincipal ultrafilter on all internal subsets of omega, constructed
inside the Boolean universe by maximal free filters. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrafilter

open InternalFreeFilters InternalFilterExtensions
universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

noncomputable def complement (A : bSet β) : bSet β :=
  comprehend (fun x => (x ∈ᴮ A)ᶜ) omega

theorem mem_complement (A x : bSet β) :
    x ∈ᴮ complement A = (x ∈ᴮ omega) ⊓ (x ∈ᴮ A)ᶜ :=
  BooleanRelations.mem_comprehend_eq _ (B_ext_neg (h := B_ext_mem_left)) _ _

theorem complement_subset (A : bSet β) : (⊤ : β) ≤ complement A ⊆ᴮ omega :=
  @comprehend_subset β _ (fun x => (x ∈ᴮ A)ᶜ) omega ⊤

/-- Combining obstructions on the two sides of a partition bounds an old
filter intersection by the larger of their two finite ordinal bounds. -/
theorem partition_bound {a b A n m : bSet β} {Γ : β}
    (ha : Γ ≤ a ⊆ᴮ omega) (han : Γ ≤ a ∩ᴮ A ⊆ᴮ n)
    (hbm : Γ ≤ b ∩ᴮ complement A ⊆ᴮ m) (hnm : Γ ≤ n ⊆ᴮ m) :
    Γ ≤ a ∩ᴮ b ⊆ᴮ m := by
  rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
  let Δ := Γ ⊓ (x ∈ᴮ a ∩ᴮ b)
  have hxa : Δ ≤ x ∈ᴮ a := (mem_binary_inter_iff.mp (show Δ ≤ x ∈ᴮ a ∩ᴮ b from inf_le_right)).1
  have hxb : Δ ≤ x ∈ᴮ b := (mem_binary_inter_iff.mp (show Δ ≤ x ∈ᴮ a ∩ᴮ b from inf_le_right)).2
  have hxomega : Δ ≤ x ∈ᴮ omega := mem_of_mem_subset (inf_le_left.trans ha) hxa
  have hyes : Δ ⊓ (x ∈ᴮ A) ≤ x ∈ᴮ m :=
    mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hnm))
      (mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans han))
        (mem_binary_inter_iff.mpr ⟨inf_le_left.trans hxa, inf_le_right⟩))
  have hno : Δ ⊓ (x ∈ᴮ A)ᶜ ≤ x ∈ᴮ m := by
    apply mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hbm))
    apply mem_binary_inter_iff.mpr
    refine ⟨inf_le_left.trans hxb, ?_⟩
    rw [mem_complement]
    exact le_inf (inf_le_left.trans hxomega) inf_le_right
  exact (show Δ = (Δ ⊓ (x ∈ᴮ A)) ⊔ (Δ ⊓ (x ∈ᴮ A)ᶜ) from sup_inf_inf_compl.symm).le.trans
    (sup_le hyes hno)

theorem incompatible_bounds {U A a b n m : bSet β} {Γ : β}
    (hf : Γ ≤ free U) (ha : Γ ≤ a ∈ᴮ U) (hb : Γ ≤ b ∈ᴮ U)
    (hn : Γ ≤ n ∈ᴮ omega) (hm : Γ ≤ m ∈ᴮ omega)
    (han : Γ ≤ a ∩ᴮ A ⊆ᴮ n) (hbm : Γ ≤ b ∩ᴮ complement A ⊆ᴮ m) : Γ ≤ ⊥ := by
  have hao : Γ ≤ a ⊆ᴮ omega := mem_powerset_iff.mp (mem_of_mem_subset (hf.trans inf_le_left) ha)
  have hbo : Γ ≤ b ⊆ᴮ omega := mem_powerset_iff.mp (mem_of_mem_subset (hf.trans inf_le_left) hb)
  have hnm := Ord.le_or_le (Ord_of_mem_Ord hn (le_top.trans Ord_omega))
    (Ord_of_mem_Ord hm (le_top.trans Ord_omega))
  apply (le_inf le_rfl hnm).trans
  rw [inf_sup_left]
  apply sup_le
  · have hbound := partition_bound (inf_le_left.trans hao) (inf_le_left.trans han)
      (inf_le_left.trans hbm) (show Γ ⊓ (n ⊆ᴮ m) ≤ n ⊆ᴮ m from inf_le_right)
    have hmem := upward_of_free (inf_le_left.trans hf)
      (intersection_of_free (inf_le_left.trans hf) (inf_le_left.trans ha) (inf_le_left.trans hb))
      (subset_of_mem_Ord (inf_le_left.trans hm) (le_top.trans Ord_omega)) hbound
    exact bv_absurd _ hmem (avoids_of_free (inf_le_left.trans hf) (inf_le_left.trans hm))
  · have hbound : Γ ⊓ (m ⊆ᴮ n) ≤ a ∩ᴮ b ⊆ᴮ n := by
      rw [subset_unfold' (x := a ∩ᴮ b) (u := n)]; apply le_iInf; intro x; rw [← deduction]
      let Δ := (Γ ⊓ (m ⊆ᴮ n)) ⊓ (x ∈ᴮ a ∩ᴮ b)
      have hxa : Δ ≤ x ∈ᴮ a := (mem_binary_inter_iff.mp (show Δ ≤ x ∈ᴮ a ∩ᴮ b from inf_le_right)).1
      have hxb : Δ ≤ x ∈ᴮ b := (mem_binary_inter_iff.mp (show Δ ≤ x ∈ᴮ a ∩ᴮ b from inf_le_right)).2
      have hyes : Δ ⊓ (x ∈ᴮ A) ≤ x ∈ᴮ n :=
        mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans han)))
          (mem_binary_inter_iff.mpr ⟨inf_le_left.trans hxa, inf_le_right⟩)
      have hno : Δ ⊓ (x ∈ᴮ A)ᶜ ≤ x ∈ᴮ n := by
        apply mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans inf_le_right))
        apply mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hbm)))
        apply mem_binary_inter_iff.mpr
        refine ⟨inf_le_left.trans hxb, ?_⟩
        rw [mem_complement]
        exact le_inf (mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hbo)))
          (inf_le_left.trans hxb)) inf_le_right
      exact (show Δ = (Δ ⊓ (x ∈ᴮ A)) ⊔ (Δ ⊓ (x ∈ᴮ A)ᶜ) from sup_inf_inf_compl.symm).le.trans
        (sup_le hyes hno)
    have hmem := upward_of_free (inf_le_left.trans hf)
      (intersection_of_free (inf_le_left.trans hf) (inf_le_left.trans ha) (inf_le_left.trans hb))
      (subset_of_mem_Ord (inf_le_left.trans hn) (le_top.trans Ord_omega)) hbound
    exact bv_absurd _ hmem (avoids_of_free (inf_le_left.trans hf) (inf_le_left.trans hn))

/-- Maximality decides every named subset of omega, including new subsets. -/
theorem decides {U A : bSet β} {Γ : β} (hmax : Γ ≤ maximal U)
    (hA : Γ ≤ A ⊆ᴮ omega) : Γ ≤ (A ∈ᴮ U) ⊔ (complement A ∈ᴮ U) := by
  have hz : Γ ⊓ ((A ∈ᴮ U) ⊔ (complement A ∈ᴮ U))ᶜ ≤ ⊥ := by
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
    have hmaxΔ := hle.trans (inf_le_left.trans hmax)
    have hnot : Δ ≤ (A ∈ᴮ U)ᶜ ⊓ (complement A ∈ᴮ U)ᶜ := by
      simpa only [compl_sup] using hle.trans inf_le_right
    have hobs := (le_inf le_rfl (hnot.trans inf_le_left)).trans
      (obstruction hmaxΔ (hle.trans (inf_le_left.trans hA)))
    obtain ⟨n, Θ, hΘ, hΘΔ, hn⟩ := local_iSup _ hΔ hobs
    obtain ⟨a, Λ, hΛ, hΛΘ, ha⟩ := local_iSup _ hΘ (hn.trans inf_le_right)
    have hobs' := (le_inf le_rfl (hΛΘ.trans (hΘΔ.trans (hnot.trans inf_le_right)))).trans
      (obstruction (hΛΘ.trans (hΘΔ.trans hmaxΔ)) (le_top.trans (complement_subset A)))
    obtain ⟨m, Ξ, hΞ, hΞΛ, hm⟩ := local_iSup _ hΛ hobs'
    obtain ⟨b, Ω, hΩ, hΩΞ, hb⟩ := local_iSup _ hΞ (hm.trans inf_le_right)
    have hbot := incompatible_bounds
      (hΩΞ.trans (hΞΛ.trans (hΛΘ.trans (hΘΔ.trans (hmaxΔ.trans inf_le_left)))))
      (hΩΞ.trans (hΞΛ.trans (ha.trans inf_le_left))) (hb.trans inf_le_left)
      (hΩΞ.trans (hΞΛ.trans (hΛΘ.trans (hn.trans inf_le_left))))
      (hΩΞ.trans (hm.trans inf_le_left))
      (hΩΞ.trans (hΞΛ.trans (ha.trans inf_le_right))) (hb.trans inf_le_right)
    exact ((not_lt_of_ge hbot) hΩ).elim
  calc
    Γ = (Γ ⊓ ((A ∈ᴮ U) ⊔ (complement A ∈ᴮ U))) ⊔
      (Γ ⊓ ((A ∈ᴮ U) ⊔ (complement A ∈ᴮ U))ᶜ) := sup_inf_inf_compl.symm
    _ ≤ (A ∈ᴮ U) ⊔ (complement A ∈ᴮ U) := sup_le inf_le_right (hz.trans bot_le)

/-- Explicit Boolean nonprincipal-ultrafilter axioms. Freeness excludes every
finite initial segment; the other clauses include properness, upward closure,
intersection closure, and decision of every internal subset. -/
noncomputable def value (U : bSet β) : β :=
  free U ⊓ ((omega ∈ᴮ U) ⊓ ⨅ A : bSet β,
    imp (A ⊆ᴮ omega) ((A ∈ᴮ U) ⊔ (complement A ∈ᴮ U)))

theorem of_maximal {U : bSet β} {Γ : β} (hmax : Γ ≤ maximal U) : Γ ≤ value U := by
  apply le_inf (hmax.trans inf_le_left)
  apply le_inf (omega_mem_of_maximal hmax)
  apply le_iInf; intro A; rw [← deduction]
  exact decides (inf_le_left.trans hmax) inf_le_right

theorem decides_of_value {U A : bSet β} {Γ : β} (hU : Γ ≤ value U)
    (hA : Γ ≤ A ⊆ᴮ omega) : Γ ≤ (A ∈ᴮ U) ⊔ (complement A ∈ᴮ U) :=
  (le_inf (hU.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ A)))) hA).trans bv_imp_elim

/-- The ultrafilter contains every cofinite tail, including internally named
finite initial segments. This is the countable-incompleteness input to saturation. -/
theorem tail_mem {U n : bSet β} {Γ : β} (hU : Γ ≤ value U) (hn : Γ ≤ n ∈ᴮ omega) :
    Γ ≤ complement n ∈ᴮ U := by
  have hd := decides_of_value hU (subset_of_mem_Ord hn (le_top.trans Ord_omega))
  have ha := avoids_of_free (hU.trans inf_le_left) hn
  apply (le_inf hd ha).trans
  rw [inf_sup_right]
  exact sup_le ((bv_absurd _ inf_le_left inf_le_right).trans bot_le) inf_le_left

/-- Properness follows from the exclusion of the zeroth initial segment. -/
theorem empty_not_mem {U : bSet β} {Γ : β} (hU : Γ ≤ value U) : Γ ≤ ((∅ : bSet β) ∈ᴮ U)ᶜ := by
  have hn : Γ ≤ (∅ : bSet β) ∈ᴮ omega :=
    subst_congr_mem_left' zero_eq_empty of_nat_mem_omega
  exact avoids_of_free (hU.trans inf_le_left) hn

/-- No singleton belongs to the internal ultrafilter; the element may itself be
a mixed name for a natural number. -/
theorem singleton_not_mem {U x : bSet β} {Γ : β} (hU : Γ ≤ value U)
    (hx : Γ ≤ x ∈ᴮ omega) : Γ ≤ (({x} : bSet β) ∈ᴮ U)ᶜ := by
  have hs : Γ ≤ succ x ∈ᴮ omega :=
    (le_inf ((omega_closed_under_succ (Γ := Γ)).trans (iInf_le _ x)) hx).trans bv_imp_elim
  have hsub : (⊤ : β) ≤ ({x} : bSet β) ⊆ᴮ succ x := by
    rw [subset_unfold']; apply le_iInf; intro z; rw [← deduction, mem_singleton_eq]
    change _ ≤ z ∈ᴮ insert x x
    rw [mem_insert1]
    exact le_sup_of_le_left inf_le_right
  apply le_compl_iff_disjoint_left.mpr
  apply disjoint_iff_inf_le.mpr
  have hmem := upward_of_free (inf_le_right.trans (hU.trans inf_le_left)) inf_le_left
    (subset_of_mem_Ord (inf_le_right.trans hs) (le_top.trans Ord_omega)) (le_top.trans hsub)
  exact bv_absurd _ hmem (avoids_of_free (inf_le_right.trans (hU.trans inf_le_left)) (inf_le_right.trans hs))

/-- The witness is a name for an internal nonprincipal ultrafilter. No CH is
needed at this construction stage. -/
theorem exists_internal : ∃ U : bSet β, (⊤ : β) ≤ value U := by
  obtain ⟨U, hU⟩ := InternalFreeFilters.exists_maximal (β := β)
  exact ⟨U, of_maximal hU⟩

end Scotts.Forcing.InternalUltrafilter
end Mod_Scotts_Forcing_InternalUltrafilter

section Mod_Scotts_Forcing_ArithmeticCertificateValues
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal arithmetic certificate predicates evaluated in the actual Boolean universe.
This file specifies their value without assuming that a certificate exists. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticCertificateValues

open SyntaxGrounding AssignmentLocalization SatisfactionClauses

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def varCode (i : bSet β) : bSet β := pair (tagB 0) i
noncomputable def zeroCode : bSet β := pair (tagB 1) ∅
noncomputable def oneCode : bSet β := pair (tagB 2) ∅

noncomputable def value (E t N g z : bSet β) : β := pair t (pair N (pair g z)) ∈ᴮ E

noncomputable def termClosed (T : bSet β) : β :=
  (⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 3 t s ∈ᴮ T) ((t ∈ᴮ T) ⊓ (s ∈ᴮ T))) ⊓
  (⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 4 t s ∈ᴮ T) ((t ∈ᴮ T) ⊓ (s ∈ᴮ T)))

noncomputable def binaryClause (E t s N g f z D : bSet β) : β :=
  ⨆ x : bSet β, (x ∈ᴮ D) ⊓ ⨆ y : bSet β, (y ∈ᴮ D) ⊓
    (value E t N g x ⊓ (value E s N g y ⊓ (pair (pair x y) z ∈ᴮ f)))

noncomputable def termClauses (D z₀ z₁ plus times T E N g z : bSet β) : β :=
  (⨅ i : bSet β, imp (i ∈ᴮ omega) (imp (varCode i ∈ᴮ T)
    (_root_.biimp (value E (varCode i) N g z)
      ((pair i z ∈ᴮ g) ⊔ ((i ∈ᴮ N)ᶜ ⊓ (z =ᴮ z₀)))))) ⊓
  ((imp (zeroCode ∈ᴮ T) (_root_.biimp (value E zeroCode N g z) (z =ᴮ z₀))) ⊓
  ((imp (oneCode ∈ᴮ T) (_root_.biimp (value E oneCode N g z) (z =ᴮ z₁))) ⊓
  ((⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 3 t s ∈ᴮ T)
    (_root_.biimp (value E (binaryB 3 t s) N g z) (binaryClause E t s N g plus z D))) ⊓
  (⨅ t : bSet β, ⨅ s : bSet β, imp (binaryB 4 t s ∈ᴮ T)
    (_root_.biimp (value E (binaryB 4 t s) N g z) (binaryClause E t s N g times z D))))))

noncomputable def termRecursion (D z₀ z₁ plus times T E : bSet β) : β :=
  termClosed T ⊓ ⨅ N : bSet β, imp (N ∈ᴮ omega) (⨅ g : bSet β,
    imp (assignmentValue N D g) (⨅ z : bSet β, imp (z ∈ᴮ D)
      (termClauses D z₀ z₁ plus times T E N g z)))

noncomputable def evaluation (D z₀ z₁ plus times t N g z : bSet β) : β :=
  ⨆ T : bSet β, ⨆ E : bSet β, termRecursion D z₀ z₁ plus times T E ⊓
    ((t ∈ᴮ T) ⊓ value E t N g z)

section Formula

open Fol Erdos501.FOL
open Scotts.Arithmetic.TermEvaluation

set_option backward.isDefEq.respectTransparency false

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem termRecursionFormula_realize (D z₀ z₁ plus times T E : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons E (.cons T (.cons times (.cons plus (.cons z₁ (.cons z₀ (.cons D .nil)))))))
      (tr recursionFormula) .nil = termRecursion D z₀ z₁ plus times T E := by
  simp only [recursionFormula, recursionF, closedF, binaryClauseF, valueF,
    varT', zeroT, oneT, addT, mulT, Scotts.FOL.Satisfaction.assignmentF,
    appF, isFunF, andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF,
    notF, memF, eqF, varT, pairT, omT, empT, Scotts.FOL.Satisfaction.tagT, powT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem evaluationFormula_realize (D z₀ z₁ plus times t N g z : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons g (.cons N (.cons t (.cons times (.cons plus
        (.cons z₁ (.cons z₀ (.cons D .nil)))))))))
      (tr evaluationFormula) .nil = evaluation D z₀ z₁ plus times t N g z := by
  simp only [evaluationFormula, evaluationF, recursionF, closedF, binaryClauseF, valueF,
    varT', zeroT, oneT, addT, mulT, Scotts.FOL.Satisfaction.assignmentF,
    appF, isFunF, andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF,
    notF, memF, eqF, varT, pairT, omT, empT, Scotts.FOL.Satisfaction.tagT, powT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

end Formula

end Scotts.Forcing.ArithmeticCertificateValues
end Mod_Scotts_Forcing_ArithmeticCertificateValues

section Mod_Scotts_Forcing_RelativeDefinitionTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The uniform coded-definition search agrees with actual ground-tree truth. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RelativeDefinitionTruth

open AssignmentLocalization TupleAssignments TreeCertificateTruth
open RelativeDefinitionCodes RelativeDefinitionCatalogue RelativeDefinitionUniform
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem tuple_assignmentValue (A : bSet β) {n} (v : Fin n → bSet β) :
    assignmentValue (check (domainP n)) A (tupleGraph v) = ⨅ i, v i ∈ᴮ A := by
  apply le_antisymm
  · apply le_iInf
    intro i
    let hf := assignmentValue_le_is_function (check (domainP n)) A (tupleGraph v)
    have he := (tupleValues_pair_mem n A (tupleGraph v) hf i).trans_eq
      (tupleGraph_pair_value v i (tupleValues n A (tupleGraph v) hf i))
    exact subst_congr_mem_left' he (tupleValues_mem n A (tupleGraph v) hf i)
  · exact tupleGraph_assignment A v (fun i => iInf_le _ i)

noncomputable def uniqueIn (A : bSet β) (P : bSet β → β) (x : bSet β) : β :=
  ((x ∈ᴮ A) ⊓ P x) ⊓ ⨅ y : bSet β, imp ((y ∈ᴮ A) ⊓ P y) (y =ᴮ x)

private theorem uniqueIn_le (A : bSet β) (P Q : bSet β → β) (x : bSet β) {Γ : β}
    (h : ∀ y, Γ ⊓ ((y ∈ᴮ A) ⊓ P y) = Γ ⊓ ((y ∈ᴮ A) ⊓ Q y)) :
    Γ ⊓ uniqueIn A P x ≤ Γ ⊓ uniqueIn A Q x := by
  apply le_inf inf_le_left
  apply le_inf
  · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq (h x)).trans inf_le_right
  · apply le_iInf
    intro y
    rw [← deduction]
    have hΓ : Γ ⊓ uniqueIn A P x ⊓ ((y ∈ᴮ A) ⊓ Q y) ≤ Γ := inf_le_left.trans inf_le_left
    have hp : Γ ⊓ uniqueIn A P x ⊓ ((y ∈ᴮ A) ⊓ Q y) ≤ (y ∈ᴮ A) ⊓ P y :=
      ((le_inf hΓ inf_le_right).trans_eq (h y).symm).trans inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ y)))) hp).trans
      bv_imp_elim

theorem uniqueIn_congr (A : bSet β) (P Q : bSet β → β) (x : bSet β) {Γ : β}
    (h : ∀ y, Γ ⊓ ((y ∈ᴮ A) ⊓ P y) = Γ ⊓ ((y ∈ᴮ A) ⊓ Q y)) :
    Γ ⊓ uniqueIn A P x = Γ ⊓ uniqueIn A Q x :=
  le_antisymm (uniqueIn_le A P Q x h) (uniqueIn_le A Q P x (fun y => (h y).symm))

noncomputable def treeDefinitionValue (A : bSet β) (p : Tree) {n}
    (v : Fin n → bSet β) (r x : bSet β) : β :=
  (⨅ i, v i ∈ᴮ A) ⊓ ((r ∈ᴮ A) ⊓
    uniqueIn A (fun y => treeTruth A p (Fin.snoc (Fin.snoc v r) y)) x)

theorem definitionClause_eq_treeDefinition (A : bSet β) (p : Tree) {n}
    (v : Fin n → bSet β) (r x : bSet β) :
    definitionClauseValue A (check p.code.out) (check (domainP n)) (tupleGraph v) r x =
      treeDefinitionValue A p v r x := by
  unfold definitionClauseValue treeDefinitionValue
  rw [tuple_assignmentValue]
  have h := uniqueIn_congr A
    (fun y => relativeBodyValue A (check p.code.out) (check (domainP n)) (tupleGraph v) r y)
    (fun y => treeTruth A p (Fin.snoc (Fin.snoc v r) y)) x
    (Γ := (⨅ i, v i ∈ᴮ A) ⊓ (r ∈ᴮ A)) (fun y => by
      simpa only [inf_assoc] using relativeBodyValue_treeTruth A p v r y
        (Γ := ((⨅ i, v i ∈ᴮ A) ⊓ (r ∈ᴮ A)) ⊓ (y ∈ᴮ A))
        (fun i => (inf_le_left.trans inf_le_left).trans (iInf_le _ i))
        (inf_le_left.trans inf_le_right) inf_le_right)
  simpa only [uniqueIn, relativeUniqueValue, inf_assoc] using h

noncomputable def groundTruthJoin (A : bSet β) (B : PSet) (r x : bSet β) : β :=
  ⨆ n : ℕ, ⨆ v : Fin n → B.Type, ⨆ p : Tree,
    treeDefinitionValue A p (fun i => check (B.Func (v i))) r x

/-- This equality identifies the internally quantified formula with the genuine
recursive truth of actual ground formula trees; no certificate hypothesis remains. -/
theorem uniformFormula_eq_groundTruthJoin (A : bSet β) (B : PSet) (r x : bSet β) :
    Fol.boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons (check (parameterCatalogue B)) (.cons A .nil))))
      uniformFormula .nil = groundTruthJoin A B r x := by
  rw [uniformFormula_eq_groundTreeJoin]
  unfold groundTreeJoin groundTruthJoin
  apply iSup_congr
  intro n
  apply iSup_congr
  intro v
  apply iSup_congr
  intro p
  exact definitionClause_eq_treeDefinition A p _ r x

end Scotts.Forcing.RelativeDefinitionTruth
end Mod_Scotts_Forcing_RelativeDefinitionTruth

section Mod_Scotts_Cohen_CoordinateIntertwiners
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Intertwiners on a common coordinate factor

A countable back-and-forth, completed through its coordinate envelopes, enlarges any
presented-factor intertwiner to an automorphism of a single countable coordinate factor.
Both tuples preserve that factor. This keeps the outer conjugacy construction within
the already established framework of coordinate partial automorphisms.
-/

namespace Scotts.Cohen

universe u v
variable {I : Type u} {J : Type v}

structure CoordinateIntertwiner (g h : J → Algebra I ≃o Algebra I)
    extends CoordinatePartialAuto I where
  g_invariant : ∀ j, g j '' coordinateFactor coordinates = coordinateFactor coordinates
  h_invariant : ∀ j, h j '' coordinateFactor coordinates = coordinateFactor coordinates
  intertwines : ∀ j (b : coordinateFactor coordinates)
    (hb : g j b.val ∈ coordinateFactor coordinates),
    (iso ⟨g j b.val, hb⟩).val = h j (iso b).val

namespace CoordinateIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

noncomputable def toFactor (p : CoordinateIntertwiner g h) : FactorIntertwiner g h := by
  let C : PresentedFactor I := ⟨p.coordinates, p.countable_coordinates, OrderIso.refl _⟩
  have hC : C.carrier = coordinateFactor p.coordinates := by
    ext b
    simp [PresentedFactor.carrier, C]
  exact {
    source := C
    target := C
    iso := C.coordinatePresentation.symm.trans (p.iso.trans C.coordinatePresentation)
    source_invariant := fun j => by rw [hC]; exact p.g_invariant j
    target_invariant := fun j => by rw [hC]; exact p.h_invariant j
    intertwines := fun j b hb => p.intertwines j (C.coordinatePresentation.symm b)
      (hC.le hb) }

@[simp] theorem toFactor_source (p : CoordinateIntertwiner g h) :
    p.toFactor.source.carrier = coordinateFactor p.coordinates := by
  ext b
  simp [toFactor, PresentedFactor.carrier]

@[simp] theorem toFactor_target (p : CoordinateIntertwiner g h) :
    p.toFactor.target.carrier = coordinateFactor p.coordinates := by
  ext b
  simp [toFactor, PresentedFactor.carrier]

theorem toFactor_iso_val (p : CoordinateIntertwiner g h) (b : p.toFactor.source.carrier)
    (hb : b.val ∈ coordinateFactor p.coordinates) :
    (p.toFactor.iso b).val = (p.iso ⟨b.val, hb⟩).val := rfl

end CoordinateIntertwiner

namespace FactorIntertwiner

variable {g h : J → Algebra I ≃o Algebra I}

/-- Complete the countable forth-and-back construction to a common invariant coordinate
factor, preserving the entire originally prescribed isomorphism. -/
theorem exists_coordinate_extension [Uncountable I] [Countable J]
    (p : FactorIntertwiner g h) (hg : IsGenericFamily g) (hh : IsGenericFamily h)
    (s : Set I) (hs : s.Countable) :
    ∃ q : CoordinateIntertwiner g h, s ⊆ q.coordinates ∧ q.toFactor.Extends p := by
  classical
  obtain ⟨e₀, rfl, hseed⟩ := p.exists_envelope s hs
  let e := EnvelopedIntertwiner.stage hg hh e₀
  let S := fun n => (e n).coordinates
  let U := ⋃ n, S n
  have hS : Monotone S := fun _ _ h => (EnvelopedIntertwiner.stage_monotone hg hh e₀ h).2
  have hcore : ∀ {m n : ℕ}, m ≤ n → (e n).core.Extends (e m).core :=
    fun h => (EnvelopedIntertwiner.stage_monotone hg hh e₀ h).1
  have hsource : ∀ n, coordinateFactor (S n) ⊆ (e (n + 1)).core.source.carrier :=
    fun n => (EnvelopedIntertwiner.next_spec hg hh (e n)).2.2.1
  have htarget : ∀ n, coordinateFactor (S n) ⊆ (e (n + 1)).core.target.carrier :=
    fun n => (EnvelopedIntertwiner.next_spec hg hh (e n)).2.2.2
  obtain ⟨Φ, hΦ⟩ := exists_coordinate_sandwich_limit
    (fun n => (e n).core.source) (fun n => (e n).core.target)
    (fun _ _ h => (hcore h).1) (fun _ _ h => (hcore h).2.1)
    S S hS hS (fun n => (e n).source_subset) (fun n => (e n).target_subset)
    (fun n => ⟨n + 1, hsource n⟩) (fun n => ⟨n + 1, htarget n⟩)
    (fun n => (e n).core.iso) (fun _ _ h b => (hcore h).2.2 b _)
  let a := factorAutoExtension U Φ
  have hstage : ∀ n (b : (e n).core.source.carrier), a b.val = ((e n).core.iso b).val := by
    intro n b
    have hb : Supports U b.val.val := ((e n).source_subset b.property).mono (Set.subset_iUnion S n)
    exact (factorAutoExtension_apply U Φ ⟨b.val, hb⟩).trans (hΦ n b hb)
  have hginv : ∀ j, g j '' coordinateFactor U = coordinateFactor U :=
    fun j => invariant_coordinate_iUnion S (g j) (fun n => (e n).g_invariant j)
  have hhinv : ∀ j, h j '' coordinateFactor U = coordinateFactor U :=
    fun j => invariant_coordinate_iUnion S (h j) (fun n => (e n).h_invariant j)
  have hinter : ∀ j (b : coordinateFactor U), a (g j b.val) = h j (a b.val) := by
    intro j b
    apply eq_on_coordinateFactor_of_bits U ((g j).trans a) (a.trans (h j)) _ b
    intro i hi
    obtain ⟨n, hin⟩ := Set.mem_iUnion.mp hi
    have hbsource : coordinateBit i ∈ (e (n + 1)).core.source.carrier :=
      hsource n (coordinateBit_supported hin)
    have hgbsource : g j (coordinateBit i) ∈ (e (n + 1)).core.source.carrier :=
      ((image_eq_self_iff_mem _ _).mp ((e (n + 1)).core.source_invariant j) _).mpr hbsource
    change a (g j (coordinateBit i)) = h j (a (coordinateBit i))
    rw [hstage (n + 1) ⟨_, hgbsource⟩, hstage (n + 1) ⟨_, hbsource⟩]
    exact (e (n + 1)).core.intertwines j ⟨_, hbsource⟩ hgbsource
  let q : CoordinateIntertwiner g h := {
    coordinates := U
    countable_coordinates := Set.countable_iUnion (fun n => (e n).countable_coordinates)
    iso := Φ
    g_invariant := hginv
    h_invariant := hhinv
    intertwines := by
      intro j b hb
      have heq := hinter j b
      change factorAutoExtension U Φ (g j b.val) = h j (factorAutoExtension U Φ b.val) at heq
      rw [factorAutoExtension_apply U Φ ⟨g j b.val, hb⟩,
        factorAutoExtension_apply U Φ b] at heq
      exact heq }
  have hsource₀ : e₀.core.source.carrier ⊆ coordinateFactor U :=
    fun _ hb => (e₀.source_subset hb).mono (Set.subset_iUnion S 0)
  have htarget₀ : e₀.core.target.carrier ⊆ coordinateFactor U :=
    fun _ hb => (e₀.target_subset hb).mono (Set.subset_iUnion S 0)
  refine ⟨q, hseed.trans (Set.subset_iUnion S 0), ?_, ?_, ?_⟩
  · rw [CoordinateIntertwiner.toFactor_source]
    exact hsource₀
  · rw [CoordinateIntertwiner.toFactor_target]
    exact htarget₀
  · intro b hb
    have hbU : b.val ∈ coordinateFactor U := hsource₀ b.property
    rw [q.toFactor_iso_val ⟨b.val, hb⟩ hbU]
    exact hΦ 0 b hbU

end FactorIntertwiner
end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateIntertwiners

section Mod_Scotts_Cohen_LocalEmbeddingConjugacy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local comparison does not require the new generic presentation to be
injective. Paste it with a faithful presentation on a fresh coordinate, use
global conjugacy of the resulting faithful embeddings, and retain the branch
on which it agrees with the original presentation. This produces a nonzero
local comparison below every prescribed nonzero condition, while fixing every
coefficient on which the original presentations agree. -/

namespace Scotts.Cohen

open Set Scotts.Forcing

variable {I β : Type} [Uncountable I] [NontrivialCompleteBooleanAlgebra β]

omit [Uncountable I] in
theorem fresh_mixedHom_injective (j k : CompleteLatticeHom β (Algebra I))
    (hk : Function.Injective k) (s : Set I)
    (hks : ∀ b, Supports s (k b).val) (i : I) (hi : i ∉ s) :
    Function.Injective (mixedHom (coordinateBit i) j k) := by
  apply mixedHom_injective
  intro a b hab
  apply hk
  have hbit : Supports sᶜ ((coordinateBit i)ᶜ).val :=
    (coordinateBit_supported hi).boolean_compl
  apply le_antisymm
  · apply le_of_independent_inf_le s (hks a) (hks b) hbit (compl_coordinateBit_pos i)
    rw [inf_comm, hab]
    exact inf_le_right
  · apply le_of_independent_inf_le s (hks b) (hks a) hbit (compl_coordinateBit_pos i)
    rw [inf_comm, ← hab]
    exact inf_le_right

omit [Uncountable I] in
theorem mixedHom_supported (j k : CompleteLatticeHom β (Algebra I))
    (s : Set I) (hjs : ∀ b, Supports s (j b).val) (hks : ∀ b, Supports s (k b).val)
    (i : I) (b : β) : Supports (insert i s) (mixedHom (coordinateBit i) j k b).val := by
  have hbit : Supports (insert i s) (coordinateBit i).val := coordinateBit_supported (Set.mem_insert i s)
  exact (hbit.inter ((hjs b).mono (Set.subset_insert i s))).boolean_sup
    (hbit.boolean_compl.inter ((hks b).mono (Set.subset_insert i s)))

/-- Noninjective presentations are locally realized by full automorphisms
on a dense set of conditions. Agreement on any common base is retained
globally, not merely below the resulting condition. -/
theorem exists_local_embedding_conjugacy (j k : CompleteLatticeHom β (Algebra I))
    (hk : Function.Injective k) (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ b, Supports s (j b).val) (hkt : ∀ b, Supports t (k b).val)
    (Γ : Algebra I) (hΓ : ⊥ < Γ) :
    ∃ (q : Algebra I) (σ : Algebra I ≃o Algebra I),
      ⊥ < q ∧ q ≤ Γ ∧
      (∀ b, q ⊓ σ (k b) = q ⊓ j b) ∧
      (∀ b, j b = k b → σ (k b) = k b) := by
  obtain ⟨r, hr, hΓr⟩ := exists_countable_support Γ
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal ((s ∪ t) ∪ r) ((hs.union ht).union hr)
  let i := e 0
  have his : i ∉ s ∪ t := fun h => he 0 (Or.inl h)
  have hir : i ∉ r := fun h => he 0 (Or.inr h)
  let p := coordinateBit i
  let m := mixedHom p j k
  have hjst : ∀ b, Supports (s ∪ t) (j b).val := fun b => (hjs b).mono Set.subset_union_left
  have hkst : ∀ b, Supports (s ∪ t) (k b).val := fun b => (hkt b).mono Set.subset_union_right
  have hminj : Function.Injective m := fresh_mixedHom_injective j k hk (s ∪ t) hkst i his
  have hms := mixedHom_supported j k (s ∪ t) hjst hkst i
  obtain ⟨σ, hσ⟩ := exists_conjugating_auto_of_countable_support k m hk hminj
    t (insert i (s ∪ t)) ht ((hs.union ht).insert i) hkt hms
  refine ⟨Γ ⊓ p, σ, (fresh_coordinate_split_positive r Γ hΓr hΓ i hir).1,
    inf_le_left, ?_, ?_⟩
  · intro b
    rw [hσ b, inf_assoc, mixedHom_agrees, ← inf_assoc]
  · intro b hb
    exact (hσ b).trans ((mixedHom_common p j k b hb).trans hb)

end Scotts.Cohen
end Mod_Scotts_Cohen_LocalEmbeddingConjugacy

section Mod_Scotts_Cohen_ProductRelativeReadings
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local readings of full relative product automorphisms on ground countable
Cohen factors. Agreement is on the entire complete factor below one positive
left condition; no global representation by ground automorphisms is asserted. -/

namespace Scotts.Cohen.ProductRelativeReadings

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

variable {I J : Type}

theorem condition_enumeration_join (p : ℕ → Condition J) (hp : Function.Surjective p)
    (b : Algebra J) : b = ⨆ n : {n : ℕ // (p n).value ≤ b}, (p n.val).value := by
  conv_lhs => rw [eq_iSup_conditions b]
  apply le_antisymm
  · apply iSup_le; intro q
    obtain ⟨n, hn⟩ := hp q.val
    apply le_iSup_of_le ⟨n, by simpa only [hn] using q.property⟩
    simpa only [hn] using (le_rfl : q.val.value ≤ q.val.value)
  · apply iSup_le; intro n
    exact le_iSup_of_le ⟨p n.val, n.property⟩ le_rfl

/-- Countable density of the source supplies a common coordinate support for
the whole image, even though the source and image themselves are uncountable. -/
theorem completeHom_countable_support {δ : Type} [NontrivialCompleteBooleanAlgebra δ]
    (e : ℕ → δ) (he : ∀ b : δ, b = ⨆ n : {n : ℕ // e n ≤ b}, e n.val)
    (k : CompleteLatticeHom δ (Algebra I)) :
    ∃ T : Set I, T.Countable ∧ ∀ b, Supports T (k b).val := by
  classical
  choose T hTc hT using fun n => exists_countable_support (k (e n))
  refine ⟨⋃ n, T n, Set.countable_iUnion hTc, fun b => ?_⟩
  rw [he b, map_iSup]
  apply Supports.boolean_iSup
  intro n
  exact (hT n.val).mono (Set.subset_iUnion T n.val)

variable {X : Type} [TopologicalSpace X] [Nonempty X]

noncomputable def restrictedHom (τ : ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) : CompleteLatticeHom (Algebra S) (ProductAlgebra.Algebra X (Set I)) :=
  (CompleteLatticeHom.OrderIso.toCompleteLatticeHom τ.val).comp
    (ProductAlgebra.rightHom.comp (coordinateHom S))

theorem restrictedHom_independent
    (τ : ProductRelativeAutomorphisms.leftFixer X (Set I)) (S : Set I)
    (a : RegularOpens X) (b : Algebra S) (ha : ⊥ < a) (hb : ⊥ < b) :
    ⊥ < ProductAlgebra.leftHom a ⊓ restrictedHom τ S b := by
  have hp : ⊥ < ProductAlgebra.rectangle a (coordinateHom S b) :=
    (ProductAlgebra.rectangle_pos_iff _ _).mpr ⟨ha, (coordinateEmbed_pos_iff S b).mpr hb⟩
  have h := τ.val.strictMono hp
  change τ.val ⊥ < τ.val (ProductAlgebra.leftHom a ⊓ ProductAlgebra.rightHom (coordinateHom S b)) at h
  rw [map_bot, map_inf, τ.property a] at h
  exact h

variable [Uncountable I]

/-- A full relative automorphism has a ground reading on any specified
countable coordinate factor, below one stronger positive base condition.
The reading fixes all coordinates outside a countable enlargement. -/
theorem exists_local_ground_auto {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (τ : ProductRelativeAutomorphisms.leftFixer X (Set I))
    (S : Set I) (hS : S.Countable) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ (T : Set I) (σ : Algebra I ≃o Algebra I), T.Countable ∧ S ⊆ T ∧
        (∀ b : coordinateFactor S,
          ProductAlgebra.leftHom d ⊓ τ.val (ProductAlgebra.rightHom b.val) =
            ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ b.val)) ∧
        (∀ b : coordinateFactor Tᶜ, σ b.val = b.val) := by
  classical
  let : Countable S := hS.to_subtype
  obtain ⟨p, hp⟩ := exists_condition_enumeration (I := S)
  let e : ℕ → Algebra S := fun n => (p n).value
  have he (b : Algebra S) : b = ⨆ n : {n : ℕ // e n ≤ b}, e n.val :=
    condition_enumeration_join p hp b
  obtain ⟨d, hdD, hd, hda, k, hk, hread⟩ := ProductAlgebra.exists_local_embedding hD
    (ccc I) e he (restrictedHom τ S) (restrictedHom_independent τ S) a ha
  obtain ⟨U, hU, hkU⟩ := completeHom_countable_support e he k
  obtain ⟨T, σ, hT, hST, hσ, hrest⟩ := exists_complete_embedding_conjugacy
    (coordinateHom S) k (coordinateHom_injective S) hk S U hS hU
    (fun b => coordinateProjection_preimage_supported S b.val) hkU
  refine ⟨d, hdD, hd, hda, T, σ, hT, Set.subset_union_left.trans hST, ?_, hrest⟩
  intro b
  let c := (coordinateFactorIso S).symm b
  have hc : coordinateHom S c = b.val := coordinateEmbed_factorIso_symm S b
  have hh := hread c
  change ProductAlgebra.leftHom d ⊓ τ.val (ProductAlgebra.rightHom (coordinateHom S c)) =
    ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (k c) at hh
  rw [← hσ c, hc] at hh
  exact hh

omit [Uncountable I] in
/-- The same local reading works simultaneously for every actual forcing name
over the specified factor, without a bound on the name's rank. -/
theorem name_agreement_of_factor_reading
    (τ : ProductRelativeAutomorphisms.leftFixer X (Set I))
    (σ : Algebra I ≃o Algebra I) (S : Set I) (d : RegularOpens X)
    (hread : ∀ b : coordinateFactor S,
      ProductAlgebra.leftHom d ⊓ τ.val (ProductAlgebra.rightHom b.val) =
        ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightHom (σ b.val))
    (x : bSet (Algebra S)) :
    ProductAlgebra.leftHom d ≤
      mapName τ.val (homName (ProductAlgebra.rightHom.comp (coordinateHom S)) x) =ᴮ
        mapName (ProductAlgebra.rightAuto σ)
          (homName (ProductAlgebra.rightHom.comp (coordinateHom S)) x) := by
  rw [← homName_orderIso τ.val, ← homName_orderIso (ProductAlgebra.rightAuto (X := X) σ),
    homName_comp, homName_comp]
  apply homName_eq_of_local_agreement
  intro b
  change ProductAlgebra.leftHom d ⊓ τ.val (ProductAlgebra.rightHom (coordinateHom S b)) =
    ProductAlgebra.leftHom d ⊓ ProductAlgebra.rightAuto σ (ProductAlgebra.rightHom (coordinateHom S b))
  rw [ProductAlgebra.rightAuto_rightHom]
  exact hread ⟨coordinateHom S b, coordinateProjection_preimage_supported S b.val⟩

end Scotts.Cohen.ProductRelativeReadings
end Mod_Scotts_Cohen_ProductRelativeReadings

section Mod_Scotts_Forcing_RealSequenceCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A real coding an externally indexed countable sequence of actual real
names, with literal first-order decoding from ground row graphs. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RealSequenceCodes

open Scotts.Cohen DefinablePreimages

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def rowGraph (n : ℕ) : PSet :=
  .mk ℕ (fun m => PSet.pSet_pair (PSet.ofNat m) (PSet.ofNat (Nat.pair n m)))

theorem pair_mem_rowGraph (n m : ℕ) (y : bSet β) :
    pair (of_nat m) y ∈ᴮ check (rowGraph n) = y =ᴮ of_nat (Nat.pair n m) := by
  classical
  change (⨆ i : ℕ, (⊤ : β) ⊓
    (pair (of_nat m) y =ᴮ check (PSet.pSet_pair (PSet.ofNat i) (PSet.ofNat (Nat.pair n i))))) = _
  simp only [top_inf_eq]
  apply le_antisymm
  · apply iSup_le; intro i
    have he : (pair (of_nat m) y =ᴮ
        check (PSet.pSet_pair (PSet.ofNat i) (PSet.ofNat (Nat.pair n i)))) ≤
        pair (of_nat m) y =ᴮ pair (of_nat i) (of_nat (Nat.pair n i)) :=
      bv_trans le_rfl check_pset_pair
    by_cases hi : m = i
    · subst i; exact he.trans eq_of_eq_pair_right
    · have hz := he.trans eq_of_eq_pair_left
      rw [of_nat_inj' hi] at hz
      exact hz.trans bot_le
  · apply le_iSup_of_le m
    exact bv_trans (pair_congr bv_refl le_rfl) (bv_symm check_pset_pair)

theorem lookup_rowGraph (n m : ℕ) (r : bSet β) :
    lookup (check (rowGraph n)) r (of_nat m) = of_nat (Nat.pair n m) ∈ᴮ r := by
  unfold lookup
  simp only [pair_mem_rowGraph]
  apply le_antisymm
  · apply iSup_le; intro y
    exact B_ext_mem_left y (of_nat (Nat.pair n m))
  · exact le_iSup_of_le (of_nat (Nat.pair n m)) (le_inf bv_refl le_rfl)

theorem preimage_rowGraph_bits (n m : ℕ) (r : bSet β) :
    nameBits (DefinablePreimages.preimage omega (check (rowGraph n)) r) m = nameBits r (Nat.pair n m) := by
  unfold nameBits
  rw [DefinablePreimages.mem_preimage, lookup_rowGraph]
  have hm : (of_nat m : bSet β) ∈ᴮ omega = ⊤ := top_le_iff.mp of_nat_mem_omega
  rw [hm, top_inf_eq]

noncomputable def combined (r : ℕ → bSet β) : bSet β :=
  realName (fun k => nameBits (r (Nat.unpair k).1) (Nat.unpair k).2)

theorem combined_subset_omega (r : ℕ → bSet β) : (⊤ : β) ≤ combined r ⊆ᴮ omega :=
  realName_subset_omega _

theorem combined_bits (r : ℕ → bSet β) (n m : ℕ) :
    nameBits (combined r) (Nat.pair n m) = nameBits (r n) m := by
  simp only [combined, nameBits_realName, Nat.unpair_pair]

theorem preimage_combined (r : ℕ → bSet β) {Γ : β}
    (hr : ∀ n, Γ ≤ r n ⊆ᴮ omega) (n : ℕ) :
    Γ ≤ r n =ᴮ DefinablePreimages.preimage omega (check (rowGraph n)) (combined r) := by
  have he : nameBits (DefinablePreimages.preimage omega (check (rowGraph n)) (combined r)) = nameBits (r n) := by
    funext m
    rw [preimage_rowGraph_bits, combined_bits]
  have hpre : (⊤ : β) ≤ DefinablePreimages.preimage omega (check (rowGraph n)) (combined r) ⊆ᴮ omega :=
    comprehend_subset _
  have hp := eq_realName_of_subset_omega (le_top.trans hpre : Γ ≤ _)
  rw [he] at hp
  exact bv_trans (eq_realName_of_subset_omega (hr n)) (bv_symm hp)

/-- Each row is uniquely definable from the single coding real and a ground
set graph; no informal definability of an external coding function is assumed. -/
theorem rows_groundReal_definable (r : ℕ → bSet β) {Γ : β}
    (hr : ∀ n, Γ ≤ r n ⊆ᴮ omega) (n : ℕ) :
    Γ ≤ GroundStructure.pureGroundRealValue (combined r) (r n) := by
  exact bv_rw' (preimage_combined r hr n)
    (h_congr := GroundStructure.pureGroundRealValue_ext (combined r))
    (H_new := le_top.trans (preimage_groundReal_definable (combined r) PSet.omega (rowGraph n)))

end Scotts.Forcing.RealSequenceCodes
end Mod_Scotts_Forcing_RealSequenceCodes

section Mod_Scotts_FOL_ScottCH
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The explicit CH clause and the exact remaining Boolean forcing target. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.FOL.ScottStatement

theorem cardinal_omega : Cardinal.mk (ZFSet.omega : ZFSet.{0}) = Cardinal.aleph0 := by
  simpa using Scotts.Arithmetic.NaturalNumbers.equiv.{0}.lift_cardinal_eq.symm

theorem set_card_omega : (ZFSet.omega : ZFSet.{0}).card = Cardinal.aleph0 := by
  apply Cardinal.lift_inj.{0, 1}.mp
  simpa only [Cardinal.lift_aleph0, ← ZFSet.cardinalMk_coe_sort] using cardinal_omega

theorem cardinal_powerset_omega :
    Cardinal.mk (ZFSet.powerset (ZFSet.omega : ZFSet.{0})) = Cardinal.continuum := by
  rw [ZFSet.cardinalMk_coe_sort, ZFSet.card_powerset, set_card_omega]
  exact Cardinal.lift_continuum

theorem chSentence_realize_iff :
    (ZFSet.{0} ⊨ chSentence) ↔ Cardinal.continuum.{0} = Cardinal.aleph 1 := by
  rw [sentence_realize_env chSentence (default : Empty → ZFSet.{0})]
  rw [Formula.Realize, chSentence, Composition.predicateF_realize_env]
  have hv (e : Empty → ZFSet.{0}) (xs : Fin 0 → ZFSet.{0}) :
      (fun i : Fin 1 => (![powT omT] i 0).realize (Sum.elim e xs)) =
      ![ZFSet.powerset ZFSet.omega] := by
    funext i; fin_cases i; rfl
  rw [hv, SetCardinality.sizeAlephOneFormula_realize_iff, cardinal_powerset_omega]
  simpa using (Cardinal.lift_inj.{0, 1} (a := Cardinal.continuum) (b := Cardinal.aleph 1))

theorem scottCHSentence_realize_iff :
    (ZFSet.{0} ⊨ scottCHSentence) ↔
      Cardinal.continuum.{0} = Cardinal.aleph 1 ∧ SemanticStatement := by
  rw [scottCHSentence, Sentence.realize_inf, chSentence_realize_iff,
    scottSentence_realize_iff]

open Fol in
/-- This is the exact remaining hypothesis, not an assertion that it has been proved. -/
theorem consistency_of_forces_scott {β : Type} [NontrivialCompleteBooleanAlgebra β]
    (h : ⊤ ⊩[V β] tr scottSentence) :
    (Erdos501.FOL.ZFC ∪ {scottSentence}).IsSatisfiable :=
  Scotts.FOL.isSatisfiable_of_forces h

open Fol in
/-- The strengthened target includes the explicit internal CH clause. -/
theorem consistency_of_forces_scottCH {β : Type} [NontrivialCompleteBooleanAlgebra β]
    (h : ⊤ ⊩[V β] tr scottCHSentence) :
    (Erdos501.FOL.ZFC ∪ {scottCHSentence}).IsSatisfiable :=
  Scotts.FOL.isSatisfiable_of_forces h

end Scotts.FOL.ScottStatement
end Mod_Scotts_FOL_ScottCH


