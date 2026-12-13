-- Prove2me | Definitions.hex_91.hex_82.Def_COAICombinatoricsMatroidCountingCommonBasesZ2
-- name    : COAICombinatoricsMatroidCountingCommonBasesZ2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T03:15:19.805499+00:00
-- url     : https://prove2.me/theorems/91821d11-87f0-59b8-ba02-43c083f4cba7
-- title:
--   Contingency COAICombinatoricsMatroidCountingCommonBasesZ2
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap). CommonBases chunk Z2 (tactic macros expanded).

import Mathlib
import Definitions.hex_37.hex_30.Def_COAICombinatoricsMatroidCountingCommonBasesY2

namespace OAI

namespace CommonBasesFPRAS

namespace MachineCode

open Expression
open scoped Classical
namespace Effect
lemma oracleSafe_hitStep {a : DataType} (step : Effect a a) (test : Expression a .bool)
    (Q : OraclePredicate a) (hs : OracleSafe step (bankScope Q)) (ht : Controlled test)
    (g : SizePolynomial) (hw : ∀ n O S x,Q n O S x → width x≤g.eval S) :
    OracleSafe (hitStepCode step test) (bankScope (fun n O S x => Q n O S x.1)) := by
  let W : SizePolynomial := .add (.mul (.constant 2) g) (.constant 2)
  have hw' : ∀ n O S x,Q n O S x.1 → width (a:=.prod a .bool) x≤W.eval S := by
    intro n O S x hx
    have hh := hw n O S x.1 hx
    rw [width_pair (a:=a) (b:=.bool),width_bool]
    dsimp [W,SizePolynomial.eval]
    omega
  unfold hitStepCode
  apply oracleSafe_choose _ _ _ _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn)
  · apply oracleSafe_mapControlled _ _ _ _ (by repeat first
                                                 | assumption
                                                 | exact controlled_atomic _ trivial
                                                 | exact controlled_wordRange
                                                 | exact controlled_boolNot
                                                 | exact controlled_boolAnd
                                                 | exact controlled_boolOr
                                                 | exact controlled_natEqual
                                                 | exact controlled_natEqZero
                                                 | exact controlled_natSub
                                                 | exact controlled_natDiv
                                                 | exact controlled_natMod
                                                 | exact controlled_natDivRem
                                                 | exact controlled_swap
                                                 | exact controlled_listLength
                                                 | exact controlled_wordLength
                                                 | exact controlled_fromList
                                                 | exact controlled_listReverse
                                                 | exact controlled_listAppend
                                                 | exact controlled_productCode
                                                 | exact controlled_wordGet
                                                 | exact controlled_wordNot
                                                 | exact controlled_wordCount
                                                 | exact controlled_deficiency
                                                 | exact controlled_listAll
                                                 | exact controlled_splitAt
                                                 | exact controlled_take
                                                 | exact controlled_drop
                                                 | exact controlled_headD
                                                 | exact controlled_getD
                                                 | exact controlled_normalizeRat
                                                 | exact controlled_ratAdd
                                                 | exact controlled_ratMul
                                                 | exact controlled_ratDiv
                                                 | exact controlled_ratLess
                                                 | exact controlled_ratMinOne
                                                 | exact controlled_ratSum
                                                 | exact controlled_ratProduct
                                                 | apply controlled_mapWith
                                                 | apply controlled_filterWith
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn
                                                 | apply controlled_applyIf
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_applyIf
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn)
    exact oracleSafe_precompose fst step _ Q
      (oracleSafe_controlled _ (by repeat first
                                     | assumption
                                     | exact controlled_atomic _ trivial
                                     | exact controlled_wordRange
                                     | exact controlled_boolNot
                                     | exact controlled_boolAnd
                                     | exact controlled_boolOr
                                     | exact controlled_natEqual
                                     | exact controlled_natEqZero
                                     | exact controlled_natSub
                                     | exact controlled_natDiv
                                     | exact controlled_natMod
                                     | exact controlled_natDivRem
                                     | exact controlled_swap
                                     | exact controlled_listLength
                                     | exact controlled_wordLength
                                     | exact controlled_fromList
                                     | exact controlled_listReverse
                                     | exact controlled_listAppend
                                     | exact controlled_productCode
                                     | exact controlled_wordGet
                                     | exact controlled_wordNot
                                     | exact controlled_wordCount
                                     | exact controlled_deficiency
                                     | exact controlled_listAll
                                     | exact controlled_splitAt
                                     | exact controlled_take
                                     | exact controlled_drop
                                     | exact controlled_headD
                                     | exact controlled_getD
                                     | exact controlled_normalizeRat
                                     | exact controlled_ratAdd
                                     | exact controlled_ratMul
                                     | exact controlled_ratDiv
                                     | exact controlled_ratLess
                                     | exact controlled_ratMinOne
                                     | exact controlled_ratSum
                                     | exact controlled_ratProduct
                                     | apply controlled_mapWith
                                     | apply controlled_filterWith
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn
                                     | apply controlled_applyIf
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_applyIf
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn) _ W hw') hs
      (by intro n O S x hx y hy; cases hy; exact hx)
  · exact oracleSafe_pure ident _ (oracleSafe_controlled _ (by repeat first
                                                                 | assumption
                                                                 | exact controlled_atomic _ trivial
                                                                 | exact controlled_wordRange
                                                                 | exact controlled_boolNot
                                                                 | exact controlled_boolAnd
                                                                 | exact controlled_boolOr
                                                                 | exact controlled_natEqual
                                                                 | exact controlled_natEqZero
                                                                 | exact controlled_natSub
                                                                 | exact controlled_natDiv
                                                                 | exact controlled_natMod
                                                                 | exact controlled_natDivRem
                                                                 | exact controlled_swap
                                                                 | exact controlled_listLength
                                                                 | exact controlled_wordLength
                                                                 | exact controlled_fromList
                                                                 | exact controlled_listReverse
                                                                 | exact controlled_listAppend
                                                                 | exact controlled_productCode
                                                                 | exact controlled_wordGet
                                                                 | exact controlled_wordNot
                                                                 | exact controlled_wordCount
                                                                 | exact controlled_deficiency
                                                                 | exact controlled_listAll
                                                                 | exact controlled_splitAt
                                                                 | exact controlled_take
                                                                 | exact controlled_drop
                                                                 | exact controlled_headD
                                                                 | exact controlled_getD
                                                                 | exact controlled_normalizeRat
                                                                 | exact controlled_ratAdd
                                                                 | exact controlled_ratMul
                                                                 | exact controlled_ratDiv
                                                                 | exact controlled_ratLess
                                                                 | exact controlled_ratMinOne
                                                                 | exact controlled_ratSum
                                                                 | exact controlled_ratProduct
                                                                 | apply controlled_mapWith
                                                                 | apply controlled_filterWith
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn) _ W hw')

abbrev SearchData := DataType.prod WeightInput .bool
def searchScope : OraclePredicate SearchData := fun n O S x => weightScope n O S x.1
def searchInputScope : OraclePredicate (.prod .nat SearchData) := fun n O S x =>
  x.1≤S+1 ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ j,j≤S ∧ ∃ u : SearchState (ChainIndex (pairedSlots n)) (plainPredicate (pairedSlots n)),
      x.2=searchEncode (m.weightValue h j) u
lemma searchScope_width : ∀ n O S x,searchScope n O S x → width x≤(sourceWidthPoly 202).eval S := by
  intro n O S x hx
  have hh := weightScope_width n O S x.1 hx
  rw [eval_sourceWidthPoly] at hh ⊢
  rw [width_pair (a:=WeightInput) (b:=.bool),width_bool]
  have hp : 1≤(S+1)^3 := (Nat.succ_le_succ (Nat.zero_le S)).trans (Nat.le_self_pow (by decide) _)
  omega
lemma searchEncode_scope {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (h : m.Hist) (hh : h.length≤S) (j : ℕ) (hj : j≤S)
    (u : SearchState (ChainIndex (pairedSlots n)) (plainPredicate (pairedSlots n))) :
    searchScope n O S (searchEncode (m.weightValue h j) u) := by
  cases u with
  | inl x => exact ⟨m,hm,h,hh,j,hj,x,rfl⟩
  | inr x => exact ⟨m,hm,h,hh,j,hj,x.val,rfl⟩
lemma safe_repeatHit : OracleSafe
    (repeatCode (hitStepCode (withContext storedStepCode) (snd >>> Expression.plainCode)))
    (bankScope searchInputScope) := by
  have hs : OracleSafe (withContext storedStepCode) (bankScope weightScope) :=
    oracleSafe_withContext storedStepCode _ safe_storedStep
  apply oracleSafe_repeat_law _ searchInputScope searchScope
    (oracleSafe_hitStep _ _ weightScope hs (by repeat first
                                                 | assumption
                                                 | exact controlled_atomic _ trivial
                                                 | exact controlled_wordRange
                                                 | exact controlled_boolNot
                                                 | exact controlled_boolAnd
                                                 | exact controlled_boolOr
                                                 | exact controlled_natEqual
                                                 | exact controlled_natEqZero
                                                 | exact controlled_natSub
                                                 | exact controlled_natDiv
                                                 | exact controlled_natMod
                                                 | exact controlled_natDivRem
                                                 | exact controlled_swap
                                                 | exact controlled_listLength
                                                 | exact controlled_wordLength
                                                 | exact controlled_fromList
                                                 | exact controlled_listReverse
                                                 | exact controlled_listAppend
                                                 | exact controlled_productCode
                                                 | exact controlled_wordGet
                                                 | exact controlled_wordNot
                                                 | exact controlled_wordCount
                                                 | exact controlled_deficiency
                                                 | exact controlled_listAll
                                                 | exact controlled_splitAt
                                                 | exact controlled_take
                                                 | exact controlled_drop
                                                 | exact controlled_headD
                                                 | exact controlled_getD
                                                 | exact controlled_normalizeRat
                                                 | exact controlled_ratAdd
                                                 | exact controlled_ratMul
                                                 | exact controlled_ratDiv
                                                 | exact controlled_ratLess
                                                 | exact controlled_ratMinOne
                                                 | exact controlled_ratSum
                                                 | exact controlled_ratProduct
                                                 | apply controlled_mapWith
                                                 | apply controlled_filterWith
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn
                                                 | apply controlled_applyIf
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_applyIf
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn) _ weightScope_width) (sourceWidthPoly 204)
  · intro n O S k x hx
    obtain ⟨hk,m,hm,h,hh,j,hj,u,rfl⟩ := hx
    have hw := searchScope_width n O S _ (searchEncode_scope m S hm h hh j hj u)
    rw [eval_sourceWidthPoly] at hw ⊢
    have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
    have harith : ∀ (k v T P : ℕ), k≤T → T≤P → v≤202*P → k+v≤204*P := by intros; omega
    exact harith k _ (S+1) _ hk hp hw
  · intro n O S k x hx l hl
    obtain ⟨hk,m,hm,h,hh,j,hj,u,rfl⟩ := hx
    let f := canonicalStepTree n m.positive m.rank O m.samples h j
    let e := m.weightValue h j
    let P := plainPredicate (pairedSlots n)
    refine ⟨SearchState (ChainIndex (pairedSlots n)) P,searchEncode e,
      treeRepeat (searchStep f P) l u,?_,?_⟩
    · apply law_repeat O _ _ _ _ l u
      exact law_hitStep O (withContext storedStepCode) _ e f P
        (fun T => law_withContext O storedStepCode _ (m.weightContext h j) _ _
          (storedStepCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂ m.rank m.samples h j m.positive T))
        (fun T => MachineCode.plainCode_source O T.val)
    · apply DrawTree.all_of_forall
      intro v
      have hv := searchEncode_scope m S hm h hh j hj v
      refine ⟨?_,hv⟩
      have hw := searchScope_width n O S _ hv
      rw [eval_sourceWidthPoly] at hw ⊢
      exact hw.trans (Nat.mul_le_mul_right _ (by decide : 202≤204))

def traceScope : OraclePredicate (.prod .nat WeightInput) := fun n O S x =>
  x.1≤S+1 ∧ weightScope n O S x.2
lemma traceScope_width : ∀ n O S x,traceScope n O S x → width x≤(sourceWidthPoly 110).eval S := by
  intro n O S x hx
  have hk := (bits_length_le_value x.1).trans hx.1
  have hh := weightScope_width n O S x.2 hx.2
  rw [eval_sourceWidthPoly] at hh ⊢
  rw [width_pair (a:=.nat) (b:=WeightInput),width_nat]
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
lemma safe_trace : OracleSafe traceCode (bankScope traceScope) := by
  unfold traceCode
  apply oracleSafe_mapControlled _ _ _ _ (by repeat first
                                               | assumption
                                               | exact controlled_atomic _ trivial
                                               | exact controlled_wordRange
                                               | exact controlled_boolNot
                                               | exact controlled_boolAnd
                                               | exact controlled_boolOr
                                               | exact controlled_natEqual
                                               | exact controlled_natEqZero
                                               | exact controlled_natSub
                                               | exact controlled_natDiv
                                               | exact controlled_natMod
                                               | exact controlled_natDivRem
                                               | exact controlled_swap
                                               | exact controlled_listLength
                                               | exact controlled_wordLength
                                               | exact controlled_fromList
                                               | exact controlled_listReverse
                                               | exact controlled_listAppend
                                               | exact controlled_productCode
                                               | exact controlled_wordGet
                                               | exact controlled_wordNot
                                               | exact controlled_wordCount
                                               | exact controlled_deficiency
                                               | exact controlled_listAll
                                               | exact controlled_splitAt
                                               | exact controlled_take
                                               | exact controlled_drop
                                               | exact controlled_headD
                                               | exact controlled_getD
                                               | exact controlled_normalizeRat
                                               | exact controlled_ratAdd
                                               | exact controlled_ratMul
                                               | exact controlled_ratDiv
                                               | exact controlled_ratLess
                                               | exact controlled_ratMinOne
                                               | exact controlled_ratSum
                                               | exact controlled_ratProduct
                                               | apply controlled_mapWith
                                               | apply controlled_filterWith
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
                                               | apply controlled_applyIf
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_applyIf
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn)
  unfold hittingCode
  apply oracleSafe_precompose _ _ traceScope searchInputScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ traceScope_width)
    (oracleSafe_mapControlled _ _ _ safe_repeatHit (by unfold hitFinish; repeat first
                                                                           | assumption
                                                                           | exact controlled_atomic _ trivial
                                                                           | exact controlled_wordRange
                                                                           | exact controlled_boolNot
                                                                           | exact controlled_boolAnd
                                                                           | exact controlled_boolOr
                                                                           | exact controlled_natEqual
                                                                           | exact controlled_natEqZero
                                                                           | exact controlled_natSub
                                                                           | exact controlled_natDiv
                                                                           | exact controlled_natMod
                                                                           | exact controlled_natDivRem
                                                                           | exact controlled_swap
                                                                           | exact controlled_listLength
                                                                           | exact controlled_wordLength
                                                                           | exact controlled_fromList
                                                                           | exact controlled_listReverse
                                                                           | exact controlled_listAppend
                                                                           | exact controlled_productCode
                                                                           | exact controlled_wordGet
                                                                           | exact controlled_wordNot
                                                                           | exact controlled_wordCount
                                                                           | exact controlled_deficiency
                                                                           | exact controlled_listAll
                                                                           | exact controlled_splitAt
                                                                           | exact controlled_take
                                                                           | exact controlled_drop
                                                                           | exact controlled_headD
                                                                           | exact controlled_getD
                                                                           | exact controlled_normalizeRat
                                                                           | exact controlled_ratAdd
                                                                           | exact controlled_ratMul
                                                                           | exact controlled_ratDiv
                                                                           | exact controlled_ratLess
                                                                           | exact controlled_ratMinOne
                                                                           | exact controlled_ratSum
                                                                           | exact controlled_ratProduct
                                                                           | apply controlled_mapWith
                                                                           | apply controlled_filterWith
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn))
  intro n O S x hx y hy
  have he : (x.1,(x.2,false))=y := Option.some.inj hy
  subst y
  obtain ⟨m,hm,h,hh,j,hj,T,he⟩ := hx.2
  exact ⟨hx.1,m,hm,h,hh,j,hj,Sum.inl T,by rw [he]; rfl⟩
end Effect

open Expression
lemma attr_rangeCode : AttrSafe rangeCode (fun S k => k≤S) :=
  polySafe_mono rangeCode polySafe_rangeCode (by intro S k hk; exact hk.2)
lemma attr_powCode : AttrSafe powCode (fun S x => x.2≤S) := by
  apply polySafe_mono powCode polySafe_powCode
  intro S x hx
  exact ⟨(width_fst (a:=.nat) (b:=.nat) x).trans hx.1,hx.2⟩
lemma attr_paddedBits : AttrSafe paddedBitsCode (fun S x => x.1≤S) := by
  unfold paddedBitsCode
  apply attrSafe_post
  · apply attrSafe_both
    · apply attrSafe_pull fst rangeCode _ _ (by repeat first
                                                  | assumption
                                                  | exact controlled_atomic _ trivial
                                                  | exact controlled_wordRange
                                                  | exact controlled_boolNot
                                                  | exact controlled_boolAnd
                                                  | exact controlled_boolOr
                                                  | exact controlled_natEqual
                                                  | exact controlled_natEqZero
                                                  | exact controlled_natSub
                                                  | exact controlled_natDiv
                                                  | exact controlled_natMod
                                                  | exact controlled_natDivRem
                                                  | exact controlled_swap
                                                  | exact controlled_listLength
                                                  | exact controlled_wordLength
                                                  | exact controlled_fromList
                                                  | exact controlled_listReverse
                                                  | exact controlled_listAppend
                                                  | exact controlled_productCode
                                                  | exact controlled_wordGet
                                                  | exact controlled_wordNot
                                                  | exact controlled_wordCount
                                                  | exact controlled_deficiency
                                                  | exact controlled_listAll
                                                  | exact controlled_splitAt
                                                  | exact controlled_take
                                                  | exact controlled_drop
                                                  | exact controlled_headD
                                                  | exact controlled_getD
                                                  | exact controlled_normalizeRat
                                                  | exact controlled_ratAdd
                                                  | exact controlled_ratMul
                                                  | exact controlled_ratDiv
                                                  | exact controlled_ratLess
                                                  | exact controlled_ratMinOne
                                                  | exact controlled_ratSum
                                                  | exact controlled_ratProduct
                                                  | apply controlled_mapWith
                                                  | apply controlled_filterWith
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
                                                  | apply controlled_applyIf
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_applyIf
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn) attr_rangeCode
        (fun S T h k hk => hk.trans h)
      intro n O S x hx y hy
      cases hy; exact hx
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | exact controlled_wordRange
      | exact controlled_boolNot
      | exact controlled_boolAnd
      | exact controlled_boolOr
      | exact controlled_natEqual
      | exact controlled_natEqZero
      | exact controlled_natSub
      | exact controlled_natDiv
      | exact controlled_natMod
      | exact controlled_natDivRem
      | exact controlled_swap
      | exact controlled_listLength
      | exact controlled_wordLength
      | exact controlled_fromList
      | exact controlled_listReverse
      | exact controlled_listAppend
      | exact controlled_productCode
      | exact controlled_wordGet
      | exact controlled_wordNot
      | exact controlled_wordCount
      | exact controlled_deficiency
      | exact controlled_listAll
      | exact controlled_splitAt
      | exact controlled_take
      | exact controlled_drop
      | exact controlled_headD
      | exact controlled_getD
      | exact controlled_normalizeRat
      | exact controlled_ratAdd
      | exact controlled_ratMul
      | exact controlled_ratDiv
      | exact controlled_ratLess
      | exact controlled_ratMinOne
      | exact controlled_ratSum
      | exact controlled_ratProduct
      | apply controlled_mapWith
      | apply controlled_filterWith
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
      | apply controlled_applyIf
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_applyIf
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
lemma attr_plainDecode : AttrSafe plainDecodeCode (fun S x => x.1≤S) := by
  unfold plainDecodeCode
  exact attrSafe_post _ _ _ attr_paddedBits (by repeat first
                                                  | assumption
                                                  | exact controlled_atomic _ trivial
                                                  | exact controlled_wordRange
                                                  | exact controlled_boolNot
                                                  | exact controlled_boolAnd
                                                  | exact controlled_boolOr
                                                  | exact controlled_natEqual
                                                  | exact controlled_natEqZero
                                                  | exact controlled_natSub
                                                  | exact controlled_natDiv
                                                  | exact controlled_natMod
                                                  | exact controlled_natDivRem
                                                  | exact controlled_swap
                                                  | exact controlled_listLength
                                                  | exact controlled_wordLength
                                                  | exact controlled_fromList
                                                  | exact controlled_listReverse
                                                  | exact controlled_listAppend
                                                  | exact controlled_productCode
                                                  | exact controlled_wordGet
                                                  | exact controlled_wordNot
                                                  | exact controlled_wordCount
                                                  | exact controlled_deficiency
                                                  | exact controlled_listAll
                                                  | exact controlled_splitAt
                                                  | exact controlled_take
                                                  | exact controlled_drop
                                                  | exact controlled_headD
                                                  | exact controlled_getD
                                                  | exact controlled_normalizeRat
                                                  | exact controlled_ratAdd
                                                  | exact controlled_ratMul
                                                  | exact controlled_ratDiv
                                                  | exact controlled_ratLess
                                                  | exact controlled_ratMinOne
                                                  | exact controlled_ratSum
                                                  | exact controlled_ratProduct
                                                  | apply controlled_mapWith
                                                  | apply controlled_filterWith
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
                                                  | apply controlled_applyIf
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_applyIf
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn)
namespace Effect
lemma attr_plain : EffectSafe plainCode (fun S x => x≤S) := by
  unfold plainCode
  apply attr_letIn (a:=.nat) (b:=.nat) (c:=StateData) _ _
    (fun (S : ℕ) (x : ℕ) => x≤S) (fun (S : ℕ) (x : ℕ × ℕ) => x.1≤S)
    (fun S T h x hx => hx.trans h)
  · apply attr_preControlled _ _ _ (fun S T h x hx => hx.trans h) _ controlled_draw
    apply attrSafe_pull _ powCode _ _ (by repeat first
                                            | assumption
                                            | exact controlled_atomic _ trivial
                                            | exact controlled_wordRange
                                            | exact controlled_boolNot
                                            | exact controlled_boolAnd
                                            | exact controlled_boolOr
                                            | exact controlled_natEqual
                                            | exact controlled_natEqZero
                                            | exact controlled_natSub
                                            | exact controlled_natDiv
                                            | exact controlled_natMod
                                            | exact controlled_natDivRem
                                            | exact controlled_swap
                                            | exact controlled_listLength
                                            | exact controlled_wordLength
                                            | exact controlled_fromList
                                            | exact controlled_listReverse
                                            | exact controlled_listAppend
                                            | exact controlled_productCode
                                            | exact controlled_wordGet
                                            | exact controlled_wordNot
                                            | exact controlled_wordCount
                                            | exact controlled_deficiency
                                            | exact controlled_listAll
                                            | exact controlled_splitAt
                                            | exact controlled_take
                                            | exact controlled_drop
                                            | exact controlled_headD
                                            | exact controlled_getD
                                            | exact controlled_normalizeRat
                                            | exact controlled_ratAdd
                                            | exact controlled_ratMul
                                            | exact controlled_ratDiv
                                            | exact controlled_ratLess
                                            | exact controlled_ratMinOne
                                            | exact controlled_ratSum
                                            | exact controlled_ratProduct
                                            | apply controlled_mapWith
                                            | apply controlled_filterWith
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn
                                            | apply controlled_applyIf
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_applyIf
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn) attr_powCode
      (fun S T h x hx => hx.trans h)
    intro n O S x hx y hy
    cases hy
    exact hx
  · exact attr_pure plainDecodeCode _ (fun S T h x hx => hx.trans h) attr_plainDecode
  · intro S x y hx
    exact hx
lemma safe_plain : OracleSafe plainCode (bankScope (fun _ _ S x => x≤S)) := by
  apply oracleSafe_effectAttr plainCode _ (fun S T h x hx => hx.trans h) attr_plain _ .input
  · intro n O S x hx
    exact (bits_length_le_value x).trans hx
  · intros; assumption
end Effect

open Expression
open scoped Classical
namespace SamplerModel
lemma Bounded.mono {n : ℕ} {O : IndependenceOracle n} {m : SamplerModel n O}
    {S T : ℕ} (hm : m.Bounded S) (h : S≤T) : m.Bounded T :=
  ⟨hm.1.trans h,hm.2.1.trans h,hm.2.2.1.trans h,hm.2.2.2.1.trans h,
    hm.2.2.2.2.1.trans h,hm.2.2.2.2.2.trans h⟩
end SamplerModel
namespace Effect
def restartScope : OraclePredicate RestartState := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ j,j≤S ∧ ∃ x : PlainIndex (pairedSlots n),z=m.restartValue h j x
lemma restartScope_width : ∀ n O S z,restartScope n O S z → width z≤(sourceWidthPoly 200).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
  rw [eval_sourceWidthPoly]
  exact m.width_restartValue S hm h hh j hj x
lemma safe_traceAt : OracleSafe traceAtCode (bankScope restartScope) := by
  unfold traceAtCode
  apply oracleSafe_precompose traceAtPrep traceCode restartScope traceScope
    (oracleSafe_controlled _ (by unfold traceAtPrep; repeat first
                                                       | assumption
                                                       | exact controlled_atomic _ trivial
                                                       | exact controlled_wordRange
                                                       | exact controlled_boolNot
                                                       | exact controlled_boolAnd
                                                       | exact controlled_boolOr
                                                       | exact controlled_natEqual
                                                       | exact controlled_natEqZero
                                                       | exact controlled_natSub
                                                       | exact controlled_natDiv
                                                       | exact controlled_natMod
                                                       | exact controlled_natDivRem
                                                       | exact controlled_swap
                                                       | exact controlled_listLength
                                                       | exact controlled_wordLength
                                                       | exact controlled_fromList
                                                       | exact controlled_listReverse
                                                       | exact controlled_listAppend
                                                       | exact controlled_productCode
                                                       | exact controlled_wordGet
                                                       | exact controlled_wordNot
                                                       | exact controlled_wordCount
                                                       | exact controlled_deficiency
                                                       | exact controlled_listAll
                                                       | exact controlled_splitAt
                                                       | exact controlled_take
                                                       | exact controlled_drop
                                                       | exact controlled_headD
                                                       | exact controlled_getD
                                                       | exact controlled_normalizeRat
                                                       | exact controlled_ratAdd
                                                       | exact controlled_ratMul
                                                       | exact controlled_ratDiv
                                                       | exact controlled_ratLess
                                                       | exact controlled_ratMinOne
                                                       | exact controlled_ratSum
                                                       | exact controlled_ratProduct
                                                       | apply controlled_mapWith
                                                       | apply controlled_filterWith
                                                       | apply controlled_onLeft
                                                       | apply controlled_onRight
                                                       | apply controlled_letIn
                                                       | apply controlled_applyIf
                                                       | apply controlled_compose
                                                       | apply controlled_both
                                                       | apply controlled_branch
                                                       | apply controlled_compose
                                                       | apply controlled_both
                                                       | apply controlled_branch
                                                       | apply controlled_applyIf
                                                       | apply controlled_onLeft
                                                       | apply controlled_onRight
                                                       | apply controlled_letIn) _ _ restartScope_width) safe_trace
  intro n O S z hz y hy
  obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
  have he : (m.cap+1,m.weightValue h j x.val)=y := Option.some.inj hy
  subst y
  exact ⟨Nat.add_le_add_right hm.2.2.2.2.1 1,m,hm,h,hh,j,hj,x.val,rfl⟩

def traceRepeatScope : OraclePredicate (.prod .nat (Optional RestartState)) := fun n O S z =>
  z.1≤S ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ j,j≤S ∧ ∃ x : PlainIndex (pairedSlots n),z.2=optionEncode (m.restartValue h j) (some x)
def restartOptWidth : SizePolynomial :=
  .add (sourceWidthPoly 200) (.constant (width (zeroValue RestartState)+3))
lemma restartOptWidth_bound {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (h : m.Hist) (hh : h.length≤S) (j : ℕ) (hj : j≤S)
    (v : Option (PlainIndex (pairedSlots n))) :
    width (optionEncode (m.restartValue h j) v)≤restartOptWidth.eval S := by
  have hw := width_optionEncode (m.restartValue h j) v ((sourceWidthPoly 200).eval S)
    (fun x => by rw [eval_sourceWidthPoly]; exact m.width_restartValue S hm h hh j hj x)
  change _ ≤ (sourceWidthPoly 200).eval S + (width (zeroValue RestartState)+3)
  omega
lemma safe_repeatTrace : OracleSafe (repeatCode (optionContinue (withOptionContext traceAtCode)))
    (bankScope traceRepeatScope) := by
  apply oracleSafe_repeat_law _ traceRepeatScope (optionScope restartScope)
    (oracleSafe_optionContinue _ _ (oracleSafe_withOptionContext _ _ safe_traceAt))
    (.add .input restartOptWidth)
  · intro n O S k z hz
    obtain ⟨hk,m,hm,h,hh,j,hj,x,rfl⟩ := hz
    exact Nat.add_le_add hk (restartOptWidth_bound m S hm h hh j hj _)
  · intro n O S k z hz l hl
    obtain ⟨hk,m,hm,h,hh,j,hj,x,rfl⟩ := hz
    let e := m.restartValue h j
    let f := canonicalTraceTree n m.positive m.rank O m.samples h j m.cap
    let F : Option (PlainIndex (pairedSlots n)) → DrawTree (Option (PlainIndex (pairedSlots n))) :=
      fun u => match u with | none => .leaf none | some y => f y
    refine ⟨Option (PlainIndex (pairedSlots n)),optionEncode e,treeRepeat F l (some x),?_,?_⟩
    · apply law_repeat O _ _ F _ l (some x)
      intro u
      change RealizesLaw O (optionContinue (withOptionContext traceAtCode)) (optionEncode e)
        (optionEncode e u) (match u with | none => .leaf none | some y => f y)
      cases u <;> exact law_optionContinue O (withOptionContext traceAtCode) e e f _ (fun y =>
        law_withOptionContext O traceAtCode (fun x : PlainIndex (pairedSlots n) => stateEncode x.val.val)
          (m.restartContext h,j) (stateEncode y.val.val) (f y)
          (traceAtCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
            m.rank m.samples m.phases h m.positive m.cap j y))
    · apply DrawTree.all_of_forall
      intro v
      refine ⟨(restartOptWidth_bound m S hm h hh j hj v).trans (Nat.le_add_left _ _),?_⟩
      apply optionScope_encode
      intro y
      exact ⟨m,hm,h,hh,j,hj,y,rfl⟩

def iterateTraceScope : OraclePredicate (.prod .nat RestartState) := fun n O S z =>
  z.1≤S ∧ restartScope n O S z.2
lemma iterateTraceScope_width : ∀ n O S z,iterateTraceScope n O S z →
    width z≤(SizePolynomial.add (.mul (.constant 2) .input) (.add (.constant 1) (sourceWidthPoly 200))).eval S := by
  intro n O S z hz
  have hk := (bits_length_le_value z.1).trans hz.1
  have hh := restartScope_width n O S z.2 hz.2
  rw [width_pair (a:=.nat) (b:=RestartState),width_nat]
  change _ ≤ 2*S+(1+(sourceWidthPoly 200).eval S)
  omega
lemma safe_iterateTrace : OracleSafe (iterateCode (withOptionContext traceAtCode))
    (bankScope iterateTraceScope) := by
  unfold iterateCode
  apply oracleSafe_precompose _ _ iterateTraceScope traceRepeatScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ iterateTraceScope_width) safe_repeatTrace
  intro n O S z hz y hy
  have he : (z.1,(true,z.2))=y := Option.some.inj hy
  subst y
  obtain ⟨m,hm,h,hh,j,hj,x,he⟩ := hz.2
  exact ⟨hz.1,m,hm,h,hh,j,hj,x,by rw [he]; rfl⟩
lemma safe_restartTick : OracleSafe restartTick (bankScope restartScope) := by
  unfold restartTick
  apply oracleSafe_precompose restartTickPrep _ restartScope
    (fun n O S z => iterateTraceScope n O (S+1) z)
    (oracleSafe_controlled _ (by unfold restartTickPrep; repeat first
                                                           | assumption
                                                           | exact controlled_atomic _ trivial
                                                           | exact controlled_wordRange
                                                           | exact controlled_boolNot
                                                           | exact controlled_boolAnd
                                                           | exact controlled_boolOr
                                                           | exact controlled_natEqual
                                                           | exact controlled_natEqZero
                                                           | exact controlled_natSub
                                                           | exact controlled_natDiv
                                                           | exact controlled_natMod
                                                           | exact controlled_natDivRem
                                                           | exact controlled_swap
                                                           | exact controlled_listLength
                                                           | exact controlled_wordLength
                                                           | exact controlled_fromList
                                                           | exact controlled_listReverse
                                                           | exact controlled_listAppend
                                                           | exact controlled_productCode
                                                           | exact controlled_wordGet
                                                           | exact controlled_wordNot
                                                           | exact controlled_wordCount
                                                           | exact controlled_deficiency
                                                           | exact controlled_listAll
                                                           | exact controlled_splitAt
                                                           | exact controlled_take
                                                           | exact controlled_drop
                                                           | exact controlled_headD
                                                           | exact controlled_getD
                                                           | exact controlled_normalizeRat
                                                           | exact controlled_ratAdd
                                                           | exact controlled_ratMul
                                                           | exact controlled_ratDiv
                                                           | exact controlled_ratLess
                                                           | exact controlled_ratMinOne
                                                           | exact controlled_ratSum
                                                           | exact controlled_ratProduct
                                                           | apply controlled_mapWith
                                                           | apply controlled_filterWith
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn
                                                           | apply controlled_applyIf
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_applyIf
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn) _ _ restartScope_width)
  · apply oracleSafe_mono _ (oracleSafe_reparam _ _ safe_iterateTrace (.add .input (.constant 1)))
    intro n O S z hz
    exact ⟨hz.1,hz.2.trans (Nat.le_add_right S 1)⟩
  · intro n O S z hz y hy
    obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
    have he : (m.tau,m.restartValue h (j+1) x)=y := Option.some.inj hy
    subst y
    exact ⟨hm.2.2.2.2.2.trans (Nat.le_add_right S 1),m,hm.mono (Nat.le_add_right S 1),
      h,hh.trans (Nat.le_add_right S 1),j+1,Nat.add_le_add_right hj 1,x,rfl⟩
end Effect

open Expression
open scoped Classical
namespace SamplerModel
noncomputable def restartInput {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (h : m.Hist) (k : ℕ) : Value RestartInput := (n,(k,m.restartContext h))
lemma width_restartInput {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (h : m.Hist) (hh : h.length≤S) (k : ℕ) (hk : k≤S) :
    width (m.restartInput h k)≤(sourceWidthPoly 210).eval S := by
  let x : PlainIndex (pairedSlots n) := Classical.choice
    (plainIndex_nonempty (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n))
  have hw := m.width_restartValue S hm h hh 0 (Nat.zero_le S) x
  have hc : width (m.restartContext h)≤200*(S+1)^3 :=
    (width_fst (a:=RestartContext) (b:=.nat) (m.restartContext h,0)).trans
      ((width_fst (a:=.prod RestartContext .nat) (b:=StateData) (m.restartValue h 0 x)).trans hw)
  have hn := (bits_length_le_value n).trans hm.1
  have hb := (bits_length_le_value k).trans hk
  rw [eval_sourceWidthPoly,restartInput,width_pair (a:=.nat) (b:=.prod .nat RestartContext),
    width_pair (a:=.nat) (b:=RestartContext),width_nat,width_nat]
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
end SamplerModel
namespace Effect
def restartRepeatScope : OraclePredicate (.prod .nat (Optional RestartState)) := fun n O S z =>
  z.1≤S ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ x : PlainIndex (pairedSlots n),z.2=optionEncode (m.restartValue h 0) (some x)
lemma safe_restartRepeat : OracleSafe (repeatCode (optionContinue restartTick))
    (bankScope restartRepeatScope) := by
  apply oracleSafe_repeat_law _ restartRepeatScope (optionScope restartScope)
    (oracleSafe_optionContinue _ _ safe_restartTick) (.add .input restartOptWidth)
  · intro n O S k z hz
    obtain ⟨hk,m,hm,h,hh,x,rfl⟩ := hz
    exact Nat.add_le_add hk (restartOptWidth_bound m S hm h hh 0 (Nat.zero_le S) _)
  · intro n O S k z hz j hj
    obtain ⟨hk,m,hm,h,hh,x,rfl⟩ := hz
    let f := fun l => DrawTree.iterate (canonicalTraceTree n m.positive m.rank O m.samples h l m.cap) m.tau
    refine ⟨Option (PlainIndex (pairedSlots n)),optionEncode (m.restartValue h j),
      phaseRepeat f j x,?_,?_⟩
    · apply law_phaseRepeat O restartTick (m.restartValue h) f _ j x
      intro l y
      exact restartTick_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
        m.rank m.samples m.phases h m.positive m.cap l y
    · apply DrawTree.all_of_forall
      intro v
      refine ⟨(restartOptWidth_bound m S hm h hh j (hj.trans hk) v).trans (Nat.le_add_left _ _),?_⟩
      apply optionScope_encode
      intro y
      exact ⟨m,hm,h,hh,j,hj.trans hk,y,rfl⟩
def restartInputScope : OraclePredicate RestartInput := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ k,k≤S ∧ z=m.restartInput h k
lemma restartInputScope_width : ∀ n O S z,restartInputScope n O S z → width z≤(sourceWidthPoly 210).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,k,hk,rfl⟩ := hz
  exact m.width_restartInput S hm h hh k hk
def restartAfterPlainScope : OraclePredicate (.prod RestartInput StateData) := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ k,k≤S ∧ ∃ x : PlainIndex (pairedSlots n),z=(m.restartInput h k,stateEncode x.val.val)
lemma restartAfterPlainScope_width : ∀ n O S z,restartAfterPlainScope n O S z →
    width z≤(sourceWidthPoly 430).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,k,hk,x,rfl⟩ := hz
  have hw := m.width_restartInput S hm h hh k hk
  rw [width_pair (a:=RestartInput) (b:=StateData),width_stateEncode,eval_sourceWidthPoly]
  rw [eval_sourceWidthPoly] at hw
  have hn := hm.1
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
lemma safe_restart : OracleSafe restartCode (bankScope restartInputScope) := by
  unfold restartCode
  apply oracleSafe_mapControlled _ _ _ _ (by repeat first
                                               | assumption
                                               | exact controlled_atomic _ trivial
                                               | exact controlled_wordRange
                                               | exact controlled_boolNot
                                               | exact controlled_boolAnd
                                               | exact controlled_boolOr
                                               | exact controlled_natEqual
                                               | exact controlled_natEqZero
                                               | exact controlled_natSub
                                               | exact controlled_natDiv
                                               | exact controlled_natMod
                                               | exact controlled_natDivRem
                                               | exact controlled_swap
                                               | exact controlled_listLength
                                               | exact controlled_wordLength
                                               | exact controlled_fromList
                                               | exact controlled_listReverse
                                               | exact controlled_listAppend
                                               | exact controlled_productCode
                                               | exact controlled_wordGet
                                               | exact controlled_wordNot
                                               | exact controlled_wordCount
                                               | exact controlled_deficiency
                                               | exact controlled_listAll
                                               | exact controlled_splitAt
                                               | exact controlled_take
                                               | exact controlled_drop
                                               | exact controlled_headD
                                               | exact controlled_getD
                                               | exact controlled_normalizeRat
                                               | exact controlled_ratAdd
                                               | exact controlled_ratMul
                                               | exact controlled_ratDiv
                                               | exact controlled_ratLess
                                               | exact controlled_ratMinOne
                                               | exact controlled_ratSum
                                               | exact controlled_ratProduct
                                               | apply controlled_mapWith
                                               | apply controlled_filterWith
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
                                               | apply controlled_applyIf
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_applyIf
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn)
  apply oracleSafe_letIn _ _ restartInputScope restartAfterPlainScope
  · apply oracleSafe_precompose fst plainCode restartInputScope (fun _ _ S x => x≤S)
      (oracleSafe_controlled _ (by repeat first
                                     | assumption
                                     | exact controlled_atomic _ trivial
                                     | exact controlled_wordRange
                                     | exact controlled_boolNot
                                     | exact controlled_boolAnd
                                     | exact controlled_boolOr
                                     | exact controlled_natEqual
                                     | exact controlled_natEqZero
                                     | exact controlled_natSub
                                     | exact controlled_natDiv
                                     | exact controlled_natMod
                                     | exact controlled_natDivRem
                                     | exact controlled_swap
                                     | exact controlled_listLength
                                     | exact controlled_wordLength
                                     | exact controlled_fromList
                                     | exact controlled_listReverse
                                     | exact controlled_listAppend
                                     | exact controlled_productCode
                                     | exact controlled_wordGet
                                     | exact controlled_wordNot
                                     | exact controlled_wordCount
                                     | exact controlled_deficiency
                                     | exact controlled_listAll
                                     | exact controlled_splitAt
                                     | exact controlled_take
                                     | exact controlled_drop
                                     | exact controlled_headD
                                     | exact controlled_getD
                                     | exact controlled_normalizeRat
                                     | exact controlled_ratAdd
                                     | exact controlled_ratMul
                                     | exact controlled_ratDiv
                                     | exact controlled_ratLess
                                     | exact controlled_ratMinOne
                                     | exact controlled_ratSum
                                     | exact controlled_ratProduct
                                     | apply controlled_mapWith
                                     | apply controlled_filterWith
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn
                                     | apply controlled_applyIf
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_applyIf
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn) _ _ restartInputScope_width) safe_plain
    intro n O S z hz y hy
    obtain ⟨m,hm,h,hh,k,hk,rfl⟩ := hz
    cases hy
    exact hm.1
  · apply oracleSafe_precompose restartPrep _ restartAfterPlainScope restartRepeatScope
      (oracleSafe_controlled _ (by unfold restartPrep; repeat first
                                                         | assumption
                                                         | exact controlled_atomic _ trivial
                                                         | exact controlled_wordRange
                                                         | exact controlled_boolNot
                                                         | exact controlled_boolAnd
                                                         | exact controlled_boolOr
                                                         | exact controlled_natEqual
                                                         | exact controlled_natEqZero
                                                         | exact controlled_natSub
                                                         | exact controlled_natDiv
                                                         | exact controlled_natMod
                                                         | exact controlled_natDivRem
                                                         | exact controlled_swap
                                                         | exact controlled_listLength
                                                         | exact controlled_wordLength
                                                         | exact controlled_fromList
                                                         | exact controlled_listReverse
                                                         | exact controlled_listAppend
                                                         | exact controlled_productCode
                                                         | exact controlled_wordGet
                                                         | exact controlled_wordNot
                                                         | exact controlled_wordCount
                                                         | exact controlled_deficiency
                                                         | exact controlled_listAll
                                                         | exact controlled_splitAt
                                                         | exact controlled_take
                                                         | exact controlled_drop
                                                         | exact controlled_headD
                                                         | exact controlled_getD
                                                         | exact controlled_normalizeRat
                                                         | exact controlled_ratAdd
                                                         | exact controlled_ratMul
                                                         | exact controlled_ratDiv
                                                         | exact controlled_ratLess
                                                         | exact controlled_ratMinOne
                                                         | exact controlled_ratSum
                                                         | exact controlled_ratProduct
                                                         | apply controlled_mapWith
                                                         | apply controlled_filterWith
                                                         | apply controlled_onLeft
                                                         | apply controlled_onRight
                                                         | apply controlled_letIn
                                                         | apply controlled_applyIf
                                                         | apply controlled_compose
                                                         | apply controlled_both
                                                         | apply controlled_branch
                                                         | apply controlled_compose
                                                         | apply controlled_both
                                                         | apply controlled_branch
                                                         | apply controlled_applyIf
                                                         | apply controlled_onLeft
                                                         | apply controlled_onRight
                                                         | apply controlled_letIn) _ _ restartAfterPlainScope_width) safe_restartRepeat
    intro n O S z hz y hy
    obtain ⟨m,hm,h,hh,k,hk,x,rfl⟩ := hz
    have he : (k,optionEncode (m.restartValue h 0) (some x))=y := Option.some.inj hy
    subst y
    exact ⟨hk,m,hm,h,hh,x,rfl⟩
  · intro n O S z bank hz hb y rest hy
    obtain ⟨m,hm,h,hh,k,hk,rfl⟩ := hz
    have hl := law_precompose O fst plainCode _ (m.restartInput h k) n _ rfl (plainCode_source O)
    obtain ⟨x,he,_,hr⟩ := hl.output_some_all (fun _ => True) (DrawTree.all_of_forall _ _ (by intros; trivial)) bank y rest hy
    exact ⟨⟨m,hm,h,hh,k,hk,x,by rw [he]⟩,hr.trans hb⟩
end Effect

namespace SamplerModel
noncomputable def phaseState {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (h : m.Hist) (x : ChainIndex (pairedSlots n)) : Value (.prod PhaseInput StateData) :=
  (m.phaseValue h,stateEncode x.val)
lemma width_phaseState {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (h : m.Hist) (hh : h.length≤S) (x : ChainIndex (pairedSlots n)) :
    width (m.phaseState h x)≤(sourceWidthPoly 210).eval S := by
  have hw := m.width_phaseValue S hm h hh
  rw [phaseState,width_pair (a:=PhaseInput) (b:=StateData),width_stateEncode,eval_sourceWidthPoly]
  have hn := hm.1
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
end SamplerModel
namespace Effect
def phaseScope : OraclePredicate PhaseInput := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧ z=m.phaseValue h
lemma phaseScope_width : ∀ n O S z,phaseScope n O S z → width z≤(sourceWidthPoly 100).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,rfl⟩ := hz
  rw [eval_sourceWidthPoly]
  exact m.width_phaseValue S hm h hh
lemma safe_phaseRestart : OracleSafe phaseRestartCode (bankScope phaseScope) := by
  unfold phaseRestartCode
  apply oracleSafe_precompose phaseRestartPrep restartCode phaseScope restartInputScope
    (oracleSafe_controlled _ (by unfold phaseRestartPrep; repeat first
                                                            | assumption
                                                            | exact controlled_atomic _ trivial
                                                            | exact controlled_wordRange
                                                            | exact controlled_boolNot
                                                            | exact controlled_boolAnd
                                                            | exact controlled_boolOr
                                                            | exact controlled_natEqual
                                                            | exact controlled_natEqZero
                                                            | exact controlled_natSub
                                                            | exact controlled_natDiv
                                                            | exact controlled_natMod
                                                            | exact controlled_natDivRem
                                                            | exact controlled_swap
                                                            | exact controlled_listLength
                                                            | exact controlled_wordLength
                                                            | exact controlled_fromList
                                                            | exact controlled_listReverse
                                                            | exact controlled_listAppend
                                                            | exact controlled_productCode
                                                            | exact controlled_wordGet
                                                            | exact controlled_wordNot
                                                            | exact controlled_wordCount
                                                            | exact controlled_deficiency
                                                            | exact controlled_listAll
                                                            | exact controlled_splitAt
                                                            | exact controlled_take
                                                            | exact controlled_drop
                                                            | exact controlled_headD
                                                            | exact controlled_getD
                                                            | exact controlled_normalizeRat
                                                            | exact controlled_ratAdd
                                                            | exact controlled_ratMul
                                                            | exact controlled_ratDiv
                                                            | exact controlled_ratLess
                                                            | exact controlled_ratMinOne
                                                            | exact controlled_ratSum
                                                            | exact controlled_ratProduct
                                                            | apply controlled_mapWith
                                                            | apply controlled_filterWith
                                                            | apply controlled_onLeft
                                                            | apply controlled_onRight
                                                            | apply controlled_letIn
                                                            | apply controlled_applyIf
                                                            | apply controlled_compose
                                                            | apply controlled_both
                                                            | apply controlled_branch
                                                            | apply controlled_compose
                                                            | apply controlled_both
                                                            | apply controlled_branch
                                                            | apply controlled_applyIf
                                                            | apply controlled_onLeft
                                                            | apply controlled_onRight
                                                            | apply controlled_letIn) _ _ phaseScope_width) safe_restart
  intro n O S z hz y hy
  obtain ⟨m,hm,h,hh,rfl⟩ := hz
  have he : run O phaseRestartPrep (m.phaseValue h)=some (m.restartInput h h.length) := by
    simp only [phaseRestartPrep,SamplerModel.phaseValue,params,run_both,run_compose,run_fst,run_snd,
      Option.bind_some,Option.map_some]
    rw [run_listLength]
    simp only [SamplerModel.histValue,historyEncode,List.length_map]
    rfl
  have hey := Option.some.inj (he.symm.trans hy)
  subst y
  exact ⟨m,hm,h,hh,h.length,hh,rfl⟩
lemma safe_start : OracleSafe startCode (bankScope phaseScope) := by
  unfold startCode
  exact oracleSafe_mapControlled _ _ _ safe_phaseRestart (by repeat first
                                                               | assumption
                                                               | exact controlled_atomic _ trivial
                                                               | exact controlled_wordRange
                                                               | exact controlled_boolNot
                                                               | exact controlled_boolAnd
                                                               | exact controlled_boolOr
                                                               | exact controlled_natEqual
                                                               | exact controlled_natEqZero
                                                               | exact controlled_natSub
                                                               | exact controlled_natDiv
                                                               | exact controlled_natMod
                                                               | exact controlled_natDivRem
                                                               | exact controlled_swap
                                                               | exact controlled_listLength
                                                               | exact controlled_wordLength
                                                               | exact controlled_fromList
                                                               | exact controlled_listReverse
                                                               | exact controlled_listAppend
                                                               | exact controlled_productCode
                                                               | exact controlled_wordGet
                                                               | exact controlled_wordNot
                                                               | exact controlled_wordCount
                                                               | exact controlled_deficiency
                                                               | exact controlled_listAll
                                                               | exact controlled_splitAt
                                                               | exact controlled_take
                                                               | exact controlled_drop
                                                               | exact controlled_headD
                                                               | exact controlled_getD
                                                               | exact controlled_normalizeRat
                                                               | exact controlled_ratAdd
                                                               | exact controlled_ratMul
                                                               | exact controlled_ratDiv
                                                               | exact controlled_ratLess
                                                               | exact controlled_ratMinOne
                                                               | exact controlled_ratSum
                                                               | exact controlled_ratProduct
                                                               | apply controlled_mapWith
                                                               | apply controlled_filterWith
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn
                                                               | apply controlled_applyIf
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_applyIf
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn)
def phaseStateScope : OraclePredicate (.prod PhaseInput StateData) := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ x : ChainIndex (pairedSlots n),z=m.phaseState h x
lemma phaseStateScope_width : ∀ n O S z,phaseStateScope n O S z → width z≤(sourceWidthPoly 210).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,x,rfl⟩ := hz
  exact m.width_phaseState S hm h hh x
lemma safe_phaseStep : OracleSafe phaseStepCode (bankScope phaseStateScope) := by
  unfold phaseStepCode
  apply oracleSafe_precompose phaseStepPrep storedStepCode phaseStateScope weightScope
    (oracleSafe_controlled _ (by unfold phaseStepPrep; repeat first
                                                         | assumption
                                                         | exact controlled_atomic _ trivial
                                                         | exact controlled_wordRange
                                                         | exact controlled_boolNot
                                                         | exact controlled_boolAnd
                                                         | exact controlled_boolOr
                                                         | exact controlled_natEqual
                                                         | exact controlled_natEqZero
                                                         | exact controlled_natSub
                                                         | exact controlled_natDiv
                                                         | exact controlled_natMod
                                                         | exact controlled_natDivRem
                                                         | exact controlled_swap
                                                         | exact controlled_listLength
                                                         | exact controlled_wordLength
                                                         | exact controlled_fromList
                                                         | exact controlled_listReverse
                                                         | exact controlled_listAppend
                                                         | exact controlled_productCode
                                                         | exact controlled_wordGet
                                                         | exact controlled_wordNot
                                                         | exact controlled_wordCount
                                                         | exact controlled_deficiency
                                                         | exact controlled_listAll
                                                         | exact controlled_splitAt
                                                         | exact controlled_take
                                                         | exact controlled_drop
                                                         | exact controlled_headD
                                                         | exact controlled_getD
                                                         | exact controlled_normalizeRat
                                                         | exact controlled_ratAdd
                                                         | exact controlled_ratMul
                                                         | exact controlled_ratDiv
                                                         | exact controlled_ratLess
                                                         | exact controlled_ratMinOne
                                                         | exact controlled_ratSum
                                                         | exact controlled_ratProduct
                                                         | apply controlled_mapWith
                                                         | apply controlled_filterWith
                                                         | apply controlled_onLeft
                                                         | apply controlled_onRight
                                                         | apply controlled_letIn
                                                         | apply controlled_applyIf
                                                         | apply controlled_compose
                                                         | apply controlled_both
                                                         | apply controlled_branch
                                                         | apply controlled_compose
                                                         | apply controlled_both
                                                         | apply controlled_branch
                                                         | apply controlled_applyIf
                                                         | apply controlled_onLeft
                                                         | apply controlled_onRight
                                                         | apply controlled_letIn) _ _ phaseStateScope_width) safe_storedStep
  intro n O S z hz y hy
  obtain ⟨m,hm,h,hh,x,rfl⟩ := hz
  have he : run O phaseStepPrep (m.phaseState h x)=some (m.weightValue h h.length x) := by
    simp only [phaseStepPrep,SamplerModel.phaseState,SamplerModel.phaseValue,params,run_both,run_compose,run_fst,run_snd,
      Option.bind_some,Option.map_some]
    rw [run_listLength]
    simp only [SamplerModel.histValue,historyEncode,List.length_map]
    rfl
  have hey := Option.some.inj (he.symm.trans hy)
  subst y
  exact ⟨m,hm,h,hh,h.length,hh,x,rfl⟩

lemma repeatSample_length {X : Type*} (f : X → DrawTree X) (k : ℕ) (acc : List X) (x : X) :
    DrawTree.All (fun s => s.1.length=acc.length+k) (treeRepeat (sampleTickTree f) k (acc,x)) := by
  induction k generalizing acc x with
  | zero => exact Nat.add_zero _ |>.symm
  | succ k ih =>
    unfold treeRepeat sampleTickTree
    rw [DrawTree.map_bind]
    apply DrawTree.all_bind_of_all (f x) _ (fun _ => True) _ (DrawTree.all_of_forall _ _ (by intros; trivial))
    intro y _
    exact (ih (x::acc) y).mono (by intro s hs; simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 k] using hs)

abbrev SampleNodeData := DataType.prod PhaseInput StateData
abbrev SampleAccData := DataType.prod (.list SampleNodeData) SampleNodeData
noncomputable def sampleAccValue {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (h : m.Hist) (s : List (ChainIndex (pairedSlots n)) × ChainIndex (pairedSlots n)) : Value SampleAccData :=
  (s.1.map (m.phaseState h),m.phaseState h s.2)
def sampleAccWidth : SizePolynomial :=
  .add (.mul (.constant 2) (.mul .input (.add (.mul (.constant 2) (sourceWidthPoly 210)) (.constant 2))))
    (.add (.constant 1) (sourceWidthPoly 210))
lemma sampleAccValue_width {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (h : m.Hist) (hh : h.length≤S)
    (acc : List (ChainIndex (pairedSlots n))) (ha : acc.length≤S) (x : ChainIndex (pairedSlots n)) :
    width (sampleAccValue m h (acc,x))≤ sampleAccWidth.eval S := by
  have hw : ∀ y,width (m.phaseState h y)≤(sourceWidthPoly 210).eval S := m.width_phaseState S hm h hh
  have hl : width (a:=.list SampleNodeData) (acc.map (m.phaseState h))≤
      S*(2*(sourceWidthPoly 210).eval S+2) := by
    apply (width_list_le _ _ ?_).trans
    · simp only [List.length_map]; exact Nat.mul_le_mul_right _ ha
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact hw z
  rw [sampleAccValue,width_pair (a:=.list SampleNodeData) (b:=SampleNodeData)]
  change 2*width (a:=.list SampleNodeData) (acc.map (m.phaseState h))+1+width (m.phaseState h x)
    ≤ 2*(S*(2*(sourceWidthPoly 210).eval S+2))+(1+(sourceWidthPoly 210).eval S)
  have hx := hw x
  omega
def sampleAccScope : OraclePredicate SampleAccData := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ acc : List (ChainIndex (pairedSlots n)),acc.length≤S ∧
    ∃ x : ChainIndex (pairedSlots n),z=sampleAccValue m h (acc,x)
lemma sampleAccScope_width : ∀ n O S z,sampleAccScope n O S z → width z≤ sampleAccWidth.eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,acc,ha,x,rfl⟩ := hz
  exact sampleAccValue_width m S hm h hh acc ha x
lemma safe_sampleTick : OracleSafe (sampleTick (withContext phaseStepCode)) (bankScope sampleAccScope) := by
  unfold sampleTick
  apply oracleSafe_letControlled _ _ _ _ (by repeat first
                                               | assumption
                                               | exact controlled_atomic _ trivial
                                               | exact Effect.controlled_draw
                                               | apply Effect.controlled_precompose
                                               | apply Effect.controlled_map
                                               | apply Effect.controlled_bind
                                               | apply Effect.controlled_letIn
                                               | apply Effect.controlled_pure
                                               | apply Effect.controlled_keep
                                               | apply Effect.controlled_choose
                                               | apply Effect.controlled_withContext
                                               | apply Effect.controlled_retainOption
                                               | apply controlled_optionMap
                                               | apply controlled_mapEach
                                               | exact controlled_wordRange
                                               | exact controlled_boolNot
                                               | exact controlled_boolAnd
                                               | exact controlled_boolOr
                                               | exact controlled_natEqual
                                               | exact controlled_natEqZero
                                               | exact controlled_natSub
                                               | exact controlled_natDiv
                                               | exact controlled_natMod
                                               | exact controlled_natDivRem
                                               | exact controlled_swap
                                               | exact controlled_listLength
                                               | exact controlled_wordLength
                                               | exact controlled_fromList
                                               | exact controlled_listReverse
                                               | exact controlled_listAppend
                                               | exact controlled_productCode
                                               | exact controlled_wordGet
                                               | exact controlled_wordNot
                                               | exact controlled_wordCount
                                               | exact controlled_deficiency
                                               | exact controlled_listAll
                                               | exact controlled_splitAt
                                               | exact controlled_take
                                               | exact controlled_drop
                                               | exact controlled_headD
                                               | exact controlled_getD
                                               | exact controlled_normalizeRat
                                               | exact controlled_ratAdd
                                               | exact controlled_ratMul
                                               | exact controlled_ratDiv
                                               | exact controlled_ratLess
                                               | exact controlled_ratMinOne
                                               | exact controlled_ratSum
                                               | exact controlled_ratProduct
                                               | apply controlled_mapWith
                                               | apply controlled_filterWith
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
                                               | apply controlled_applyIf
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_applyIf
                                               | apply controlled_letIn)
  apply oracleSafe_precompose snd _ sampleAccScope phaseStateScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ sampleAccScope_width)
    (oracleSafe_withContext _ _ safe_phaseStep)
  intro n O S z hz y hy
  obtain ⟨m,hm,h,hh,acc,ha,x,rfl⟩ := hz
  cases hy
  exact ⟨m,hm,h,hh,x,rfl⟩
def sampleRepeatScope : OraclePredicate (.prod .nat SampleAccData) := fun n O S z =>
  z.1≤S ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ x : ChainIndex (pairedSlots n),z.2=sampleAccValue m h ([],x)
lemma safe_sampleRepeat : OracleSafe (repeatCode (sampleTick (withContext phaseStepCode)))
    (bankScope sampleRepeatScope) := by
  apply oracleSafe_repeat_law _ sampleRepeatScope sampleAccScope safe_sampleTick (.add .input sampleAccWidth)
  · intro n O S k z hz
    obtain ⟨hk,m,hm,h,hh,x,rfl⟩ := hz
    exact Nat.add_le_add hk (sampleAccValue_width m S hm h hh [] (Nat.zero_le S) x)
  · intro n O S k z hz j hj
    obtain ⟨hk,m,hm,h,hh,x,rfl⟩ := hz
    let f := canonicalStepTree n m.positive m.rank O m.samples h h.length
    let e := m.phaseState h
    refine ⟨List (ChainIndex (pairedSlots n)) × ChainIndex (pairedSlots n),sampleAccValue m h,
      treeRepeat (sampleTickTree f) j ([],x),?_,?_⟩
    · apply law_repeat O _ _ _ _ j ([],x)
      apply law_sampleTick O (withContext phaseStepCode) e f
      intro y
      apply law_withContext
      exact phaseStepCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
        m.rank m.samples m.phases h m.positive y
    · apply (repeatSample_length f j [] x).mono
      intro v hv
      have hl : v.1.length≤S := by
        simp only [List.length_nil,Nat.zero_add] at hv
        exact hv.le.trans (hj.trans hk)
      exact ⟨(sampleAccValue_width m S hm h hh v.1 hl v.2).trans (Nat.le_add_left _ _),
        m,hm,h,hh,v.1,hl,v.2,rfl⟩
def sampleInputScope : OraclePredicate (.prod .nat SampleNodeData) := fun n O S z =>
  z.1≤S ∧ phaseStateScope n O S z.2
lemma sampleInputScope_width : ∀ n O S z,sampleInputScope n O S z →
    width z≤(SizePolynomial.add (.mul (.constant 2) .input) (.add (.constant 1) (sourceWidthPoly 210))).eval S := by
  intro n O S z hz
  have hk := (bits_length_le_value z.1).trans hz.1
  have hw := phaseStateScope_width n O S z.2 hz.2
  rw [width_pair (a:=.nat) (b:=SampleNodeData),width_nat]
  change _ ≤ 2*S+(1+(sourceWidthPoly 210).eval S)
  omega
lemma safe_sampleCode : OracleSafe (sampleCode (withContext phaseStepCode)) (bankScope sampleInputScope) := by
  unfold sampleCode
  apply oracleSafe_precompose _ _ sampleInputScope sampleRepeatScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ sampleInputScope_width)
  · exact oracleSafe_mapControlled _ _ _ safe_sampleRepeat (by unfold sampleFinish; repeat first
                                                                                      | assumption
                                                                                      | exact controlled_atomic _ trivial
                                                                                      | exact controlled_wordRange
                                                                                      | exact controlled_boolNot
                                                                                      | exact controlled_boolAnd
                                                                                      | exact controlled_boolOr
                                                                                      | exact controlled_natEqual
                                                                                      | exact controlled_natEqZero
                                                                                      | exact controlled_natSub
                                                                                      | exact controlled_natDiv
                                                                                      | exact controlled_natMod
                                                                                      | exact controlled_natDivRem
                                                                                      | exact controlled_swap
                                                                                      | exact controlled_listLength
                                                                                      | exact controlled_wordLength
                                                                                      | exact controlled_fromList
                                                                                      | exact controlled_listReverse
                                                                                      | exact controlled_listAppend
                                                                                      | exact controlled_productCode
                                                                                      | exact controlled_wordGet
                                                                                      | exact controlled_wordNot
                                                                                      | exact controlled_wordCount
                                                                                      | exact controlled_deficiency
                                                                                      | exact controlled_listAll
                                                                                      | exact controlled_splitAt
                                                                                      | exact controlled_take
                                                                                      | exact controlled_drop
                                                                                      | exact controlled_headD
                                                                                      | exact controlled_getD
                                                                                      | exact controlled_normalizeRat
                                                                                      | exact controlled_ratAdd
                                                                                      | exact controlled_ratMul
                                                                                      | exact controlled_ratDiv
                                                                                      | exact controlled_ratLess
                                                                                      | exact controlled_ratMinOne
                                                                                      | exact controlled_ratSum
                                                                                      | exact controlled_ratProduct
                                                                                      | apply controlled_mapWith
                                                                                      | apply controlled_filterWith
                                                                                      | apply controlled_onLeft
                                                                                      | apply controlled_onRight
                                                                                      | apply controlled_letIn
                                                                                      | apply controlled_applyIf
                                                                                      | apply controlled_compose
                                                                                      | apply controlled_both
                                                                                      | apply controlled_branch
                                                                                      | apply controlled_compose
                                                                                      | apply controlled_both
                                                                                      | apply controlled_branch
                                                                                      | apply controlled_applyIf
                                                                                      | apply controlled_onLeft
                                                                                      | apply controlled_onRight
                                                                                      | apply controlled_letIn)
  · intro n O S z hz y hy
    cases hy
    obtain ⟨m,hm,h,hh,x,he⟩ := hz.2
    exact ⟨hz.1,m,hm,h,hh,x,by rw [he]; rfl⟩
lemma safe_phaseSample : OracleSafe phaseSampleCode (bankScope phaseStateScope) := by
  unfold phaseSampleCode
  apply oracleSafe_precompose _ _ phaseStateScope sampleInputScope
    (oracleSafe_controlled _ (by unfold phaseSamplePrep; repeat first
                                                           | assumption
                                                           | exact controlled_atomic _ trivial
                                                           | exact controlled_wordRange
                                                           | exact controlled_boolNot
                                                           | exact controlled_boolAnd
                                                           | exact controlled_boolOr
                                                           | exact controlled_natEqual
                                                           | exact controlled_natEqZero
                                                           | exact controlled_natSub
                                                           | exact controlled_natDiv
                                                           | exact controlled_natMod
                                                           | exact controlled_natDivRem
                                                           | exact controlled_swap
                                                           | exact controlled_listLength
                                                           | exact controlled_wordLength
                                                           | exact controlled_fromList
                                                           | exact controlled_listReverse
                                                           | exact controlled_listAppend
                                                           | exact controlled_productCode
                                                           | exact controlled_wordGet
                                                           | exact controlled_wordNot
                                                           | exact controlled_wordCount
                                                           | exact controlled_deficiency
                                                           | exact controlled_listAll
                                                           | exact controlled_splitAt
                                                           | exact controlled_take
                                                           | exact controlled_drop
                                                           | exact controlled_headD
                                                           | exact controlled_getD
                                                           | exact controlled_normalizeRat
                                                           | exact controlled_ratAdd
                                                           | exact controlled_ratMul
                                                           | exact controlled_ratDiv
                                                           | exact controlled_ratLess
                                                           | exact controlled_ratMinOne
                                                           | exact controlled_ratSum
                                                           | exact controlled_ratProduct
                                                           | apply controlled_mapWith
                                                           | apply controlled_filterWith
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn
                                                           | apply controlled_applyIf
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_applyIf
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn) _ _ phaseStateScope_width)
  · exact oracleSafe_mapControlled _ _ _ safe_sampleCode (by unfold mapEach; repeat first
                                                                               | assumption
                                                                               | exact controlled_atomic _ trivial
                                                                               | exact controlled_wordRange
                                                                               | exact controlled_boolNot
                                                                               | exact controlled_boolAnd
                                                                               | exact controlled_boolOr
                                                                               | exact controlled_natEqual
                                                                               | exact controlled_natEqZero
                                                                               | exact controlled_natSub
                                                                               | exact controlled_natDiv
                                                                               | exact controlled_natMod
                                                                               | exact controlled_natDivRem
                                                                               | exact controlled_swap
                                                                               | exact controlled_listLength
                                                                               | exact controlled_wordLength
                                                                               | exact controlled_fromList
                                                                               | exact controlled_listReverse
                                                                               | exact controlled_listAppend
                                                                               | exact controlled_productCode
                                                                               | exact controlled_wordGet
                                                                               | exact controlled_wordNot
                                                                               | exact controlled_wordCount
                                                                               | exact controlled_deficiency
                                                                               | exact controlled_listAll
                                                                               | exact controlled_splitAt
                                                                               | exact controlled_take
                                                                               | exact controlled_drop
                                                                               | exact controlled_headD
                                                                               | exact controlled_getD
                                                                               | exact controlled_normalizeRat
                                                                               | exact controlled_ratAdd
                                                                               | exact controlled_ratMul
                                                                               | exact controlled_ratDiv
                                                                               | exact controlled_ratLess
                                                                               | exact controlled_ratMinOne
                                                                               | exact controlled_ratSum
                                                                               | exact controlled_ratProduct
                                                                               | apply controlled_mapWith
                                                                               | apply controlled_filterWith
                                                                               | apply controlled_onLeft
                                                                               | apply controlled_onRight
                                                                               | apply controlled_letIn
                                                                               | apply controlled_applyIf
                                                                               | apply controlled_compose
                                                                               | apply controlled_both
                                                                               | apply controlled_branch
                                                                               | apply controlled_compose
                                                                               | apply controlled_both
                                                                               | apply controlled_branch
                                                                               | apply controlled_applyIf
                                                                               | apply controlled_onLeft
                                                                               | apply controlled_onRight
                                                                               | apply controlled_letIn)
  · intro n O S z hz y hy
    obtain ⟨m,hm,h,hh,x,rfl⟩ := hz
    have he : run O phaseSamplePrep (m.phaseState h x)=some (m.samples-1,m.phaseState h x) := by
      simp only [phaseSamplePrep,SamplerModel.phaseState,SamplerModel.phaseValue,params,
        run_both,run_compose,run_fst,run_snd,run_ident,run_constant,Option.bind_some,Option.map_some]
      rw [run_natSub]; rfl
    have hey := Option.some.inj (he.symm.trans hy)
    subst y
    exact ⟨(Nat.sub_le _ _).trans hm.2.2.1,m,hm,h,hh,x,rfl⟩
end Effect

open Expression
lemma attrSafe_mapStep {a b c : DataType} (p : Expression (.prod a c) b)
    (A : Attribute (.prod a c)) (hA : A.Mono) (hp : AttrSafe p A) :
    AttrSafe (mapStep p) (fun S z => A S (z.1,z.2.2)) := by
  unfold mapStep
  apply attrSafe_both
  · apply attrSafe_post _ _ _ _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | exact controlled_wordRange
                                      | exact controlled_boolNot
                                      | exact controlled_boolAnd
                                      | exact controlled_boolOr
                                      | exact controlled_natEqual
                                      | exact controlled_natEqZero
                                      | exact controlled_natSub
                                      | exact controlled_natDiv
                                      | exact controlled_natMod
                                      | exact controlled_natDivRem
                                      | exact controlled_swap
                                      | exact controlled_listLength
                                      | exact controlled_wordLength
                                      | exact controlled_fromList
                                      | exact controlled_listReverse
                                      | exact controlled_listAppend
                                      | exact controlled_productCode
                                      | exact controlled_wordGet
                                      | exact controlled_wordNot
                                      | exact controlled_wordCount
                                      | exact controlled_deficiency
                                      | exact controlled_listAll
                                      | exact controlled_splitAt
                                      | exact controlled_take
                                      | exact controlled_drop
                                      | exact controlled_headD
                                      | exact controlled_getD
                                      | exact controlled_normalizeRat
                                      | exact controlled_ratAdd
                                      | exact controlled_ratMul
                                      | exact controlled_ratDiv
                                      | exact controlled_ratLess
                                      | exact controlled_ratMinOne
                                      | exact controlled_ratSum
                                      | exact controlled_ratProduct
                                      | apply controlled_mapWith
                                      | apply controlled_filterWith
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn
                                      | apply controlled_applyIf
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_applyIf
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn)
    apply attrSafe_both
    · apply attrSafe_pull _ p _ A (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) hp hA
      intro n O S z hz y hy
      cases hy; exact hz
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · exact attrSafe_controlled _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | exact controlled_wordRange
                                      | exact controlled_boolNot
                                      | exact controlled_boolAnd
                                      | exact controlled_boolOr
                                      | exact controlled_natEqual
                                      | exact controlled_natEqZero
                                      | exact controlled_natSub
                                      | exact controlled_natDiv
                                      | exact controlled_natMod
                                      | exact controlled_natDivRem
                                      | exact controlled_swap
                                      | exact controlled_listLength
                                      | exact controlled_wordLength
                                      | exact controlled_fromList
                                      | exact controlled_listReverse
                                      | exact controlled_listAppend
                                      | exact controlled_productCode
                                      | exact controlled_wordGet
                                      | exact controlled_wordNot
                                      | exact controlled_wordCount
                                      | exact controlled_deficiency
                                      | exact controlled_listAll
                                      | exact controlled_splitAt
                                      | exact controlled_take
                                      | exact controlled_drop
                                      | exact controlled_headD
                                      | exact controlled_getD
                                      | exact controlled_normalizeRat
                                      | exact controlled_ratAdd
                                      | exact controlled_ratMul
                                      | exact controlled_ratDiv
                                      | exact controlled_ratLess
                                      | exact controlled_ratMinOne
                                      | exact controlled_ratSum
                                      | exact controlled_ratProduct
                                      | apply controlled_mapWith
                                      | apply controlled_filterWith
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn
                                      | apply controlled_applyIf
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_applyIf
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn) _

lemma attrSafe_mapFold {a b c : DataType} (p : Expression (.prod a c) b)
    (A : Attribute (.prod a c)) (hA : A.Mono) (hp : AttrSafe p A) :
    AttrSafe (.fold (mapStep p)) (fun S z => ∀ x∈z.1,A S (x,z.2.2)) := by
  obtain ⟨f,hf⟩ := hp
  let s : SizePolynomial := .add (.mul (.constant 3) .input) (.constant 1)
  let g : SizePolynomial := .mul (.add (.mul (.constant 4) .input) (.constant 3))
    (.add (.mul (.constant 2) (f.subst s)) (.constant 3))
  have hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S xs zs ctx,
      width (a:=.prod (.list a) (.prod (.list b) c)) (xs,(zs,ctx))≤S →
      (∀ x∈xs,A S (x,ctx)) → ∀ pre post,xs=pre++post → ∀ y,
      foldValue (run O (mapStep p)) pre (zs,ctx)=some y → width y≤g.eval S ∧ y.2=ctx := by
    intro n O S xs zs ctx hw ha pre post he y hy
    have hx : width (a:=.list a) xs≤S := (width_fst _).trans hw
    have hzs : width (a:=.list b) zs≤S := (width_fst (a:=.list b) (b:=c) (zs,ctx)).trans ((width_snd _).trans hw)
    have hc : width ctx≤S := (width_snd (a:=.list b) (b:=c) (zs,ctx)).trans ((width_snd _).trans hw)
    have hl : pre.length≤S := by
      have hh := (list_length_le_width xs).trans hx
      rw [he,List.length_append] at hh
      omega
    let U := f.eval (s.eval S)
    have hh := fold_mapStep_bound O p pre zs ctx U (by
      intro x hxp v hv
      have hxx : x∈xs := by rw [he]; exact List.mem_append_left post hxp
      have hxb := (width_list_member x xs hxx).trans hx
      apply safe_output (hf O (s.eval S) (x,ctx) ⟨?_,?_⟩) hv
      · rw [width_pair (a:=a) (b:=c)]
        change _≤3*S+1
        omega
      · exact hA S _ (by change S≤3*S+1; omega) (x,ctx) (ha x hxx)) y hy
    have hm := Nat.mul_le_mul_right (2*U+2) hl
    have hy' : width (a:=.list b) y.1≤S+S*(2*U+2) := by omega
    refine ⟨?_,hh.2⟩
    have hw' : width y=2*width (a:=.list b) y.1+1+width ctx := by
      rw [width_pair (a:=.list b) (b:=c),hh.2]
    rw [hw']
    simp only [g,SizePolynomial.eval,SizePolynomial.eval_subst]
    change _≤(4*S+3)*(2*U+3)
    nlinarith
  let W : SizePolynomial := .add (.mul (.constant 3) .input) (.add g (.constant 1))
  apply polySafe_fold (mapStep p) _ (fun S (z : Value (.prod a (.prod (.list b) c))) => width z≤W.eval S ∧ A (W.eval S) (z.1,z.2.2))
    (polySafe_reparam _ _ (attrSafe_mapStep p A hA ⟨f,hf⟩) W) (.add .input g)
  · intro S z hz; exact hz.1.trans (Nat.le_add_right _ _)
  · intro n O S xs z hz pre post he y hy
    exact (hacc O S xs z.1 z.2 hz.1 hz.2 pre post he y hy).1.trans (Nat.le_add_left _ _)
  · intro n O S xs z hz pre x post he y hy
    have hh := hacc O S xs z.1 z.2 hz.1 hz.2 pre (x::post) he y hy
    have hm : x∈xs := by rw [he]; simp
    have hwx := (width_list_member x xs hm).trans ((width_fst _).trans hz.1)
    refine ⟨?_,?_⟩
    · rw [width_pair (a:=a) (b:=.prod (.list b) c)]
      change _≤3*S+(g.eval S+1)
      omega
    · rw [hh.2]
      exact hA S _ (by change S≤3*S+(g.eval S+1); omega) (x,z.2) (hz.2 x hm)
lemma attrSafe_mapWith {a b c : DataType} (p : Expression (.prod a c) b)
    (A : Attribute (.prod a c)) (hA : A.Mono) (hp : AttrSafe p A) :
    AttrSafe (mapWith p) (fun S z => ∀ x∈z.1,A S (x,z.2)) := by
  unfold mapWith
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod (.list a) (.prod (.list b) c))) => ∀ x∈z.1,A S (x,z.2.2)) (by repeat first
                                                                                                                     | assumption
                                                                                                                     | exact controlled_atomic _ trivial
                                                                                                                     | exact controlled_wordRange
                                                                                                                     | exact controlled_boolNot
                                                                                                                     | exact controlled_boolAnd
                                                                                                                     | exact controlled_boolOr
                                                                                                                     | exact controlled_natEqual
                                                                                                                     | exact controlled_natEqZero
                                                                                                                     | exact controlled_natSub
                                                                                                                     | exact controlled_natDiv
                                                                                                                     | exact controlled_natMod
                                                                                                                     | exact controlled_natDivRem
                                                                                                                     | exact controlled_swap
                                                                                                                     | exact controlled_listLength
                                                                                                                     | exact controlled_wordLength
                                                                                                                     | exact controlled_fromList
                                                                                                                     | exact controlled_listReverse
                                                                                                                     | exact controlled_listAppend
                                                                                                                     | exact controlled_productCode
                                                                                                                     | exact controlled_wordGet
                                                                                                                     | exact controlled_wordNot
                                                                                                                     | exact controlled_wordCount
                                                                                                                     | exact controlled_deficiency
                                                                                                                     | exact controlled_listAll
                                                                                                                     | exact controlled_splitAt
                                                                                                                     | exact controlled_take
                                                                                                                     | exact controlled_drop
                                                                                                                     | exact controlled_headD
                                                                                                                     | exact controlled_getD
                                                                                                                     | exact controlled_normalizeRat
                                                                                                                     | exact controlled_ratAdd
                                                                                                                     | exact controlled_ratMul
                                                                                                                     | exact controlled_ratDiv
                                                                                                                     | exact controlled_ratLess
                                                                                                                     | exact controlled_ratMinOne
                                                                                                                     | exact controlled_ratSum
                                                                                                                     | exact controlled_ratProduct
                                                                                                                     | apply controlled_mapWith
                                                                                                                     | apply controlled_filterWith
                                                                                                                     | apply controlled_onLeft
                                                                                                                     | apply controlled_onRight
                                                                                                                     | apply controlled_letIn
                                                                                                                     | apply controlled_applyIf
                                                                                                                     | apply controlled_compose
                                                                                                                     | apply controlled_both
                                                                                                                     | apply controlled_branch
                                                                                                                     | apply controlled_compose
                                                                                                                     | apply controlled_both
                                                                                                                     | apply controlled_branch
                                                                                                                     | apply controlled_applyIf
                                                                                                                     | apply controlled_onLeft
                                                                                                                     | apply controlled_onRight
                                                                                                                     | apply controlled_letIn)
  · exact attrSafe_post _ _ _ (attrSafe_mapFold p A hA hp) (by repeat first
                                                                 | assumption
                                                                 | exact controlled_atomic _ trivial
                                                                 | exact controlled_wordRange
                                                                 | exact controlled_boolNot
                                                                 | exact controlled_boolAnd
                                                                 | exact controlled_boolOr
                                                                 | exact controlled_natEqual
                                                                 | exact controlled_natEqZero
                                                                 | exact controlled_natSub
                                                                 | exact controlled_natDiv
                                                                 | exact controlled_natMod
                                                                 | exact controlled_natDivRem
                                                                 | exact controlled_swap
                                                                 | exact controlled_listLength
                                                                 | exact controlled_wordLength
                                                                 | exact controlled_fromList
                                                                 | exact controlled_listReverse
                                                                 | exact controlled_listAppend
                                                                 | exact controlled_productCode
                                                                 | exact controlled_wordGet
                                                                 | exact controlled_wordNot
                                                                 | exact controlled_wordCount
                                                                 | exact controlled_deficiency
                                                                 | exact controlled_listAll
                                                                 | exact controlled_splitAt
                                                                 | exact controlled_take
                                                                 | exact controlled_drop
                                                                 | exact controlled_headD
                                                                 | exact controlled_getD
                                                                 | exact controlled_normalizeRat
                                                                 | exact controlled_ratAdd
                                                                 | exact controlled_ratMul
                                                                 | exact controlled_ratDiv
                                                                 | exact controlled_ratLess
                                                                 | exact controlled_ratMinOne
                                                                 | exact controlled_ratSum
                                                                 | exact controlled_ratProduct
                                                                 | apply controlled_mapWith
                                                                 | apply controlled_filterWith
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn)
  · intro S T h z hz x hx; exact hA S T h (x,z.2.2) (hz x hx)
  · intro n O S z hz y hy
    cases hy; exact hz

lemma attrSafe_allRange {a : DataType} (p : Expression (.prod .nat a) .bool)
    (A : Attribute (.prod .nat a)) (hA : A.Mono) (hp : AttrSafe p A) :
    AttrSafe (allRange p) (fun S z => z.1≤S ∧ ∀ i<z.1,A S (i,z.2)) := by
  unfold allRange
  apply attrSafe_compose _ _ _ (fun S (z : Value (.prod (.list .nat) a)) => ∀ i∈z.1,A S (i,z.2))
  · apply attrSafe_both
    · apply attrSafe_pull fst rangeCode _ _ (by repeat first
                                                  | assumption
                                                  | exact controlled_atomic _ trivial
                                                  | exact controlled_wordRange
                                                  | exact controlled_boolNot
                                                  | exact controlled_boolAnd
                                                  | exact controlled_boolOr
                                                  | exact controlled_natEqual
                                                  | exact controlled_natEqZero
                                                  | exact controlled_natSub
                                                  | exact controlled_natDiv
                                                  | exact controlled_natMod
                                                  | exact controlled_natDivRem
                                                  | exact controlled_swap
                                                  | exact controlled_listLength
                                                  | exact controlled_wordLength
                                                  | exact controlled_fromList
                                                  | exact controlled_listReverse
                                                  | exact controlled_listAppend
                                                  | exact controlled_productCode
                                                  | exact controlled_wordGet
                                                  | exact controlled_wordNot
                                                  | exact controlled_wordCount
                                                  | exact controlled_deficiency
                                                  | exact controlled_listAll
                                                  | exact controlled_splitAt
                                                  | exact controlled_take
                                                  | exact controlled_drop
                                                  | exact controlled_headD
                                                  | exact controlled_getD
                                                  | exact controlled_normalizeRat
                                                  | exact controlled_ratAdd
                                                  | exact controlled_ratMul
                                                  | exact controlled_ratDiv
                                                  | exact controlled_ratLess
                                                  | exact controlled_ratMinOne
                                                  | exact controlled_ratSum
                                                  | exact controlled_ratProduct
                                                  | apply controlled_mapWith
                                                  | apply controlled_filterWith
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
                                                  | apply controlled_applyIf
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_applyIf
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn) attr_rangeCode
      · intro S T h x hx; exact hx.trans h
      · intro n O S z hz y hy; cases hy; exact hz.1
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · exact attrSafe_post _ _ _ (attrSafe_mapWith p A hA hp) (by repeat first
                                                                 | assumption
                                                                 | exact controlled_atomic _ trivial
                                                                 | exact controlled_wordRange
                                                                 | exact controlled_boolNot
                                                                 | exact controlled_boolAnd
                                                                 | exact controlled_boolOr
                                                                 | exact controlled_natEqual
                                                                 | exact controlled_natEqZero
                                                                 | exact controlled_natSub
                                                                 | exact controlled_natDiv
                                                                 | exact controlled_natMod
                                                                 | exact controlled_natDivRem
                                                                 | exact controlled_swap
                                                                 | exact controlled_listLength
                                                                 | exact controlled_wordLength
                                                                 | exact controlled_fromList
                                                                 | exact controlled_listReverse
                                                                 | exact controlled_listAppend
                                                                 | exact controlled_productCode
                                                                 | exact controlled_wordGet
                                                                 | exact controlled_wordNot
                                                                 | exact controlled_wordCount
                                                                 | exact controlled_deficiency
                                                                 | exact controlled_listAll
                                                                 | exact controlled_splitAt
                                                                 | exact controlled_take
                                                                 | exact controlled_drop
                                                                 | exact controlled_headD
                                                                 | exact controlled_getD
                                                                 | exact controlled_normalizeRat
                                                                 | exact controlled_ratAdd
                                                                 | exact controlled_ratMul
                                                                 | exact controlled_ratDiv
                                                                 | exact controlled_ratLess
                                                                 | exact controlled_ratMinOne
                                                                 | exact controlled_ratSum
                                                                 | exact controlled_ratProduct
                                                                 | apply controlled_mapWith
                                                                 | apply controlled_filterWith
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn)
  · intro S T h z hz i hi; exact hA S T h (i,z.2) (hz i hi)
  · intro n O S z hz y hy
    have he : run O (both (fst >>> rangeCode) snd) z=some (List.range z.1,z.2) := by
      simp only [run_both,run_compose,run_fst,run_snd,Option.bind_some,run_rangeCode,Option.map_some]
    have hey := Option.some.inj (he.symm.trans hy)
    subst y
    intro i hi
    exact hz.2 i (List.mem_range.mp hi)

lemma controlled_pairPositive : Controlled pairPositiveCode := by
  have h := controlled_historyWeight
  unfold pairPositiveCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma attr_slotRow : AttrSafe slotRowCode (fun S z => z.2.1≤S) := by
  unfold slotRowCode
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat (.prod .nat HistoryData))) =>
    z.1≤S ∧ ∀ i<z.1,True) (by repeat first
                                | assumption
                                | exact controlled_atomic _ trivial
                                | exact controlled_wordRange
                                | exact controlled_boolNot
                                | exact controlled_boolAnd
                                | exact controlled_boolOr
                                | exact controlled_natEqual
                                | exact controlled_natEqZero
                                | exact controlled_natSub
                                | exact controlled_natDiv
                                | exact controlled_natMod
                                | exact controlled_natDivRem
                                | exact controlled_swap
                                | exact controlled_listLength
                                | exact controlled_wordLength
                                | exact controlled_fromList
                                | exact controlled_listReverse
                                | exact controlled_listAppend
                                | exact controlled_productCode
                                | exact controlled_wordGet
                                | exact controlled_wordNot
                                | exact controlled_wordCount
                                | exact controlled_deficiency
                                | exact controlled_listAll
                                | exact controlled_splitAt
                                | exact controlled_take
                                | exact controlled_drop
                                | exact controlled_headD
                                | exact controlled_getD
                                | exact controlled_normalizeRat
                                | exact controlled_ratAdd
                                | exact controlled_ratMul
                                | exact controlled_ratDiv
                                | exact controlled_ratLess
                                | exact controlled_ratMinOne
                                | exact controlled_ratSum
                                | exact controlled_ratProduct
                                | apply controlled_mapWith
                                | apply controlled_filterWith
                                | apply controlled_onLeft
                                | apply controlled_onRight
                                | apply controlled_letIn
                                | apply controlled_applyIf
                                | apply controlled_compose
                                | apply controlled_both
                                | apply controlled_branch
                                | apply controlled_compose
                                | apply controlled_both
                                | apply controlled_branch
                                | apply controlled_applyIf
                                | apply controlled_onLeft
                                | apply controlled_onRight
                                | apply controlled_letIn)
  · exact attrSafe_allRange _ (fun _ _ => True) (by intro S T h z hz; exact True.intro)
      (attrSafe_controlled _ (by have h := controlled_pairPositive; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | exact controlled_wordRange
                                                                      | exact controlled_boolNot
                                                                      | exact controlled_boolAnd
                                                                      | exact controlled_boolOr
                                                                      | exact controlled_natEqual
                                                                      | exact controlled_natEqZero
                                                                      | exact controlled_natSub
                                                                      | exact controlled_natDiv
                                                                      | exact controlled_natMod
                                                                      | exact controlled_natDivRem
                                                                      | exact controlled_swap
                                                                      | exact controlled_listLength
                                                                      | exact controlled_wordLength
                                                                      | exact controlled_fromList
                                                                      | exact controlled_listReverse
                                                                      | exact controlled_listAppend
                                                                      | exact controlled_productCode
                                                                      | exact controlled_wordGet
                                                                      | exact controlled_wordNot
                                                                      | exact controlled_wordCount
                                                                      | exact controlled_deficiency
                                                                      | exact controlled_listAll
                                                                      | exact controlled_splitAt
                                                                      | exact controlled_take
                                                                      | exact controlled_drop
                                                                      | exact controlled_headD
                                                                      | exact controlled_getD
                                                                      | exact controlled_normalizeRat
                                                                      | exact controlled_ratAdd
                                                                      | exact controlled_ratMul
                                                                      | exact controlled_ratDiv
                                                                      | exact controlled_ratLess
                                                                      | exact controlled_ratMinOne
                                                                      | exact controlled_ratSum
                                                                      | exact controlled_ratProduct
                                                                      | apply controlled_mapWith
                                                                      | apply controlled_filterWith
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn) _)
  · intro S T h z hz; exact ⟨hz.1.trans h,by intros; trivial⟩
  · intro n O S z hz y hy; cases hy; exact ⟨hz,by intros; trivial⟩
lemma attr_slotsPositive : AttrSafe slotsPositiveCode (fun S z => z.1≤S) := by
  unfold slotsPositiveCode
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat (.prod .nat HistoryData))) =>
    z.1≤S ∧ ∀ i<z.1,z.2.1≤S) (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn)
  · exact attrSafe_allRange slotRowCode (fun S z => z.2.1≤S)
      (by intro S T h z hz; exact hz.trans h) attr_slotRow
  · intro S T h z hz; exact ⟨hz.1.trans h,fun i hi => (hz.2 i hi).trans h⟩
  · intro n O S z hz y hy; cases hy; exact ⟨hz,fun _ _ => hz⟩
lemma attr_prefixPositive : AttrSafe prefixPositiveCode (fun S z => z.2.1≤S) := by
  unfold prefixPositiveCode
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat HistoryData)) => z.1≤S)
    (by repeat first
          | assumption
          | exact controlled_atomic _ trivial
          | exact controlled_wordRange
          | exact controlled_boolNot
          | exact controlled_boolAnd
          | exact controlled_boolOr
          | exact controlled_natEqual
          | exact controlled_natEqZero
          | exact controlled_natSub
          | exact controlled_natDiv
          | exact controlled_natMod
          | exact controlled_natDivRem
          | exact controlled_swap
          | exact controlled_listLength
          | exact controlled_wordLength
          | exact controlled_fromList
          | exact controlled_listReverse
          | exact controlled_listAppend
          | exact controlled_productCode
          | exact controlled_wordGet
          | exact controlled_wordNot
          | exact controlled_wordCount
          | exact controlled_deficiency
          | exact controlled_listAll
          | exact controlled_splitAt
          | exact controlled_take
          | exact controlled_drop
          | exact controlled_headD
          | exact controlled_getD
          | exact controlled_normalizeRat
          | exact controlled_ratAdd
          | exact controlled_ratMul
          | exact controlled_ratDiv
          | exact controlled_ratLess
          | exact controlled_ratMinOne
          | exact controlled_ratSum
          | exact controlled_ratProduct
          | apply controlled_mapWith
          | apply controlled_filterWith
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn
          | apply controlled_applyIf
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_applyIf
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn) attr_slotsPositive
  · intro S T h z hz; exact hz.trans h
  · intro n O S z hz y hy
    have he : z.2.1=y.1 := Option.some.inj (run_both_parts O _ _ z y hy).1
    exact he ▸ hz
lemma attr_historyPositive : AttrSafe historyPositiveCode (fun S z => z.1≤S) := by
  let prep : Expression (.prod .nat HistoryData) (.prod .nat (.prod .nat HistoryData)) :=
    both (snd >>> listLength >>> (both ident (constant 1) >>> add)) ident
  have hc : Controlled prep := by dsimp [prep]; repeat first
                                                  | assumption
                                                  | exact controlled_atomic _ trivial
                                                  | exact controlled_wordRange
                                                  | exact controlled_boolNot
                                                  | exact controlled_boolAnd
                                                  | exact controlled_boolOr
                                                  | exact controlled_natEqual
                                                  | exact controlled_natEqZero
                                                  | exact controlled_natSub
                                                  | exact controlled_natDiv
                                                  | exact controlled_natMod
                                                  | exact controlled_natDivRem
                                                  | exact controlled_swap
                                                  | exact controlled_listLength
                                                  | exact controlled_wordLength
                                                  | exact controlled_fromList
                                                  | exact controlled_listReverse
                                                  | exact controlled_listAppend
                                                  | exact controlled_productCode
                                                  | exact controlled_wordGet
                                                  | exact controlled_wordNot
                                                  | exact controlled_wordCount
                                                  | exact controlled_deficiency
                                                  | exact controlled_listAll
                                                  | exact controlled_splitAt
                                                  | exact controlled_take
                                                  | exact controlled_drop
                                                  | exact controlled_headD
                                                  | exact controlled_getD
                                                  | exact controlled_normalizeRat
                                                  | exact controlled_ratAdd
                                                  | exact controlled_ratMul
                                                  | exact controlled_ratDiv
                                                  | exact controlled_ratLess
                                                  | exact controlled_ratMinOne
                                                  | exact controlled_ratSum
                                                  | exact controlled_ratProduct
                                                  | apply controlled_mapWith
                                                  | apply controlled_filterWith
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
                                                  | apply controlled_applyIf
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_applyIf
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
  obtain ⟨f,hf⟩ := hc
  let g : SizePolynomial := .add f (.add .input (.constant 1))
  change PolySafe (prep >>> allRange prefixPositiveCode) (fun S z => width z≤S ∧ z.1≤S)
  apply polySafe_compose prep _ _ (fun S z => width z≤g.eval S ∧
      (z.1≤g.eval S ∧ ∀ i<z.1,z.2.1≤g.eval S))
    (polySafe_of_controlled prep ⟨f,hf⟩ _ .input (by intro S z hz; exact hz.1))
    (polySafe_reparam _ _ (attrSafe_allRange prefixPositiveCode (fun S z => z.2.1≤S)
      (by intro S T h z hz; exact hz.trans h) attr_prefixPositive) g)
  intro n O S z hz y hy
  have hd : y=(z.2.length+1,z) := by
    have he : run O prep z=some (z.2.length+1,z) := by
      simp only [prep,run_both,run_compose,run_snd,run_ident,run_constant,
        Option.bind_some,Option.map_some,run_listLength]
      rfl
    exact Option.some.inj (hy.symm.trans he)
  have hw : width y≤f.eval S := (safe_output (hf O z) hy).trans (f.monotone hz.1)
  have hl := (list_length_le_width z.2).trans ((width_snd (a:=.nat) (b:=HistoryData) z).trans hz.1)
  refine ⟨hw.trans (Nat.le_add_right _ _),?_,?_⟩
  · rw [hd]
    change z.2.length+1≤f.eval S+(S+1)
    omega
  · intro i hi
    rw [hd]
    exact hz.2.trans (by change S≤f.eval S+(S+1); omega)

open Expression
open scoped Classical
namespace Effect
lemma oracleSafe_chooseScoped {a b : DataType} (t : Expression a .bool) (p q : Effect a b)
    (R : OraclePredicate a) (ht : OracleSafe t R)
    (hp : OracleSafe p (bankScope R)) (hq : OracleSafe q (bankScope R)) :
    OracleSafe (choose t p q) (bankScope R) := by
  apply oracleSafe_applyIf _ _ _ (bankScope R)
  · exact safe_scope_fst t R ht
  · exact oracleSafe_mono p hp (by intro n O S x hx; exact hx.1)
  · exact oracleSafe_mono q hq (by intro n O S x hx; exact hx.1)
lemma oracleSafe_some {a b : DataType} (p : Effect a b) (R : OraclePredicate (.prod a BankData))
    (hp : OracleSafe p R) : OracleSafe (someCode p) R := by
  unfold someCode
  exact oracleSafe_mapControlled _ _ R hp (by repeat first
                                                | assumption
                                                | exact controlled_atomic _ trivial
                                                | exact controlled_wordRange
                                                | exact controlled_boolNot
                                                | exact controlled_boolAnd
                                                | exact controlled_boolOr
                                                | exact controlled_natEqual
                                                | exact controlled_natEqZero
                                                | exact controlled_natSub
                                                | exact controlled_natDiv
                                                | exact controlled_natMod
                                                | exact controlled_natDivRem
                                                | exact controlled_swap
                                                | exact controlled_listLength
                                                | exact controlled_wordLength
                                                | exact controlled_fromList
                                                | exact controlled_listReverse
                                                | exact controlled_listAppend
                                                | exact controlled_productCode
                                                | exact controlled_wordGet
                                                | exact controlled_wordNot
                                                | exact controlled_wordCount
                                                | exact controlled_deficiency
                                                | exact controlled_listAll
                                                | exact controlled_splitAt
                                                | exact controlled_take
                                                | exact controlled_drop
                                                | exact controlled_headD
                                                | exact controlled_getD
                                                | exact controlled_normalizeRat
                                                | exact controlled_ratAdd
                                                | exact controlled_ratMul
                                                | exact controlled_ratDiv
                                                | exact controlled_ratLess
                                                | exact controlled_ratMinOne
                                                | exact controlled_ratSum
                                                | exact controlled_ratProduct
                                                | apply controlled_mapWith
                                                | apply controlled_filterWith
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn
                                                | apply controlled_applyIf
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_applyIf
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn)
lemma attr_positiveTest : AttrSafe positiveTest (fun S z => z.1.1.1≤S) := by
  unfold positiveTest
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat HistoryData)) => z.1≤S)
    (by repeat first
          | assumption
          | exact controlled_atomic _ trivial
          | exact controlled_wordRange
          | exact controlled_boolNot
          | exact controlled_boolAnd
          | exact controlled_boolOr
          | exact controlled_natEqual
          | exact controlled_natEqZero
          | exact controlled_natSub
          | exact controlled_natDiv
          | exact controlled_natMod
          | exact controlled_natDivRem
          | exact controlled_swap
          | exact controlled_listLength
          | exact controlled_wordLength
          | exact controlled_fromList
          | exact controlled_listReverse
          | exact controlled_listAppend
          | exact controlled_productCode
          | exact controlled_wordGet
          | exact controlled_wordNot
          | exact controlled_wordCount
          | exact controlled_deficiency
          | exact controlled_listAll
          | exact controlled_splitAt
          | exact controlled_take
          | exact controlled_drop
          | exact controlled_headD
          | exact controlled_getD
          | exact controlled_normalizeRat
          | exact controlled_ratAdd
          | exact controlled_ratMul
          | exact controlled_ratDiv
          | exact controlled_ratLess
          | exact controlled_ratMinOne
          | exact controlled_ratSum
          | exact controlled_ratProduct
          | apply controlled_mapWith
          | apply controlled_filterWith
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn
          | apply controlled_applyIf
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_applyIf
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn) attr_historyPositive
  · intro S T h z hz; exact hz.trans h
  · intro n O S z hz y hy; cases hy; exact hz
lemma safe_positiveTest : OracleSafe positiveTest phaseScope := by
  apply oracleSafe_attr _ _ (by intro S T h z hz; exact hz.trans h)
    attr_positiveTest phaseScope _ phaseScope_width
  intro n O S z hz
  obtain ⟨m,hm,h,hh,rfl⟩ := hz
  exact hm.1
lemma safe_phaseNone : OracleSafe (noneCode (a:=PhaseInput) (b:=SampleData)) (bankScope phaseScope) := by
  exact oracleSafe_pure _ phaseScope (oracleSafe_controlled _ (by repeat first
                                                                    | assumption
                                                                    | exact controlled_atomic _ trivial
                                                                    | exact controlled_wordRange
                                                                    | exact controlled_boolNot
                                                                    | exact controlled_boolAnd
                                                                    | exact controlled_boolOr
                                                                    | exact controlled_natEqual
                                                                    | exact controlled_natEqZero
                                                                    | exact controlled_natSub
                                                                    | exact controlled_natDiv
                                                                    | exact controlled_natMod
                                                                    | exact controlled_natDivRem
                                                                    | exact controlled_swap
                                                                    | exact controlled_listLength
                                                                    | exact controlled_wordLength
                                                                    | exact controlled_fromList
                                                                    | exact controlled_listReverse
                                                                    | exact controlled_listAppend
                                                                    | exact controlled_productCode
                                                                    | exact controlled_wordGet
                                                                    | exact controlled_wordNot
                                                                    | exact controlled_wordCount
                                                                    | exact controlled_deficiency
                                                                    | exact controlled_listAll
                                                                    | exact controlled_splitAt
                                                                    | exact controlled_take
                                                                    | exact controlled_drop
                                                                    | exact controlled_headD
                                                                    | exact controlled_getD
                                                                    | exact controlled_normalizeRat
                                                                    | exact controlled_ratAdd
                                                                    | exact controlled_ratMul
                                                                    | exact controlled_ratDiv
                                                                    | exact controlled_ratLess
                                                                    | exact controlled_ratMinOne
                                                                    | exact controlled_ratSum
                                                                    | exact controlled_ratProduct
                                                                    | apply controlled_mapWith
                                                                    | apply controlled_filterWith
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn) _ _ phaseScope_width)
lemma safe_phase : OracleSafe phaseCode (bankScope phaseScope) := by
  unfold phaseCode
  apply oracleSafe_chooseScoped _ _ _ phaseScope safe_positiveTest safe_phaseNone
  apply oracleSafe_optionBind _ _ phaseScope phaseStateScope
    (oracleSafe_retainOption _ _ safe_start) (oracleSafe_some _ _ safe_phaseSample)
  intro n O S z bank hz hb y rest hy
  obtain ⟨m,hm,h,hh,rfl⟩ := hz
  have hl := law_retainOption O startCode (fun x : ChainIndex (pairedSlots n) => stateEncode x.val)
    (m.phaseValue h) _ (startCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
      m.rank m.samples m.phases h m.positive)
  obtain ⟨v,he,hr⟩ := hl.output_some bank y rest hy
  refine ⟨?_,hr.trans hb⟩
  rw [he]
  apply optionScope_encode
  intro x
  exact ⟨m,hm,h,hh,x,rfl⟩
lemma safe_witness : OracleSafe witnessCode (bankScope phaseScope) := by
  unfold witnessCode
  apply oracleSafe_chooseScoped _ _ _ phaseScope safe_positiveTest _ safe_phaseRestart
  exact oracleSafe_pure _ phaseScope (oracleSafe_controlled _ (by repeat first
                                                                    | assumption
                                                                    | exact controlled_atomic _ trivial
                                                                    | exact controlled_wordRange
                                                                    | exact controlled_boolNot
                                                                    | exact controlled_boolAnd
                                                                    | exact controlled_boolOr
                                                                    | exact controlled_natEqual
                                                                    | exact controlled_natEqZero
                                                                    | exact controlled_natSub
                                                                    | exact controlled_natDiv
                                                                    | exact controlled_natMod
                                                                    | exact controlled_natDivRem
                                                                    | exact controlled_swap
                                                                    | exact controlled_listLength
                                                                    | exact controlled_wordLength
                                                                    | exact controlled_fromList
                                                                    | exact controlled_listReverse
                                                                    | exact controlled_listAppend
                                                                    | exact controlled_productCode
                                                                    | exact controlled_wordGet
                                                                    | exact controlled_wordNot
                                                                    | exact controlled_wordCount
                                                                    | exact controlled_deficiency
                                                                    | exact controlled_listAll
                                                                    | exact controlled_splitAt
                                                                    | exact controlled_take
                                                                    | exact controlled_drop
                                                                    | exact controlled_headD
                                                                    | exact controlled_getD
                                                                    | exact controlled_normalizeRat
                                                                    | exact controlled_ratAdd
                                                                    | exact controlled_ratMul
                                                                    | exact controlled_ratDiv
                                                                    | exact controlled_ratLess
                                                                    | exact controlled_ratMinOne
                                                                    | exact controlled_ratSum
                                                                    | exact controlled_ratProduct
                                                                    | apply controlled_mapWith
                                                                    | apply controlled_filterWith
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn) _ _ phaseScope_width)
end Effect

section
open Expression
open scoped Classical
namespace Expression

def weightedPlainCode : Expression (.prod .nat StateData) NN :=
  applyIf (snd >>> plainCode) (constant (0,1))
    (both (both (both fst (constant 1)) (constant [])) snd >>> annealCode)
def weightedListCode : Expression (.prod .nat SampleData) (.list NN) :=
  both snd fst >>> mapWith (Expression.swap >>> weightedPlainCode)
def weightedMeanCode : Expression (.prod .nat SampleData) NN :=
  letIn weightedListCode (both (snd >>> ratSumCode) (fst >>> snd >>> listLength >>> natRatCode) >>> ratDiv)
def plainMeanCode : Expression (.prod .nat SampleData) NN :=
  both (snd >>> countPlainCode) (snd >>> listLength) >>> normalizeRat
def ratioCode : Expression (.prod .nat SampleData) NN := both weightedMeanCode plainMeanCode >>> ratDiv
end Expression
variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (r : ℕ)
local notation "GS" => pairedSlots n
local notation "f" => (fun S => rationalPlain GS (fun S => rationalRho n^oracleDeficiency n r O S) S)
lemma weightedPlain_nonneg (S : Set (Fin n⊕Fin n)) : 0≤f S := by
  change 0 ≤ if PlainState GS S then rationalRho n ^ oracleDeficiency n r O S else 0
  split_ifs
  · exact pow_nonneg (Expression.rationalRho_nonneg n) _
  · rfl
include M₁ M₂ hO hE₁ hE₂
lemma weightedPlainCode_source (S : Set (Fin n⊕Fin n)) :
    run O weightedPlainCode (r,stateEncode S)=some (rationalPair (f S)) := by
  rw [weightedPlainCode,run_applyIf]
  change ((run O Expression.plainCode (stateEncode S)).bind fun b => _)=_
  rw [plainCode_source]
  by_cases hs : PlainState GS S
  · simp only [hs,decide_true,Option.bind_some,ite_true]
    change run O annealCode (((r,1),historyEncode ([] : List (List (Set (Fin n⊕Fin n))))),stateEncode S)=_
    rw [annealCode_source M₁ M₂ O hO hE₁ hE₂]
    simp only [rationalPlain,hs,ite_true,pow_one]
  · simp only [hs,decide_false,Option.bind_some,Bool.false_eq_true,ite_false,run_constant,rationalPlain]
    rfl
lemma weightedListCode_source (xs : List (Set (Fin n⊕Fin n))) :
    run O weightedListCode (r,sampleEncode xs)=some ((xs.map f).map rationalPair) := by
  change run O (mapWith (Expression.swap >>> weightedPlainCode)) (xs.map stateEncode,r)=_
  rw [run_mapWith_source O (Expression.swap >>> weightedPlainCode) stateEncode (fun S => rationalPair (f S)) r
    (weightedPlainCode_source M₁ M₂ O hO hE₁ hE₂ r) xs]
  simp only [List.map_map,Function.comp_def]
lemma weightedMeanCode_source (xs : List (Set (Fin n⊕Fin n))) :
    run O weightedMeanCode (r,sampleEncode xs)=some (rationalPair (rationalEmpirical f xs)) := by
  rw [weightedMeanCode,run_letIn,weightedListCode_source M₁ M₂ O hO hE₁ hE₂ r xs,Option.bind_some]
  simp only [run_compose,run_both,run_fst,run_snd,Option.bind_some]
  rw [run_ratSumCode O (xs.map f) (by intro q hq; obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hq; exact weightedPlain_nonneg O r S)]
  simp only [Option.bind_some]
  rw [run_listLength]
  simp only [sampleEncode,List.length_map,Option.bind_some]
  rw [run_natRatCode]
  simp only [Option.bind_some,Option.map_some]
  apply run_ratDiv
  · exact List.sum_nonneg (by intro q hq; obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hq; exact weightedPlain_nonneg O r S)
  · positivity
omit M₁ M₂ hO hE₁ hE₂ in
lemma plainMeanCode_source (xs : List (Set (Fin n⊕Fin n))) :
    run O plainMeanCode (r,sampleEncode xs)=some (rationalPair (rationalEmpirical (rationalPlain GS (fun _ => 1)) xs)) := by
  simp only [plainMeanCode,run_compose,run_both,run_snd,Option.bind_some]
  rw [run_countPlainCode,run_listLength]
  simp only [Option.bind_some,Option.map_some]
  rw [run_normalizeRat_pair,countPlainValue_source]
  unfold rationalEmpirical rationalPlain
  dsimp only
  rw [indicator_list_sum]
  simp only [sampleEncode,List.length_map]
lemma ratioCode_source (xs : List (Set (Fin n⊕Fin n))) :
    run O ratioCode (r,sampleEncode xs)=some (rationalPair (rationalRatio GS (fun S => rationalRho n^oracleDeficiency n r O S) xs)) := by
  simp only [ratioCode,run_compose,run_both]
  rw [weightedMeanCode_source M₁ M₂ O hO hE₁ hE₂ r xs,plainMeanCode_source O r xs]
  simp only [Option.bind_some,Option.map_some]
  apply run_ratDiv
  · unfold rationalEmpirical
    apply div_nonneg
    · apply List.sum_nonneg
      intro q hq
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hq
      exact weightedPlain_nonneg O r S
    · positivity
  · unfold rationalEmpirical rationalPlain
    rw [indicator_list_sum]
    positivity
end

section
open Expression
namespace Effect

def historyTickCode {a c} (p : Effect (.prod c (.list a)) (Optional a)) :
    Effect (.prod c (.list a)) (Optional (.prod c (.list a))) :=
  map (retainOption p) (optionMapCode (both (fst >>> fst)
    (both (fst >>> snd) (both snd (constant []) >>> cons) >>> listAppend)))
def historyTickTree {X : Type*} (K : List X → DrawTree (Option X)) (h : List X) : DrawTree (Option (List X)) :=
  (K h).map (Option.map (fun x => h++[x]))
lemma optionRepeat_none {X : Type*} (f : X → DrawTree (Option X)) (k : ℕ) :
    treeRepeat (fun x => match x with | none => .leaf none | some y => f y) k none=.leaf none := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih
lemma iterate_history {X : Type*} (K : List X → DrawTree (Option X)) (k : ℕ) (h : List X) :
    DrawTree.iterate (historyTickTree K) k h=DrawTree.history K k h := by
  rw [←treeRepeat_option]
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [treeRepeat,historyTickTree,DrawTree.map_bind,DrawTree.history,DrawTree.optionBind]
    congr 1
    funext u
    cases u with
    | none => exact optionRepeat_none _ k
    | some x => exact ih (h++[x])
lemma law_historyTickCode {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a c}
    (p : Effect (.prod c (.list a)) (Optional a)) (e : X → Value a) (ctx : Value c)
    (K : List X → DrawTree (Option X)) (h : List X)
    (hp : RealizesLaw O p (optionEncode e) (ctx,h.map e) (K h)) :
    RealizesLaw O (historyTickCode p) (optionEncode (fun h => (ctx,h.map e))) (ctx,h.map e) (historyTickTree K h) := by
  apply law_optionMap O (retainOption p) _ (fun y => ((ctx,h.map e),e y)) _ _ _ (fun x => h++[x])
  · exact law_retainOption O p e (ctx,h.map e) (K h) hp
  · intro x
    simp only [run_both,run_compose,run_fst,run_snd,run_constant,Option.bind_some,Option.map_some]
    change ((run O listAppend (h.map e,[e x])).map fun l => (ctx,l))=_
    rw [run_listAppend]
    simp

def historyCode {a c} (p : Effect (.prod c (.list a)) (Optional a)) :
    Effect (.prod .nat (.prod c (.list a))) (Optional (.prod c (.list a))) := iterateCode (historyTickCode p)
lemma law_historyCode {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a c}
    (p : Effect (.prod c (.list a)) (Optional a)) (e : X → Value a) (ctx : Value c)
    (K : List X → DrawTree (Option X))
    (hp : ∀ h,RealizesLaw O p (optionEncode e) (ctx,h.map e) (K h)) (k : ℕ) (h : List X) :
    RealizesLaw O (historyCode p) (optionEncode (fun h => (ctx,h.map e))) (k,(ctx,h.map e)) (DrawTree.history K k h) := by
  rw [←iterate_history]
  exact law_iterate O (historyTickCode p) _ _ (fun h => law_historyTickCode O p e ctx K h (hp h)) k h
end Effect

open Expression
open scoped BigOperators Classical
namespace Expression

def historyAtCode : Expression (.prod HistoryData .nat) SampleData := both ident (constant []) >>> getDCode
def ratioAtCode : Expression (.prod .nat PhaseInput) NN :=
  both (snd >>> fst >>> fst >>> snd) (both (snd >>> snd) fst >>> historyAtCode) >>> ratioCode

def estimateCode : Expression PhaseInput NN :=
  both (both (constant (b:=.nat) 2) (fst >>> fst >>> fst : Expression PhaseInput .nat) >>> Expression.powCode >>> natRatCode)
    (both (fst >>> snd >>> fst >>> snd >>> rangeCode) ident >>> mapWith ratioAtCode >>> ratProductCode) >>> ratMul

def guardCode : Expression (.prod PhaseInput StateData) NN :=
  applyIf (both (fst >>> fst >>> fst >>> snd) snd >>> deficiencyCode >>> natEqZero)
    (constant (0,1)) (fst >>> estimateCode)
end Expression

lemma historyAtCode_source {n N : ℕ} (O : IndependenceOracle n) (h : List (PhaseSample n N)) (j : ℕ) :
    run O historyAtCode (historyEncode (h.map (observedSets n N)),j)=
      some (sampleEncode (historySample (observedSets n N) h j)) := by
  change run O getDCode ((historyEncode (h.map (observedSets n N)),j),[])=_
  rw [run_getDCode]
  unfold historyEncode historySample
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h[j]? <;> rfl
lemma ratio_nonnegative {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (xs : List (Set (Fin n⊕Fin n))) :
    0≤rationalRatio (pairedSlots n) (fun S => rationalRho n^oracleDeficiency n r O S) xs := by
  unfold rationalRatio rationalEmpirical
  apply div_nonneg
  · apply div_nonneg
    · apply List.sum_nonneg
      intro q hq
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hq
      exact weightedPlain_nonneg O r S
    · positivity
  · apply div_nonneg
    · unfold rationalPlain
      rw [indicator_list_sum]
      positivity
    · positivity
variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (r N L : ℕ)
local notation "GS" => pairedSlots n
include M₁ M₂ hO hE₁ hE₂
lemma ratioAtCode_source (h : List (PhaseSample n N)) (j : ℕ) :
    run O ratioAtCode (j,(params n r N L,historyEncode (h.map (observedSets n N))))=
      some (rationalPair (rationalRatio GS (fun S => rationalRho n^oracleDeficiency n r O S)
        (historySample (observedSets n N) h j))) := by
  simp only [ratioAtCode,run_compose,run_both,run_fst,run_snd,params,Option.bind_some,Option.map_some]
  rw [historyAtCode_source]
  simp only [Option.bind_some,Option.map_some]
  exact ratioCode_source M₁ M₂ O hO hE₁ hE₂ r _
lemma estimateCode_source (h : List (PhaseSample n N)) :
    run O estimateCode (params n r N L,historyEncode (h.map (observedSets n N)))=
      some (rationalPair (oracleEstimate n r O N L h)) := by
  simp only [estimateCode,run_compose,run_both,run_fst,run_snd,run_ident,run_constant,params,Option.bind_some,Option.map_some]
  rw [run_powCode,Option.bind_some,run_natRatCode,Option.bind_some,run_rangeCode]
  simp only [Option.bind_some]
  let f : ℕ → ℚ := fun j => rationalRatio GS (fun S => rationalRho n^oracleDeficiency n r O S)
    (historySample (observedSets n N) h j)
  have hm := run_mapWith_source O ratioAtCode id (fun j => rationalPair (f j))
    (params n r N L,historyEncode (h.map (observedSets n N)))
    (ratioAtCode_source M₁ M₂ O hO hE₁ hE₂ r N L h) (List.range L)
  simp only [List.map_id,params] at hm
  rw [run_compose,hm]
  simp only [Option.bind_some]
  have he : (List.range L).map (fun j => rationalPair (f j))=((List.range L).map f).map rationalPair := by
    simp only [List.map_map,Function.comp_def]
  rw [he,run_ratProductCode O _ (by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact ratio_nonnegative O r _)]
  simp only [Option.bind_some,Option.map_some]
  rw [run_ratMul O _ _ (by positivity) (by
    apply List.prod_nonneg
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact ratio_nonnegative O r _)]
  congr 2
  unfold oracleEstimate
  rw [Nat.cast_pow,Nat.cast_ofNat]
  congr 1
lemma guardCode_source (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    run O guardCode ((params n r N L,historyEncode (h.map (observedSets n N))),stateEncode x.val.val)=
      some (rationalPair (oracleGuard n r O N L h x)) := by
  rw [guardCode,run_applyIf]
  simp only [run_compose,run_both,run_fst,run_snd,params,Option.bind_some,Option.map_some]
  rw [deficiencyCode_source M₁ M₂ O hO hE₁ hE₂ r _ _ (stateEncode_left_length _) (stateEncode_right_length _),
    stateEncode_repr,Option.bind_some,run_natEqZero]
  by_cases hz : oracleDeficiency n r O x.val.val=0
  · simp only [hz,decide_true,Option.bind_some,ite_true]
    simpa only [params,oracleGuard,hz,ite_true] using estimateCode_source M₁ M₂ O hO hE₁ hE₂ r N L h
  · simp only [hz,decide_false,Option.bind_some,Bool.false_eq_true,ite_false,run_constant,oracleGuard]
    rfl
end

section
open Expression
open Effect
open scoped Classical
namespace Effect

def finalGuardCode : Effect PhaseInput (Optional NN) :=
  map (retainOption witnessCode) (optionMapCode guardCode)
def algorithmHistoryCode : Effect AlgorithmParams (Optional PhaseInput) :=
  precompose (both (snd >>> fst >>> snd) (both ident (constant []))) (historyCode phaseCode)
def algorithmCode : Effect AlgorithmParams (Optional NN) := optionBind algorithmHistoryCode finalGuardCode
end Effect
variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r N L : ℕ) (hn : 0<n)
local notation "GS" => pairedSlots n
include M₁ M₂ hO hE₁ hE₂
lemma algorithmHistoryCode_source :
    RealizesLaw O algorithmHistoryCode
      (optionEncode (fun h : List (PhaseSample n N) => (params n r N L,historyEncode (h.map (observedSets n N)))))
      (params n r N L) (DrawTree.history (canonicalPhaseTree n hn r O N L) L []) := by
  apply law_precompose O _ _ _ _ _ _ rfl
  have hh := law_historyCode O phaseCode (fun v : PhaseSample n N => sampleEncode (observedSets n N v))
    (params n r N L) (canonicalPhaseTree n hn r O N L)
    (fun h => by
      simpa only [historyEncode,List.map_map,Function.comp_def] using
        phaseCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn) L []
  simpa only [historyEncode,List.map_map,Function.comp_def,List.map_nil] using hh
lemma finalGuardCode_source (h : List (PhaseSample n N)) :
    RealizesLaw O finalGuardCode (optionEncode rationalPair)
      (params n r N L,historyEncode (h.map (observedSets n N)))
      ((canonicalWitnessTree n hn r O N L h).map (Option.map (oracleGuard n r O N L h))) := by
  apply law_optionMap O (retainOption witnessCode) guardCode
    (fun x : PlainIndex GS => ((params n r N L,historyEncode (h.map (observedSets n N))),stateEncode x.val.val))
    rationalPair _ _ (oracleGuard n r O N L h)
  · exact law_retainOption O witnessCode _ _ _ (witnessCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn)
  · exact guardCode_source M₁ M₂ O hO hE₁ hE₂ r N L h

lemma algorithmCode_source :
    RealizesLaw O algorithmCode (optionEncode rationalPair) (params n r N L)
      (canonicalAlgorithmTree n hn r O N L) := by
  exact law_optionBind O algorithmHistoryCode finalGuardCode
    (fun h : List (PhaseSample n N) => (params n r N L,historyEncode (h.map (observedSets n N))))
    rationalPair (params n r N L) _ _
    (algorithmHistoryCode_source M₁ M₂ O hO hE₁ hE₂ r N L hn)
    (fun h => finalGuardCode_source M₁ M₂ O hO hE₁ hE₂ r N L hn h)
end

open Expression
open scoped Classical
namespace Effect
lemma history_length {X : Type*} (K : List X → DrawTree (Option X)) (k : ℕ) (h : List X) :
    DrawTree.All (fun v => ∀ h',v=some h' → h'.length=h.length+k) (DrawTree.history K k h) := by
  induction k generalizing h with
  | zero => intro h' he; cases he; simp
  | succ k ih =>
    unfold DrawTree.history DrawTree.optionBind
    apply DrawTree.all_bind_of_all (K h) _ (fun _ => True) _ (DrawTree.all_of_forall _ _ (by intros; trivial))
    intro u _
    cases u with
    | none => intro h' he; cases he
    | some x =>
      apply (ih (h++[x])).mono
      intro v hv h' he
      have hh := hv h' he
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1 k] using hh
lemma safe_historyTick : OracleSafe (historyTickCode phaseCode) (bankScope phaseScope) := by
  unfold historyTickCode
  exact oracleSafe_mapControlled _ _ _ (oracleSafe_retainOption _ _ safe_phase) (by repeat first
                                                                                      | assumption
                                                                                      | exact controlled_atomic _ trivial
                                                                                      | exact controlled_wordRange
                                                                                      | exact controlled_boolNot
                                                                                      | exact controlled_boolAnd
                                                                                      | exact controlled_boolOr
                                                                                      | exact controlled_natEqual
                                                                                      | exact controlled_natEqZero
                                                                                      | exact controlled_natSub
                                                                                      | exact controlled_natDiv
                                                                                      | exact controlled_natMod
                                                                                      | exact controlled_natDivRem
                                                                                      | exact controlled_swap
                                                                                      | exact controlled_listLength
                                                                                      | exact controlled_wordLength
                                                                                      | exact controlled_fromList
                                                                                      | exact controlled_listReverse
                                                                                      | exact controlled_listAppend
                                                                                      | exact controlled_productCode
                                                                                      | exact controlled_wordGet
                                                                                      | exact controlled_wordNot
                                                                                      | exact controlled_wordCount
                                                                                      | exact controlled_deficiency
                                                                                      | exact controlled_listAll
                                                                                      | exact controlled_splitAt
                                                                                      | exact controlled_take
                                                                                      | exact controlled_drop
                                                                                      | exact controlled_headD
                                                                                      | exact controlled_getD
                                                                                      | exact controlled_normalizeRat
                                                                                      | exact controlled_ratAdd
                                                                                      | exact controlled_ratMul
                                                                                      | exact controlled_ratDiv
                                                                                      | exact controlled_ratLess
                                                                                      | exact controlled_ratMinOne
                                                                                      | exact controlled_ratSum
                                                                                      | exact controlled_ratProduct
                                                                                      | apply controlled_mapWith
                                                                                      | apply controlled_filterWith
                                                                                      | apply controlled_onLeft
                                                                                      | apply controlled_onRight
                                                                                      | apply controlled_letIn
                                                                                      | apply controlled_applyIf
                                                                                      | apply controlled_compose
                                                                                      | apply controlled_both
                                                                                      | apply controlled_branch
                                                                                      | apply controlled_compose
                                                                                      | apply controlled_both
                                                                                      | apply controlled_branch
                                                                                      | apply controlled_applyIf
                                                                                      | apply controlled_onLeft
                                                                                      | apply controlled_onRight
                                                                                      | apply controlled_letIn)
noncomputable def phaseOptWidth : SizePolynomial :=
  .add (sourceWidthPoly 100) (.constant (width (zeroValue PhaseInput)+3))
lemma phaseOptWidth_bound {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O)
    (S : ℕ) (hm : m.Bounded S) (v : Option m.Hist)
    (hv : ∀ h,v=some h → h.length≤S) :
    width (optionEncode m.phaseValue v)≤phaseOptWidth.eval S := by
  cases v with
  | none =>
    rw [optionEncode,optionalValue,width_pair (a:=.bool) (b:=PhaseInput),width_bool]
    change 2*1+1+width (zeroValue PhaseInput)≤(sourceWidthPoly 100).eval S+(width (zeroValue PhaseInput)+3)
    omega
  | some h =>
    have hw := m.width_phaseValue S hm h (hv h rfl)
    rw [optionEncode,optionalValue,width_pair (a:=.bool) (b:=PhaseInput),width_bool]
    change 2*1+1+width (m.phaseValue h)≤(sourceWidthPoly 100).eval S+(width (zeroValue PhaseInput)+3)
    rw [eval_sourceWidthPoly]
    omega
lemma historyTick_source {n : ℕ} {O : IndependenceOracle n} (m : SamplerModel n O) (h : m.Hist) :
    RealizesLaw O (historyTickCode phaseCode) (optionEncode m.phaseValue) (m.phaseValue h)
      (historyTickTree (canonicalPhaseTree n m.positive m.rank O m.samples m.phases) h) := by
  have hl := law_historyTickCode O phaseCode
    (fun v : PhaseSample n m.samples => sampleEncode (observedSets n m.samples v))
    (params n m.rank m.samples m.phases)
    (canonicalPhaseTree n m.positive m.rank O m.samples m.phases) h (by
      simpa only [SamplerModel.phaseValue,SamplerModel.histValue,historyEncode,List.map_map,Function.comp_def] using
        phaseCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂ m.rank m.samples m.phases h m.positive)
  change RealizesLaw O _ (optionEncode (fun h => m.phaseValue h)) _ _
  simpa only [SamplerModel.phaseValue,SamplerModel.histValue,historyEncode,List.map_map,Function.comp_def] using hl

def historyRepeatScope : OraclePredicate (.prod .nat (Optional PhaseInput)) := fun n O S z =>
  z.1≤S ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ z.2=optionEncode m.phaseValue (some [])
lemma safe_historyRepeat : OracleSafe (repeatCode (optionContinue (historyTickCode phaseCode)))
    (bankScope historyRepeatScope) := by
  apply oracleSafe_repeat_law _ historyRepeatScope (optionScope phaseScope)
    (oracleSafe_optionContinue _ _ safe_historyTick) (.add .input phaseOptWidth)
  · intro n O S k z hz
    obtain ⟨hk,m,hm,rfl⟩ := hz
    exact Nat.add_le_add hk (phaseOptWidth_bound m S hm (some []) (by intro h he; cases he; exact Nat.zero_le S))
  · intro n O S k z hz j hj
    obtain ⟨hk,m,hm,rfl⟩ := hz
    let K := canonicalPhaseTree n m.positive m.rank O m.samples m.phases
    let f := historyTickTree K
    let F : Option m.Hist → DrawTree (Option m.Hist) := fun u => match u with
      | none => .leaf none | some h => f h
    refine ⟨Option m.Hist,optionEncode m.phaseValue,treeRepeat F j (some []),?_,?_⟩
    · apply law_repeat O _ _ F _ j (some [])
      intro u
      change RealizesLaw O (optionContinue (historyTickCode phaseCode)) (optionEncode m.phaseValue)
        (optionEncode m.phaseValue u) (match u with | none => .leaf none | some h => f h)
      cases u <;> exact law_optionContinue O (historyTickCode phaseCode) m.phaseValue m.phaseValue f _
        (fun h => historyTick_source m h)
    · have he : treeRepeat F j (some [])=DrawTree.iterate f j [] := by
        convert treeRepeat_option f j ([] : m.Hist) using 2
        funext u; cases u <;> rfl
      rw [he]
      change DrawTree.All _ (DrawTree.iterate (historyTickTree K) j [])
      rw [iterate_history]
      apply (history_length K j []).mono
      intro v hv
      have hb : ∀ h,v=some h → h.length≤S := by
        intro h he
        have hh := hv h he
        simp only [List.length_nil,Nat.zero_add] at hh
        exact hh.le.trans (hj.trans hk)
      refine ⟨(phaseOptWidth_bound m S hm v hb).trans (Nat.le_add_left _ _),?_⟩
      cases v with
      | none => exact Or.inl rfl
      | some h => exact Or.inr ⟨rfl,m,hm,h,hb h rfl,rfl⟩
def historyInputScope : OraclePredicate (.prod .nat PhaseInput) := fun n O S z =>
  z.1≤S ∧ ∃ (m : SamplerModel n O),m.Bounded S ∧ z.2=m.phaseValue []
lemma historyInputScope_width : ∀ n O S z,historyInputScope n O S z →
    width z≤(SizePolynomial.add (.mul (.constant 2) .input) (.add (.constant 1) (sourceWidthPoly 100))).eval S := by
  intro n O S z hz
  obtain ⟨hk,m,hm,he⟩ := hz
  have hb := (bits_length_le_value z.1).trans hk
  have hw := m.width_phaseValue S hm [] (Nat.zero_le S)
  rw [width_pair (a:=.nat) (b:=PhaseInput),width_nat,he]
  change _≤2*S+(1+(sourceWidthPoly 100).eval S)
  rw [eval_sourceWidthPoly]
  omega
lemma safe_historyCode : OracleSafe (historyCode phaseCode) (bankScope historyInputScope) := by
  unfold historyCode iterateCode
  apply oracleSafe_precompose _ _ historyInputScope historyRepeatScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ historyInputScope_width) safe_historyRepeat
  intro n O S z hz y hy
  cases hy
  obtain ⟨hk,m,hm,he⟩ := hz
  exact ⟨hk,m,hm,by rw [he]; rfl⟩
def algorithmScope : OraclePredicate AlgorithmParams := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ z=params n m.rank m.samples m.phases
lemma algorithmScope_width : ∀ n O S z,algorithmScope n O S z → width z≤(sourceWidthPoly 100).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,rfl⟩ := hz
  rw [eval_sourceWidthPoly]
  exact (width_fst (a:=AlgorithmParams) (b:=HistoryData) (m.phaseValue [])).trans
    (m.width_phaseValue S hm [] (Nat.zero_le S))
lemma safe_algorithmHistory : OracleSafe algorithmHistoryCode (bankScope algorithmScope) := by
  unfold algorithmHistoryCode
  apply oracleSafe_precompose _ _ algorithmScope historyInputScope
    (oracleSafe_controlled _ (by repeat first
                                   | assumption
                                   | exact controlled_atomic _ trivial
                                   | exact controlled_wordRange
                                   | exact controlled_boolNot
                                   | exact controlled_boolAnd
                                   | exact controlled_boolOr
                                   | exact controlled_natEqual
                                   | exact controlled_natEqZero
                                   | exact controlled_natSub
                                   | exact controlled_natDiv
                                   | exact controlled_natMod
                                   | exact controlled_natDivRem
                                   | exact controlled_swap
                                   | exact controlled_listLength
                                   | exact controlled_wordLength
                                   | exact controlled_fromList
                                   | exact controlled_listReverse
                                   | exact controlled_listAppend
                                   | exact controlled_productCode
                                   | exact controlled_wordGet
                                   | exact controlled_wordNot
                                   | exact controlled_wordCount
                                   | exact controlled_deficiency
                                   | exact controlled_listAll
                                   | exact controlled_splitAt
                                   | exact controlled_take
                                   | exact controlled_drop
                                   | exact controlled_headD
                                   | exact controlled_getD
                                   | exact controlled_normalizeRat
                                   | exact controlled_ratAdd
                                   | exact controlled_ratMul
                                   | exact controlled_ratDiv
                                   | exact controlled_ratLess
                                   | exact controlled_ratMinOne
                                   | exact controlled_ratSum
                                   | exact controlled_ratProduct
                                   | apply controlled_mapWith
                                   | apply controlled_filterWith
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn
                                   | apply controlled_applyIf
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_compose
                                   | apply controlled_both
                                   | apply controlled_branch
                                   | apply controlled_applyIf
                                   | apply controlled_onLeft
                                   | apply controlled_onRight
                                   | apply controlled_letIn) _ _ algorithmScope_width) safe_historyCode
  intro n O S z hz y hy
  obtain ⟨m,hm,rfl⟩ := hz
  cases hy
  exact ⟨hm.2.2.2.1,m,hm,rfl⟩
end Effect

open Expression
lemma attrSafe_fst {a b c : DataType} (p : Expression a c) (A : Attribute a)
    (hp : AttrSafe p A) : AttrSafe (fst >>> p) (fun S (z : Value (.prod a b)) => A S z.1) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨.add .input f,fun O S x hx => ?_⟩
  have hw := (width_fst (a:=a) (b:=b) x).trans hx.1
  apply safe_compose O fst p x
  · exact ⟨hx.1.trans (Nat.le_add_right _ _),fun y hy => by cases hy; exact hw.trans (Nat.le_add_right _ _),trivial⟩
  · intro y hy
    cases hy
    exact safe_mono p x.1 (hf O S x.1 ⟨hw,hx.2⟩) (Nat.le_add_left _ _)
lemma attrSafe_snd {a b c : DataType} (p : Expression b c) (A : Attribute b)
    (hp : AttrSafe p A) : AttrSafe (snd >>> p) (fun S (z : Value (.prod a b)) => A S z.2) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨.add .input f,fun O S x hx => ?_⟩
  have hw := (width_snd (a:=a) (b:=b) x).trans hx.1
  apply safe_compose O snd p x
  · exact ⟨hx.1.trans (Nat.le_add_right _ _),fun y hy => by cases hy; exact hw.trans (Nat.le_add_right _ _),trivial⟩
  · intro y hy
    cases hy
    exact safe_mono p x.2 (hf O S x.2 ⟨hw,hx.2⟩) (Nat.le_add_left _ _)

lemma attrSafe_shift {a b : DataType} (p : Expression a b) (A : Attribute a)
    (hp : AttrSafe p A) : AttrSafe p (fun S x => A (S+1) x) := by
  apply polySafe_mono p (polySafe_reparam p _ hp (.add .input (.constant 1)))
  intro S x hx
  exact ⟨hx.1.trans (Nat.le_add_right S 1),hx.2⟩
lemma attr_anneal : AttrSafe annealCode weightAttr :=
  polySafe_mono annealCode polySafe_anneal (by intro S x hx; exact ⟨hx.1,hx.2.1,hx.2.2⟩)
lemma attr_weightedPlain : AttrSafe weightedPlainCode (fun S z => z.1≤S) := by
  unfold weightedPlainCode
  apply attrSafe_applyIf _ _ _ _ (by intro S T h z hz; exact hz.trans h)
    (attrSafe_controlled _ (by have h := controlled_plainCode; repeat first
                                                                 | assumption
                                                                 | exact controlled_atomic _ trivial
                                                                 | exact controlled_wordRange
                                                                 | exact controlled_boolNot
                                                                 | exact controlled_boolAnd
                                                                 | exact controlled_boolOr
                                                                 | exact controlled_natEqual
                                                                 | exact controlled_natEqZero
                                                                 | exact controlled_natSub
                                                                 | exact controlled_natDiv
                                                                 | exact controlled_natMod
                                                                 | exact controlled_natDivRem
                                                                 | exact controlled_swap
                                                                 | exact controlled_listLength
                                                                 | exact controlled_wordLength
                                                                 | exact controlled_fromList
                                                                 | exact controlled_listReverse
                                                                 | exact controlled_listAppend
                                                                 | exact controlled_productCode
                                                                 | exact controlled_wordGet
                                                                 | exact controlled_wordNot
                                                                 | exact controlled_wordCount
                                                                 | exact controlled_deficiency
                                                                 | exact controlled_listAll
                                                                 | exact controlled_splitAt
                                                                 | exact controlled_take
                                                                 | exact controlled_drop
                                                                 | exact controlled_headD
                                                                 | exact controlled_getD
                                                                 | exact controlled_normalizeRat
                                                                 | exact controlled_ratAdd
                                                                 | exact controlled_ratMul
                                                                 | exact controlled_ratDiv
                                                                 | exact controlled_ratLess
                                                                 | exact controlled_ratMinOne
                                                                 | exact controlled_ratSum
                                                                 | exact controlled_ratProduct
                                                                 | apply controlled_mapWith
                                                                 | apply controlled_filterWith
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_compose
                                                                 | apply controlled_both
                                                                 | apply controlled_branch
                                                                 | apply controlled_applyIf
                                                                 | apply controlled_onLeft
                                                                 | apply controlled_onRight
                                                                 | apply controlled_letIn) _) (attrSafe_controlled _ (by repeat first
                                                                                                   | assumption
                                                                                                   | exact controlled_atomic _ trivial
                                                                                                   | exact controlled_wordRange
                                                                                                   | exact controlled_boolNot
                                                                                                   | exact controlled_boolAnd
                                                                                                   | exact controlled_boolOr
                                                                                                   | exact controlled_natEqual
                                                                                                   | exact controlled_natEqZero
                                                                                                   | exact controlled_natSub
                                                                                                   | exact controlled_natDiv
                                                                                                   | exact controlled_natMod
                                                                                                   | exact controlled_natDivRem
                                                                                                   | exact controlled_swap
                                                                                                   | exact controlled_listLength
                                                                                                   | exact controlled_wordLength
                                                                                                   | exact controlled_fromList
                                                                                                   | exact controlled_listReverse
                                                                                                   | exact controlled_listAppend
                                                                                                   | exact controlled_productCode
                                                                                                   | exact controlled_wordGet
                                                                                                   | exact controlled_wordNot
                                                                                                   | exact controlled_wordCount
                                                                                                   | exact controlled_deficiency
                                                                                                   | exact controlled_listAll
                                                                                                   | exact controlled_splitAt
                                                                                                   | exact controlled_take
                                                                                                   | exact controlled_drop
                                                                                                   | exact controlled_headD
                                                                                                   | exact controlled_getD
                                                                                                   | exact controlled_normalizeRat
                                                                                                   | exact controlled_ratAdd
                                                                                                   | exact controlled_ratMul
                                                                                                   | exact controlled_ratDiv
                                                                                                   | exact controlled_ratLess
                                                                                                   | exact controlled_ratMinOne
                                                                                                   | exact controlled_ratSum
                                                                                                   | exact controlled_ratProduct
                                                                                                   | apply controlled_mapWith
                                                                                                   | apply controlled_filterWith
                                                                                                   | apply controlled_onLeft
                                                                                                   | apply controlled_onRight
                                                                                                   | apply controlled_letIn
                                                                                                   | apply controlled_applyIf
                                                                                                   | apply controlled_compose
                                                                                                   | apply controlled_both
                                                                                                   | apply controlled_branch
                                                                                                   | apply controlled_compose
                                                                                                   | apply controlled_both
                                                                                                   | apply controlled_branch
                                                                                                   | apply controlled_applyIf
                                                                                                   | apply controlled_onLeft
                                                                                                   | apply controlled_onRight
                                                                                                   | apply controlled_letIn) _)
  apply attrSafe_pull _ annealCode _ (fun S z => weightAttr (S+1) z) (by repeat first
                                                                           | assumption
                                                                           | exact controlled_atomic _ trivial
                                                                           | exact controlled_wordRange
                                                                           | exact controlled_boolNot
                                                                           | exact controlled_boolAnd
                                                                           | exact controlled_boolOr
                                                                           | exact controlled_natEqual
                                                                           | exact controlled_natEqZero
                                                                           | exact controlled_natSub
                                                                           | exact controlled_natDiv
                                                                           | exact controlled_natMod
                                                                           | exact controlled_natDivRem
                                                                           | exact controlled_swap
                                                                           | exact controlled_listLength
                                                                           | exact controlled_wordLength
                                                                           | exact controlled_fromList
                                                                           | exact controlled_listReverse
                                                                           | exact controlled_listAppend
                                                                           | exact controlled_productCode
                                                                           | exact controlled_wordGet
                                                                           | exact controlled_wordNot
                                                                           | exact controlled_wordCount
                                                                           | exact controlled_deficiency
                                                                           | exact controlled_listAll
                                                                           | exact controlled_splitAt
                                                                           | exact controlled_take
                                                                           | exact controlled_drop
                                                                           | exact controlled_headD
                                                                           | exact controlled_getD
                                                                           | exact controlled_normalizeRat
                                                                           | exact controlled_ratAdd
                                                                           | exact controlled_ratMul
                                                                           | exact controlled_ratDiv
                                                                           | exact controlled_ratLess
                                                                           | exact controlled_ratMinOne
                                                                           | exact controlled_ratSum
                                                                           | exact controlled_ratProduct
                                                                           | apply controlled_mapWith
                                                                           | apply controlled_filterWith
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn)
    (attrSafe_shift _ _ attr_anneal)
  · intro S T h z hz
    exact weightAttr_mono _ _ (Nat.add_le_add_right h 1) z hz
  · intro n O S z hz y hy
    cases hy
    exact ⟨hz.trans (Nat.le_add_right S 1),Nat.le_add_left 1 S⟩
lemma attr_weightedList : AttrSafe weightedListCode (fun S z => z.1≤S) := by
  unfold weightedListCode
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod SampleData .nat)) => ∀ x∈z.1,z.2≤S) (by repeat first
                                                                                               | assumption
                                                                                               | exact controlled_atomic _ trivial
                                                                                               | exact controlled_wordRange
                                                                                               | exact controlled_boolNot
                                                                                               | exact controlled_boolAnd
                                                                                               | exact controlled_boolOr
                                                                                               | exact controlled_natEqual
                                                                                               | exact controlled_natEqZero
                                                                                               | exact controlled_natSub
                                                                                               | exact controlled_natDiv
                                                                                               | exact controlled_natMod
                                                                                               | exact controlled_natDivRem
                                                                                               | exact controlled_swap
                                                                                               | exact controlled_listLength
                                                                                               | exact controlled_wordLength
                                                                                               | exact controlled_fromList
                                                                                               | exact controlled_listReverse
                                                                                               | exact controlled_listAppend
                                                                                               | exact controlled_productCode
                                                                                               | exact controlled_wordGet
                                                                                               | exact controlled_wordNot
                                                                                               | exact controlled_wordCount
                                                                                               | exact controlled_deficiency
                                                                                               | exact controlled_listAll
                                                                                               | exact controlled_splitAt
                                                                                               | exact controlled_take
                                                                                               | exact controlled_drop
                                                                                               | exact controlled_headD
                                                                                               | exact controlled_getD
                                                                                               | exact controlled_normalizeRat
                                                                                               | exact controlled_ratAdd
                                                                                               | exact controlled_ratMul
                                                                                               | exact controlled_ratDiv
                                                                                               | exact controlled_ratLess
                                                                                               | exact controlled_ratMinOne
                                                                                               | exact controlled_ratSum
                                                                                               | exact controlled_ratProduct
                                                                                               | apply controlled_mapWith
                                                                                               | apply controlled_filterWith
                                                                                               | apply controlled_onLeft
                                                                                               | apply controlled_onRight
                                                                                               | apply controlled_letIn
                                                                                               | apply controlled_applyIf
                                                                                               | apply controlled_compose
                                                                                               | apply controlled_both
                                                                                               | apply controlled_branch
                                                                                               | apply controlled_compose
                                                                                               | apply controlled_both
                                                                                               | apply controlled_branch
                                                                                               | apply controlled_applyIf
                                                                                               | apply controlled_onLeft
                                                                                               | apply controlled_onRight
                                                                                               | apply controlled_letIn)
  · apply attrSafe_mapWith _ (fun S (z : Value (.prod StateData .nat)) => z.2≤S) (by intro S T h z hz; exact hz.trans h)
    apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat StateData)) => z.1≤S) (by repeat first
                                                                                        | assumption
                                                                                        | exact controlled_atomic _ trivial
                                                                                        | exact controlled_wordRange
                                                                                        | exact controlled_boolNot
                                                                                        | exact controlled_boolAnd
                                                                                        | exact controlled_boolOr
                                                                                        | exact controlled_natEqual
                                                                                        | exact controlled_natEqZero
                                                                                        | exact controlled_natSub
                                                                                        | exact controlled_natDiv
                                                                                        | exact controlled_natMod
                                                                                        | exact controlled_natDivRem
                                                                                        | exact controlled_swap
                                                                                        | exact controlled_listLength
                                                                                        | exact controlled_wordLength
                                                                                        | exact controlled_fromList
                                                                                        | exact controlled_listReverse
                                                                                        | exact controlled_listAppend
                                                                                        | exact controlled_productCode
                                                                                        | exact controlled_wordGet
                                                                                        | exact controlled_wordNot
                                                                                        | exact controlled_wordCount
                                                                                        | exact controlled_deficiency
                                                                                        | exact controlled_listAll
                                                                                        | exact controlled_splitAt
                                                                                        | exact controlled_take
                                                                                        | exact controlled_drop
                                                                                        | exact controlled_headD
                                                                                        | exact controlled_getD
                                                                                        | exact controlled_normalizeRat
                                                                                        | exact controlled_ratAdd
                                                                                        | exact controlled_ratMul
                                                                                        | exact controlled_ratDiv
                                                                                        | exact controlled_ratLess
                                                                                        | exact controlled_ratMinOne
                                                                                        | exact controlled_ratSum
                                                                                        | exact controlled_ratProduct
                                                                                        | apply controlled_mapWith
                                                                                        | apply controlled_filterWith
                                                                                        | apply controlled_onLeft
                                                                                        | apply controlled_onRight
                                                                                        | apply controlled_letIn
                                                                                        | apply controlled_applyIf
                                                                                        | apply controlled_compose
                                                                                        | apply controlled_both
                                                                                        | apply controlled_branch
                                                                                        | apply controlled_compose
                                                                                        | apply controlled_both
                                                                                        | apply controlled_branch
                                                                                        | apply controlled_applyIf
                                                                                        | apply controlled_onLeft
                                                                                        | apply controlled_onRight
                                                                                        | apply controlled_letIn) attr_weightedPlain
    · intro S T h z hz; exact hz.trans h
    · intro n O S z hz y hy; cases hy; exact hz
  · intro S T h z hz x hx; exact (hz x hx).trans h
  · intro n O S z hz y hy; cases hy; exact fun _ _ => hz
lemma controlled_plainMean : Controlled plainMeanCode := by
  have h := controlled_countPlain
  unfold plainMeanCode; repeat first
                          | assumption
                          | exact controlled_atomic _ trivial
                          | exact controlled_wordRange
                          | exact controlled_boolNot
                          | exact controlled_boolAnd
                          | exact controlled_boolOr
                          | exact controlled_natEqual
                          | exact controlled_natEqZero
                          | exact controlled_natSub
                          | exact controlled_natDiv
                          | exact controlled_natMod
                          | exact controlled_natDivRem
                          | exact controlled_swap
                          | exact controlled_listLength
                          | exact controlled_wordLength
                          | exact controlled_fromList
                          | exact controlled_listReverse
                          | exact controlled_listAppend
                          | exact controlled_productCode
                          | exact controlled_wordGet
                          | exact controlled_wordNot
                          | exact controlled_wordCount
                          | exact controlled_deficiency
                          | exact controlled_listAll
                          | exact controlled_splitAt
                          | exact controlled_take
                          | exact controlled_drop
                          | exact controlled_headD
                          | exact controlled_getD
                          | exact controlled_normalizeRat
                          | exact controlled_ratAdd
                          | exact controlled_ratMul
                          | exact controlled_ratDiv
                          | exact controlled_ratLess
                          | exact controlled_ratMinOne
                          | exact controlled_ratSum
                          | exact controlled_ratProduct
                          | apply controlled_mapWith
                          | apply controlled_filterWith
                          | apply controlled_onLeft
                          | apply controlled_onRight
                          | apply controlled_letIn
                          | apply controlled_applyIf
                          | apply controlled_compose
                          | apply controlled_both
                          | apply controlled_branch
                          | apply controlled_compose
                          | apply controlled_both
                          | apply controlled_branch
                          | apply controlled_applyIf
                          | apply controlled_onLeft
                          | apply controlled_onRight
                          | apply controlled_letIn
lemma attr_weightedMean : AttrSafe weightedMeanCode (fun S z => z.1≤S) := by
  unfold weightedMeanCode Expression.letIn
  apply attrSafe_post
  · exact attrSafe_both _ _ _ (attrSafe_controlled _ (by repeat first
                                                           | assumption
                                                           | exact controlled_atomic _ trivial
                                                           | exact controlled_wordRange
                                                           | exact controlled_boolNot
                                                           | exact controlled_boolAnd
                                                           | exact controlled_boolOr
                                                           | exact controlled_natEqual
                                                           | exact controlled_natEqZero
                                                           | exact controlled_natSub
                                                           | exact controlled_natDiv
                                                           | exact controlled_natMod
                                                           | exact controlled_natDivRem
                                                           | exact controlled_swap
                                                           | exact controlled_listLength
                                                           | exact controlled_wordLength
                                                           | exact controlled_fromList
                                                           | exact controlled_listReverse
                                                           | exact controlled_listAppend
                                                           | exact controlled_productCode
                                                           | exact controlled_wordGet
                                                           | exact controlled_wordNot
                                                           | exact controlled_wordCount
                                                           | exact controlled_deficiency
                                                           | exact controlled_listAll
                                                           | exact controlled_splitAt
                                                           | exact controlled_take
                                                           | exact controlled_drop
                                                           | exact controlled_headD
                                                           | exact controlled_getD
                                                           | exact controlled_normalizeRat
                                                           | exact controlled_ratAdd
                                                           | exact controlled_ratMul
                                                           | exact controlled_ratDiv
                                                           | exact controlled_ratLess
                                                           | exact controlled_ratMinOne
                                                           | exact controlled_ratSum
                                                           | exact controlled_ratProduct
                                                           | apply controlled_mapWith
                                                           | apply controlled_filterWith
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn
                                                           | apply controlled_applyIf
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_compose
                                                           | apply controlled_both
                                                           | apply controlled_branch
                                                           | apply controlled_applyIf
                                                           | apply controlled_onLeft
                                                           | apply controlled_onRight
                                                           | apply controlled_letIn) _) attr_weightedList
  · unfold natRatCode; repeat first
                         | assumption
                         | exact controlled_atomic _ trivial
                         | exact controlled_wordRange
                         | exact controlled_boolNot
                         | exact controlled_boolAnd
                         | exact controlled_boolOr
                         | exact controlled_natEqual
                         | exact controlled_natEqZero
                         | exact controlled_natSub
                         | exact controlled_natDiv
                         | exact controlled_natMod
                         | exact controlled_natDivRem
                         | exact controlled_swap
                         | exact controlled_listLength
                         | exact controlled_wordLength
                         | exact controlled_fromList
                         | exact controlled_listReverse
                         | exact controlled_listAppend
                         | exact controlled_productCode
                         | exact controlled_wordGet
                         | exact controlled_wordNot
                         | exact controlled_wordCount
                         | exact controlled_deficiency
                         | exact controlled_listAll
                         | exact controlled_splitAt
                         | exact controlled_take
                         | exact controlled_drop
                         | exact controlled_headD
                         | exact controlled_getD
                         | exact controlled_normalizeRat
                         | exact controlled_ratAdd
                         | exact controlled_ratMul
                         | exact controlled_ratDiv
                         | exact controlled_ratLess
                         | exact controlled_ratMinOne
                         | exact controlled_ratSum
                         | exact controlled_ratProduct
                         | apply controlled_mapWith
                         | apply controlled_filterWith
                         | apply controlled_onLeft
                         | apply controlled_onRight
                         | apply controlled_letIn
                         | apply controlled_applyIf
                         | apply controlled_compose
                         | apply controlled_both
                         | apply controlled_branch
                         | apply controlled_compose
                         | apply controlled_both
                         | apply controlled_branch
                         | apply controlled_applyIf
                         | apply controlled_onLeft
                         | apply controlled_onRight
                         | apply controlled_letIn
lemma attr_ratio : AttrSafe ratioCode (fun S z => z.1≤S) := by
  unfold ratioCode
  exact attrSafe_post _ _ _ (attrSafe_both _ _ _ attr_weightedMean
    (attrSafe_controlled _ controlled_plainMean _)) controlled_ratDiv
lemma controlled_historyAt : Controlled historyAtCode := by unfold historyAtCode; repeat first
                                                                                    | assumption
                                                                                    | exact controlled_atomic _ trivial
                                                                                    | exact controlled_wordRange
                                                                                    | exact controlled_boolNot
                                                                                    | exact controlled_boolAnd
                                                                                    | exact controlled_boolOr
                                                                                    | exact controlled_natEqual
                                                                                    | exact controlled_natEqZero
                                                                                    | exact controlled_natSub
                                                                                    | exact controlled_natDiv
                                                                                    | exact controlled_natMod
                                                                                    | exact controlled_natDivRem
                                                                                    | exact controlled_swap
                                                                                    | exact controlled_listLength
                                                                                    | exact controlled_wordLength
                                                                                    | exact controlled_fromList
                                                                                    | exact controlled_listReverse
                                                                                    | exact controlled_listAppend
                                                                                    | exact controlled_productCode
                                                                                    | exact controlled_wordGet
                                                                                    | exact controlled_wordNot
                                                                                    | exact controlled_wordCount
                                                                                    | exact controlled_deficiency
                                                                                    | exact controlled_listAll
                                                                                    | exact controlled_splitAt
                                                                                    | exact controlled_take
                                                                                    | exact controlled_drop
                                                                                    | exact controlled_headD
                                                                                    | exact controlled_getD
                                                                                    | exact controlled_normalizeRat
                                                                                    | exact controlled_ratAdd
                                                                                    | exact controlled_ratMul
                                                                                    | exact controlled_ratDiv
                                                                                    | exact controlled_ratLess
                                                                                    | exact controlled_ratMinOne
                                                                                    | exact controlled_ratSum
                                                                                    | exact controlled_ratProduct
                                                                                    | apply controlled_mapWith
                                                                                    | apply controlled_filterWith
                                                                                    | apply controlled_onLeft
                                                                                    | apply controlled_onRight
                                                                                    | apply controlled_letIn
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_onLeft
                                                                                    | apply controlled_onRight
                                                                                    | apply controlled_letIn
lemma attr_ratioAt : AttrSafe ratioAtCode (fun S z => z.2.1.1.2≤S) := by
  unfold ratioAtCode
  apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat SampleData)) => z.1≤S) (by have h := controlled_historyAt; repeat first
                                                                                                                       | assumption
                                                                                                                       | exact controlled_atomic _ trivial
                                                                                                                       | exact controlled_wordRange
                                                                                                                       | exact controlled_boolNot
                                                                                                                       | exact controlled_boolAnd
                                                                                                                       | exact controlled_boolOr
                                                                                                                       | exact controlled_natEqual
                                                                                                                       | exact controlled_natEqZero
                                                                                                                       | exact controlled_natSub
                                                                                                                       | exact controlled_natDiv
                                                                                                                       | exact controlled_natMod
                                                                                                                       | exact controlled_natDivRem
                                                                                                                       | exact controlled_swap
                                                                                                                       | exact controlled_listLength
                                                                                                                       | exact controlled_wordLength
                                                                                                                       | exact controlled_fromList
                                                                                                                       | exact controlled_listReverse
                                                                                                                       | exact controlled_listAppend
                                                                                                                       | exact controlled_productCode
                                                                                                                       | exact controlled_wordGet
                                                                                                                       | exact controlled_wordNot
                                                                                                                       | exact controlled_wordCount
                                                                                                                       | exact controlled_deficiency
                                                                                                                       | exact controlled_listAll
                                                                                                                       | exact controlled_splitAt
                                                                                                                       | exact controlled_take
                                                                                                                       | exact controlled_drop
                                                                                                                       | exact controlled_headD
                                                                                                                       | exact controlled_getD
                                                                                                                       | exact controlled_normalizeRat
                                                                                                                       | exact controlled_ratAdd
                                                                                                                       | exact controlled_ratMul
                                                                                                                       | exact controlled_ratDiv
                                                                                                                       | exact controlled_ratLess
                                                                                                                       | exact controlled_ratMinOne
                                                                                                                       | exact controlled_ratSum
                                                                                                                       | exact controlled_ratProduct
                                                                                                                       | apply controlled_mapWith
                                                                                                                       | apply controlled_filterWith
                                                                                                                       | apply controlled_onLeft
                                                                                                                       | apply controlled_onRight
                                                                                                                       | apply controlled_letIn
                                                                                                                       | apply controlled_applyIf
                                                                                                                       | apply controlled_compose
                                                                                                                       | apply controlled_both
                                                                                                                       | apply controlled_branch
                                                                                                                       | apply controlled_compose
                                                                                                                       | apply controlled_both
                                                                                                                       | apply controlled_branch
                                                                                                                       | apply controlled_applyIf
                                                                                                                       | apply controlled_onLeft
                                                                                                                       | apply controlled_onRight
                                                                                                                       | apply controlled_letIn) attr_ratio
  · intro S T h z hz; exact hz.trans h
  · intro n O S z hz y hy
    have he : z.2.1.1.2=y.1 := Option.some.inj (run_both_parts O _ _ z y hy).1
    exact he ▸ hz
lemma attr_pow : AttrSafe Expression.powCode (fun S z => z.2≤S) := by
  apply polySafe_mono _ polySafe_powCode
  intro S z hz
  exact ⟨(width_fst (a:=.nat) (b:=.nat) z).trans hz.1,hz.2⟩
def estimatorAttr (S : ℕ) (z : Value PhaseInput) : Prop :=
  z.1.1.1≤S ∧ z.1.1.2≤S ∧ z.1.2.1.2≤S
lemma estimatorAttr_mono : Attribute.Mono (a:=PhaseInput) estimatorAttr := by
  intro S T h z hz; exact ⟨hz.1.trans h,hz.2.1.trans h,hz.2.2.trans h⟩
lemma attr_estimate : AttrSafe estimateCode estimatorAttr := by
  unfold estimateCode
  apply attrSafe_post
  · apply attrSafe_both
    · apply attrSafe_pull _ _ _ (fun S (z : Value (.prod .nat .nat)) => z.2≤S) (by repeat first
                                                                                     | assumption
                                                                                     | exact controlled_atomic _ trivial
                                                                                     | exact controlled_wordRange
                                                                                     | exact controlled_boolNot
                                                                                     | exact controlled_boolAnd
                                                                                     | exact controlled_boolOr
                                                                                     | exact controlled_natEqual
                                                                                     | exact controlled_natEqZero
                                                                                     | exact controlled_natSub
                                                                                     | exact controlled_natDiv
                                                                                     | exact controlled_natMod
                                                                                     | exact controlled_natDivRem
                                                                                     | exact controlled_swap
                                                                                     | exact controlled_listLength
                                                                                     | exact controlled_wordLength
                                                                                     | exact controlled_fromList
                                                                                     | exact controlled_listReverse
                                                                                     | exact controlled_listAppend
                                                                                     | exact controlled_productCode
                                                                                     | exact controlled_wordGet
                                                                                     | exact controlled_wordNot
                                                                                     | exact controlled_wordCount
                                                                                     | exact controlled_deficiency
                                                                                     | exact controlled_listAll
                                                                                     | exact controlled_splitAt
                                                                                     | exact controlled_take
                                                                                     | exact controlled_drop
                                                                                     | exact controlled_headD
                                                                                     | exact controlled_getD
                                                                                     | exact controlled_normalizeRat
                                                                                     | exact controlled_ratAdd
                                                                                     | exact controlled_ratMul
                                                                                     | exact controlled_ratDiv
                                                                                     | exact controlled_ratLess
                                                                                     | exact controlled_ratMinOne
                                                                                     | exact controlled_ratSum
                                                                                     | exact controlled_ratProduct
                                                                                     | apply controlled_mapWith
                                                                                     | apply controlled_filterWith
                                                                                     | apply controlled_onLeft
                                                                                     | apply controlled_onRight
                                                                                     | apply controlled_letIn
                                                                                     | apply controlled_applyIf
                                                                                     | apply controlled_compose
                                                                                     | apply controlled_both
                                                                                     | apply controlled_branch
                                                                                     | apply controlled_compose
                                                                                     | apply controlled_both
                                                                                     | apply controlled_branch
                                                                                     | apply controlled_applyIf
                                                                                     | apply controlled_onLeft
                                                                                     | apply controlled_onRight
                                                                                     | apply controlled_letIn)
      · exact attrSafe_post _ _ _ attr_pow (by unfold natRatCode; repeat first
                                                                    | assumption
                                                                    | exact controlled_atomic _ trivial
                                                                    | exact controlled_wordRange
                                                                    | exact controlled_boolNot
                                                                    | exact controlled_boolAnd
                                                                    | exact controlled_boolOr
                                                                    | exact controlled_natEqual
                                                                    | exact controlled_natEqZero
                                                                    | exact controlled_natSub
                                                                    | exact controlled_natDiv
                                                                    | exact controlled_natMod
                                                                    | exact controlled_natDivRem
                                                                    | exact controlled_swap
                                                                    | exact controlled_listLength
                                                                    | exact controlled_wordLength
                                                                    | exact controlled_fromList
                                                                    | exact controlled_listReverse
                                                                    | exact controlled_listAppend
                                                                    | exact controlled_productCode
                                                                    | exact controlled_wordGet
                                                                    | exact controlled_wordNot
                                                                    | exact controlled_wordCount
                                                                    | exact controlled_deficiency
                                                                    | exact controlled_listAll
                                                                    | exact controlled_splitAt
                                                                    | exact controlled_take
                                                                    | exact controlled_drop
                                                                    | exact controlled_headD
                                                                    | exact controlled_getD
                                                                    | exact controlled_normalizeRat
                                                                    | exact controlled_ratAdd
                                                                    | exact controlled_ratMul
                                                                    | exact controlled_ratDiv
                                                                    | exact controlled_ratLess
                                                                    | exact controlled_ratMinOne
                                                                    | exact controlled_ratSum
                                                                    | exact controlled_ratProduct
                                                                    | apply controlled_mapWith
                                                                    | apply controlled_filterWith
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn)
      · intro S T h z hz; exact hz.trans h
      · intro n O S z hz y hy; cases hy; exact hz.1
    · apply attrSafe_compose _ _ _ (fun S (z : Value (.prod (.list .nat) PhaseInput)) => ∀ i∈z.1,z.2.1.1.2≤S)
      · apply attrSafe_both
        · apply attrSafe_mono _ (attrSafe_fst _ _ (attrSafe_snd _ _ (attrSafe_fst _ _ (attrSafe_snd _ _ attr_rangeCode))))
          intro S z hz; exact hz.2.2
        · exact attrSafe_controlled _ (by repeat first
                                            | assumption
                                            | exact controlled_atomic _ trivial
                                            | exact controlled_wordRange
                                            | exact controlled_boolNot
                                            | exact controlled_boolAnd
                                            | exact controlled_boolOr
                                            | exact controlled_natEqual
                                            | exact controlled_natEqZero
                                            | exact controlled_natSub
                                            | exact controlled_natDiv
                                            | exact controlled_natMod
                                            | exact controlled_natDivRem
                                            | exact controlled_swap
                                            | exact controlled_listLength
                                            | exact controlled_wordLength
                                            | exact controlled_fromList
                                            | exact controlled_listReverse
                                            | exact controlled_listAppend
                                            | exact controlled_productCode
                                            | exact controlled_wordGet
                                            | exact controlled_wordNot
                                            | exact controlled_wordCount
                                            | exact controlled_deficiency
                                            | exact controlled_listAll
                                            | exact controlled_splitAt
                                            | exact controlled_take
                                            | exact controlled_drop
                                            | exact controlled_headD
                                            | exact controlled_getD
                                            | exact controlled_normalizeRat
                                            | exact controlled_ratAdd
                                            | exact controlled_ratMul
                                            | exact controlled_ratDiv
                                            | exact controlled_ratLess
                                            | exact controlled_ratMinOne
                                            | exact controlled_ratSum
                                            | exact controlled_ratProduct
                                            | apply controlled_mapWith
                                            | apply controlled_filterWith
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn
                                            | apply controlled_applyIf
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_applyIf
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn) _
      · apply attrSafe_post _ _ _ _ controlled_ratProduct
        exact attrSafe_mapWith _ (fun S (z : Value (.prod .nat PhaseInput)) => z.2.1.1.2≤S)
          (by intro S T h z hz; exact hz.trans h) attr_ratioAt
      · intro S T h z hz i hi; exact (hz i hi).trans h
      · intro n O S z hz y hy
        have he : z=y.2 := Option.some.inj (run_both_parts O _ _ z y hy).2
        intro i hi
        rw [←he]; exact hz.2.1
  · exact controlled_ratMul
lemma attr_guard : AttrSafe guardCode (fun S z => estimatorAttr S z.1) := by
  unfold guardCode
  apply attrSafe_applyIf _ _ _ _ (fun S T h (z : Value (.prod PhaseInput StateData)) hz => estimatorAttr_mono S T h z.1 hz)
    (attrSafe_controlled _ (by repeat first
                                 | assumption
                                 | exact controlled_atomic _ trivial
                                 | exact controlled_wordRange
                                 | exact controlled_boolNot
                                 | exact controlled_boolAnd
                                 | exact controlled_boolOr
                                 | exact controlled_natEqual
                                 | exact controlled_natEqZero
                                 | exact controlled_natSub
                                 | exact controlled_natDiv
                                 | exact controlled_natMod
                                 | exact controlled_natDivRem
                                 | exact controlled_swap
                                 | exact controlled_listLength
                                 | exact controlled_wordLength
                                 | exact controlled_fromList
                                 | exact controlled_listReverse
                                 | exact controlled_listAppend
                                 | exact controlled_productCode
                                 | exact controlled_wordGet
                                 | exact controlled_wordNot
                                 | exact controlled_wordCount
                                 | exact controlled_deficiency
                                 | exact controlled_listAll
                                 | exact controlled_splitAt
                                 | exact controlled_take
                                 | exact controlled_drop
                                 | exact controlled_headD
                                 | exact controlled_getD
                                 | exact controlled_normalizeRat
                                 | exact controlled_ratAdd
                                 | exact controlled_ratMul
                                 | exact controlled_ratDiv
                                 | exact controlled_ratLess
                                 | exact controlled_ratMinOne
                                 | exact controlled_ratSum
                                 | exact controlled_ratProduct
                                 | apply controlled_mapWith
                                 | apply controlled_filterWith
                                 | apply controlled_onLeft
                                 | apply controlled_onRight
                                 | apply controlled_letIn
                                 | apply controlled_applyIf
                                 | apply controlled_compose
                                 | apply controlled_both
                                 | apply controlled_branch
                                 | apply controlled_compose
                                 | apply controlled_both
                                 | apply controlled_branch
                                 | apply controlled_applyIf
                                 | apply controlled_onLeft
                                 | apply controlled_onRight
                                 | apply controlled_letIn) _) (attrSafe_controlled _ (by repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | exact controlled_wordRange
                                                                   | exact controlled_boolNot
                                                                   | exact controlled_boolAnd
                                                                   | exact controlled_boolOr
                                                                   | exact controlled_natEqual
                                                                   | exact controlled_natEqZero
                                                                   | exact controlled_natSub
                                                                   | exact controlled_natDiv
                                                                   | exact controlled_natMod
                                                                   | exact controlled_natDivRem
                                                                   | exact controlled_swap
                                                                   | exact controlled_listLength
                                                                   | exact controlled_wordLength
                                                                   | exact controlled_fromList
                                                                   | exact controlled_listReverse
                                                                   | exact controlled_listAppend
                                                                   | exact controlled_productCode
                                                                   | exact controlled_wordGet
                                                                   | exact controlled_wordNot
                                                                   | exact controlled_wordCount
                                                                   | exact controlled_deficiency
                                                                   | exact controlled_listAll
                                                                   | exact controlled_splitAt
                                                                   | exact controlled_take
                                                                   | exact controlled_drop
                                                                   | exact controlled_headD
                                                                   | exact controlled_getD
                                                                   | exact controlled_normalizeRat
                                                                   | exact controlled_ratAdd
                                                                   | exact controlled_ratMul
                                                                   | exact controlled_ratDiv
                                                                   | exact controlled_ratLess
                                                                   | exact controlled_ratMinOne
                                                                   | exact controlled_ratSum
                                                                   | exact controlled_ratProduct
                                                                   | apply controlled_mapWith
                                                                   | apply controlled_filterWith
                                                                   | apply controlled_onLeft
                                                                   | apply controlled_onRight
                                                                   | apply controlled_letIn
                                                                   | apply controlled_applyIf
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
                                                                   | apply controlled_applyIf
                                                                   | apply controlled_onLeft
                                                                   | apply controlled_onRight
                                                                   | apply controlled_letIn) _)
  apply attrSafe_pull fst _ _ estimatorAttr (by repeat first
                                                  | assumption
                                                  | exact controlled_atomic _ trivial
                                                  | exact controlled_wordRange
                                                  | exact controlled_boolNot
                                                  | exact controlled_boolAnd
                                                  | exact controlled_boolOr
                                                  | exact controlled_natEqual
                                                  | exact controlled_natEqZero
                                                  | exact controlled_natSub
                                                  | exact controlled_natDiv
                                                  | exact controlled_natMod
                                                  | exact controlled_natDivRem
                                                  | exact controlled_swap
                                                  | exact controlled_listLength
                                                  | exact controlled_wordLength
                                                  | exact controlled_fromList
                                                  | exact controlled_listReverse
                                                  | exact controlled_listAppend
                                                  | exact controlled_productCode
                                                  | exact controlled_wordGet
                                                  | exact controlled_wordNot
                                                  | exact controlled_wordCount
                                                  | exact controlled_deficiency
                                                  | exact controlled_listAll
                                                  | exact controlled_splitAt
                                                  | exact controlled_take
                                                  | exact controlled_drop
                                                  | exact controlled_headD
                                                  | exact controlled_getD
                                                  | exact controlled_normalizeRat
                                                  | exact controlled_ratAdd
                                                  | exact controlled_ratMul
                                                  | exact controlled_ratDiv
                                                  | exact controlled_ratLess
                                                  | exact controlled_ratMinOne
                                                  | exact controlled_ratSum
                                                  | exact controlled_ratProduct
                                                  | apply controlled_mapWith
                                                  | apply controlled_filterWith
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn
                                                  | apply controlled_applyIf
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_compose
                                                  | apply controlled_both
                                                  | apply controlled_branch
                                                  | apply controlled_applyIf
                                                  | apply controlled_onLeft
                                                  | apply controlled_onRight
                                                  | apply controlled_letIn) attr_estimate estimatorAttr_mono
  intro n O S z hz y hy; cases hy; exact hz

open Expression Effect
lemma oracleSafe_optionMap {a b : DataType} (p : Expression a b)
    (R : OraclePredicate a) (hp : OracleSafe p R) : OracleSafe (optionMapCode p) (optionScope R) := by
  obtain ⟨f,hf⟩ := oracleSafe_input_bound p R hp
  let W : SizePolynomial := .add f (.constant (width (zeroValue a)+3))
  have hw : ∀ n O S x,optionScope R n O S x → width x≤W.eval S := optionScope_width R f hf
  unfold optionMapCode
  apply oracleSafe_applyIf _ _ _ (optionScope R)
  · exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _ W hw
  · exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _ W (by intro n O S x hx; exact hw n O S x hx.1)
  · apply oracleSafe_both
    · exact oracleSafe_controlled _ (by repeat first
                                          | assumption
                                          | exact controlled_atomic _ trivial
                                          | exact controlled_wordRange
                                          | exact controlled_boolNot
                                          | exact controlled_boolAnd
                                          | exact controlled_boolOr
                                          | exact controlled_natEqual
                                          | exact controlled_natEqZero
                                          | exact controlled_natSub
                                          | exact controlled_natDiv
                                          | exact controlled_natMod
                                          | exact controlled_natDivRem
                                          | exact controlled_swap
                                          | exact controlled_listLength
                                          | exact controlled_wordLength
                                          | exact controlled_fromList
                                          | exact controlled_listReverse
                                          | exact controlled_listAppend
                                          | exact controlled_productCode
                                          | exact controlled_wordGet
                                          | exact controlled_wordNot
                                          | exact controlled_wordCount
                                          | exact controlled_deficiency
                                          | exact controlled_listAll
                                          | exact controlled_splitAt
                                          | exact controlled_take
                                          | exact controlled_drop
                                          | exact controlled_headD
                                          | exact controlled_getD
                                          | exact controlled_normalizeRat
                                          | exact controlled_ratAdd
                                          | exact controlled_ratMul
                                          | exact controlled_ratDiv
                                          | exact controlled_ratLess
                                          | exact controlled_ratMinOne
                                          | exact controlled_ratSum
                                          | exact controlled_ratProduct
                                          | apply controlled_mapWith
                                          | apply controlled_filterWith
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn
                                          | apply controlled_applyIf
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_applyIf
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn) _ W (by intro n O S x hx; exact hw n O S x hx.1)
    · apply oracleSafe_pull snd p _ R (by repeat first
                                            | assumption
                                            | exact controlled_atomic _ trivial
                                            | exact controlled_wordRange
                                            | exact controlled_boolNot
                                            | exact controlled_boolAnd
                                            | exact controlled_boolOr
                                            | exact controlled_natEqual
                                            | exact controlled_natEqZero
                                            | exact controlled_natSub
                                            | exact controlled_natDiv
                                            | exact controlled_natMod
                                            | exact controlled_natDivRem
                                            | exact controlled_swap
                                            | exact controlled_listLength
                                            | exact controlled_wordLength
                                            | exact controlled_fromList
                                            | exact controlled_listReverse
                                            | exact controlled_listAppend
                                            | exact controlled_productCode
                                            | exact controlled_wordGet
                                            | exact controlled_wordNot
                                            | exact controlled_wordCount
                                            | exact controlled_deficiency
                                            | exact controlled_listAll
                                            | exact controlled_splitAt
                                            | exact controlled_take
                                            | exact controlled_drop
                                            | exact controlled_headD
                                            | exact controlled_getD
                                            | exact controlled_normalizeRat
                                            | exact controlled_ratAdd
                                            | exact controlled_ratMul
                                            | exact controlled_ratDiv
                                            | exact controlled_ratLess
                                            | exact controlled_ratMinOne
                                            | exact controlled_ratSum
                                            | exact controlled_ratProduct
                                            | apply controlled_mapWith
                                            | apply controlled_filterWith
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn
                                            | apply controlled_applyIf
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch
                                            | apply controlled_applyIf
                                            | apply controlled_onLeft
                                            | apply controlled_onRight
                                            | apply controlled_letIn) W (by intro n O S x hx; exact hw n O S x hx.1) hp
      intro n O S x hx y hy
      cases hy
      have hv : x.1=true := Option.some.inj hx.2
      rcases hx.1 with hz | ⟨_,hr⟩
      · rw [hz] at hv; cases hv
      · exact hr

open Expression
open scoped Classical
namespace Effect
lemma safe_guard : OracleSafe guardCode phaseStateScope := by
  apply oracleSafe_attr _ _ (fun S T h (z : Value (.prod PhaseInput StateData)) hz => estimatorAttr_mono S T h z.1 hz)
    attr_guard phaseStateScope _ phaseStateScope_width
  intro n O S z hz
  obtain ⟨m,hm,h,hh,x,rfl⟩ := hz
  exact ⟨hm.1,hm.2.1,hm.2.2.2.1⟩
lemma safe_finalGuard : OracleSafe finalGuardCode (bankScope phaseScope) := by
  unfold finalGuardCode map
  apply oracleSafe_bind _ _ phaseScope (optionScope phaseStateScope)
    (oracleSafe_retainOption _ _ safe_witness) (oracleSafe_pure _ _ (oracleSafe_optionMap _ _ safe_guard))
  intro n O S z bank hz hb y rest hy
  obtain ⟨m,hm,h,hh,rfl⟩ := hz
  have hl := law_retainOption O witnessCode (fun x : PlainIndex (pairedSlots n) => stateEncode x.val.val)
    (m.phaseValue h) _ (witnessCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
      m.rank m.samples m.phases h m.positive)
  obtain ⟨v,he,hr⟩ := hl.output_some bank y rest hy
  refine ⟨?_,hr.trans hb⟩
  rw [he]
  apply optionScope_encode
  intro x
  exact ⟨m,hm,h,hh,x.val,rfl⟩

lemma safe_algorithm : OracleSafe algorithmCode (bankScope algorithmScope) := by
  unfold algorithmCode
  apply oracleSafe_optionBind _ _ algorithmScope phaseScope safe_algorithmHistory safe_finalGuard
  intro n O S z bank hz hb y rest hy
  obtain ⟨m,hm,rfl⟩ := hz
  have hl := algorithmHistoryCode_source m.M₁ m.M₂ O m.exact m.ground₁ m.ground₂
    m.rank m.samples m.phases m.positive
  have ha := history_length (canonicalPhaseTree n m.positive m.rank O m.samples m.phases) m.phases ([] : m.Hist)
  obtain ⟨v,he,hv,hr⟩ := hl.output_some_all _ ha bank y rest hy
  refine ⟨?_,hr.trans hb⟩
  rw [he]
  cases v with
  | none => exact Or.inl rfl
  | some h =>
    have hh : h.length≤S := by
      have he := hv h rfl
      simp only [List.length_nil,Nat.zero_add] at he
      exact he.le.trans hm.2.2.2.1
    exact Or.inr ⟨rfl,m,hm,h,hh,rfl⟩
end Effect

open Expression
lemma oracleSafe_mapStep {a b c : DataType} (p : Expression (.prod a c) b)
    (Q : OraclePredicate (.prod a c)) (hp : OracleSafe p Q) (g : SizePolynomial) :
    OracleSafe (mapStep p) (fun n O S z => width z≤g.eval S ∧ Q n O S (z.1,z.2.2)) := by
  let R : OraclePredicate (.prod a (.prod (.list b) c)) := fun n O S z => width z≤g.eval S ∧ Q n O S (z.1,z.2.2)
  have hc : ∀ {d} (q : Expression (.prod a (.prod (.list b) c)) d),Controlled q → OracleSafe q R :=
    fun q hq => oracleSafe_controlled q hq R g (by intro n O S z hz; exact hz.1)
  unfold mapStep
  apply oracleSafe_both
  · apply oracleSafe_post _ _ R _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn)
    apply oracleSafe_both
    · apply oracleSafe_pull _ p R Q (by repeat first
                                          | assumption
                                          | exact controlled_atomic _ trivial
                                          | exact controlled_wordRange
                                          | exact controlled_boolNot
                                          | exact controlled_boolAnd
                                          | exact controlled_boolOr
                                          | exact controlled_natEqual
                                          | exact controlled_natEqZero
                                          | exact controlled_natSub
                                          | exact controlled_natDiv
                                          | exact controlled_natMod
                                          | exact controlled_natDivRem
                                          | exact controlled_swap
                                          | exact controlled_listLength
                                          | exact controlled_wordLength
                                          | exact controlled_fromList
                                          | exact controlled_listReverse
                                          | exact controlled_listAppend
                                          | exact controlled_productCode
                                          | exact controlled_wordGet
                                          | exact controlled_wordNot
                                          | exact controlled_wordCount
                                          | exact controlled_deficiency
                                          | exact controlled_listAll
                                          | exact controlled_splitAt
                                          | exact controlled_take
                                          | exact controlled_drop
                                          | exact controlled_headD
                                          | exact controlled_getD
                                          | exact controlled_normalizeRat
                                          | exact controlled_ratAdd
                                          | exact controlled_ratMul
                                          | exact controlled_ratDiv
                                          | exact controlled_ratLess
                                          | exact controlled_ratMinOne
                                          | exact controlled_ratSum
                                          | exact controlled_ratProduct
                                          | apply controlled_mapWith
                                          | apply controlled_filterWith
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn
                                          | apply controlled_applyIf
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_applyIf
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn) g (by intro n O S z hz; exact hz.1) hp
      intro n O S z hz y hy; cases hy; exact hz.2
    · exact hc _ (by repeat first
                       | assumption
                       | exact controlled_atomic _ trivial
                       | exact controlled_wordRange
                       | exact controlled_boolNot
                       | exact controlled_boolAnd
                       | exact controlled_boolOr
                       | exact controlled_natEqual
                       | exact controlled_natEqZero
                       | exact controlled_natSub
                       | exact controlled_natDiv
                       | exact controlled_natMod
                       | exact controlled_natDivRem
                       | exact controlled_swap
                       | exact controlled_listLength
                       | exact controlled_wordLength
                       | exact controlled_fromList
                       | exact controlled_listReverse
                       | exact controlled_listAppend
                       | exact controlled_productCode
                       | exact controlled_wordGet
                       | exact controlled_wordNot
                       | exact controlled_wordCount
                       | exact controlled_deficiency
                       | exact controlled_listAll
                       | exact controlled_splitAt
                       | exact controlled_take
                       | exact controlled_drop
                       | exact controlled_headD
                       | exact controlled_getD
                       | exact controlled_normalizeRat
                       | exact controlled_ratAdd
                       | exact controlled_ratMul
                       | exact controlled_ratDiv
                       | exact controlled_ratLess
                       | exact controlled_ratMinOne
                       | exact controlled_ratSum
                       | exact controlled_ratProduct
                       | apply controlled_mapWith
                       | apply controlled_filterWith
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn
                       | apply controlled_applyIf
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_applyIf
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn)
  · exact hc _ (by repeat first
                     | assumption
                     | exact controlled_atomic _ trivial
                     | exact controlled_wordRange
                     | exact controlled_boolNot
                     | exact controlled_boolAnd
                     | exact controlled_boolOr
                     | exact controlled_natEqual
                     | exact controlled_natEqZero
                     | exact controlled_natSub
                     | exact controlled_natDiv
                     | exact controlled_natMod
                     | exact controlled_natDivRem
                     | exact controlled_swap
                     | exact controlled_listLength
                     | exact controlled_wordLength
                     | exact controlled_fromList
                     | exact controlled_listReverse
                     | exact controlled_listAppend
                     | exact controlled_productCode
                     | exact controlled_wordGet
                     | exact controlled_wordNot
                     | exact controlled_wordCount
                     | exact controlled_deficiency
                     | exact controlled_listAll
                     | exact controlled_splitAt
                     | exact controlled_take
                     | exact controlled_drop
                     | exact controlled_headD
                     | exact controlled_getD
                     | exact controlled_normalizeRat
                     | exact controlled_ratAdd
                     | exact controlled_ratMul
                     | exact controlled_ratDiv
                     | exact controlled_ratLess
                     | exact controlled_ratMinOne
                     | exact controlled_ratSum
                     | exact controlled_ratProduct
                     | apply controlled_mapWith
                     | apply controlled_filterWith
                     | apply controlled_onLeft
                     | apply controlled_onRight
                     | apply controlled_letIn
                     | apply controlled_applyIf
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_applyIf
                     | apply controlled_onLeft
                     | apply controlled_onRight
                     | apply controlled_letIn)
lemma oracleSafe_mapFold {a b c : DataType} (p : Expression (.prod a c) b)
    (Q : OraclePredicate (.prod a c)) (hp : OracleSafe p Q) (g : SizePolynomial) :
    OracleSafe (.fold (mapStep p))
      (fun n O S z => width z≤g.eval S ∧ ∀ x∈z.1,Q n O S (x,z.2.2)) := by
  obtain ⟨f,hf⟩ := hp
  let U : SizePolynomial := .mul (.add (.mul (.constant 4) g) (.constant 3))
    (.add (.mul (.constant 2) f) (.constant 3))
  have hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S xs zs ctx,
      width (a:=.prod (.list a) (.prod (.list b) c)) (xs,(zs,ctx))≤g.eval S →
      (∀ x∈xs,Q n O S (x,ctx)) → ∀ pre post,xs=pre++post → ∀ y,
      foldValue (run O (mapStep p)) pre (zs,ctx)=some y → width y≤U.eval S ∧ y.2=ctx := by
    intro n O S xs zs ctx hw ha pre post he y hy
    have hx : width (a:=.list a) xs≤g.eval S := (width_fst _).trans hw
    have hzs : width (a:=.list b) zs≤g.eval S := (width_fst (a:=.list b) (b:=c) (zs,ctx)).trans ((width_snd _).trans hw)
    have hc : width ctx≤g.eval S := (width_snd (a:=.list b) (b:=c) (zs,ctx)).trans ((width_snd _).trans hw)
    have hl : pre.length≤g.eval S := by
      have hh := (list_length_le_width xs).trans hx
      rw [he,List.length_append] at hh; omega
    have hh := fold_mapStep_bound O p pre zs ctx (f.eval S) (by
      intro x hxp v hv
      exact safe_output (hf O S (x,ctx) (ha x (by rw [he]; exact List.mem_append_left post hxp))) hv) y hy
    have hm := Nat.mul_le_mul_right (2*f.eval S+2) hl
    have hy' : width (a:=.list b) y.1≤g.eval S+g.eval S*(2*f.eval S+2) := by omega
    refine ⟨?_,hh.2⟩
    have hw' : width y=2*width (a:=.list b) y.1+1+width ctx := by
      rw [width_pair (a:=.list b) (b:=c),hh.2]
    rw [hw']
    simp only [U,SizePolynomial.eval]
    nlinarith
  let W : SizePolynomial := .add (.mul (.constant 3) g) (.add U (.constant 1))
  apply oracleSafe_fold (mapStep p) _
    (fun n O S (z : Value (.prod a (.prod (.list b) c))) => width z≤W.eval S ∧ Q n O S (z.1,z.2.2))
    (oracleSafe_mapStep p Q ⟨f,hf⟩ W) (.add g U)
  · intro n O S z hz; exact hz.1.trans (Nat.le_add_right _ _)
  · intro n O S xs z hz pre post he y hy
    exact (hacc O S xs z.1 z.2 hz.1 hz.2 pre post he y hy).1.trans (Nat.le_add_left _ _)
  · intro n O S xs z hz pre x post he y hy
    have hh := hacc O S xs z.1 z.2 hz.1 hz.2 pre (x::post) he y hy
    have hm : x∈xs := by rw [he]; simp
    have hx := (width_list_member x xs hm).trans ((width_fst _).trans hz.1)
    refine ⟨?_,?_⟩
    · rw [width_pair (a:=a) (b:=.prod (.list b) c)]
      change _≤3*g.eval S+(U.eval S+1); omega
    · rw [hh.2]; exact hz.2 x hm
lemma oracleSafe_mapWith {a b c : DataType} (p : Expression (.prod a c) b)
    (Q : OraclePredicate (.prod a c)) (hp : OracleSafe p Q) (g : SizePolynomial) :
    OracleSafe (mapWith p) (fun n O S z => width z≤g.eval S ∧ ∀ x∈z.1,Q n O S (x,z.2)) := by
  let R : OraclePredicate (.prod (.list a) c) := fun n O S z => width z≤g.eval S ∧ ∀ x∈z.1,Q n O S (x,z.2)
  let prep : Expression (.prod (.list a) c) (.prod (.list a) (.prod (.list b) c)) := both fst (both (constant []) snd)
  have hprep : OracleSafe prep R := oracleSafe_controlled prep (by dsimp [prep]; repeat first
                                                                                   | assumption
                                                                                   | exact controlled_atomic _ trivial
                                                                                   | exact controlled_wordRange
                                                                                   | exact controlled_boolNot
                                                                                   | exact controlled_boolAnd
                                                                                   | exact controlled_boolOr
                                                                                   | exact controlled_natEqual
                                                                                   | exact controlled_natEqZero
                                                                                   | exact controlled_natSub
                                                                                   | exact controlled_natDiv
                                                                                   | exact controlled_natMod
                                                                                   | exact controlled_natDivRem
                                                                                   | exact controlled_swap
                                                                                   | exact controlled_listLength
                                                                                   | exact controlled_wordLength
                                                                                   | exact controlled_fromList
                                                                                   | exact controlled_listReverse
                                                                                   | exact controlled_listAppend
                                                                                   | exact controlled_productCode
                                                                                   | exact controlled_wordGet
                                                                                   | exact controlled_wordNot
                                                                                   | exact controlled_wordCount
                                                                                   | exact controlled_deficiency
                                                                                   | exact controlled_listAll
                                                                                   | exact controlled_splitAt
                                                                                   | exact controlled_take
                                                                                   | exact controlled_drop
                                                                                   | exact controlled_headD
                                                                                   | exact controlled_getD
                                                                                   | exact controlled_normalizeRat
                                                                                   | exact controlled_ratAdd
                                                                                   | exact controlled_ratMul
                                                                                   | exact controlled_ratDiv
                                                                                   | exact controlled_ratLess
                                                                                   | exact controlled_ratMinOne
                                                                                   | exact controlled_ratSum
                                                                                   | exact controlled_ratProduct
                                                                                   | apply controlled_mapWith
                                                                                   | apply controlled_filterWith
                                                                                   | apply controlled_onLeft
                                                                                   | apply controlled_onRight
                                                                                   | apply controlled_letIn
                                                                                   | apply controlled_applyIf
                                                                                   | apply controlled_compose
                                                                                   | apply controlled_both
                                                                                   | apply controlled_branch
                                                                                   | apply controlled_compose
                                                                                   | apply controlled_both
                                                                                   | apply controlled_branch
                                                                                   | apply controlled_applyIf
                                                                                   | apply controlled_onLeft
                                                                                   | apply controlled_onRight
                                                                                   | apply controlled_letIn) R g (by intro n O S z hz; exact hz.1)
  obtain ⟨f,hf⟩ := hprep
  unfold mapWith
  apply oracleSafe_compose _ _ R
    (fun n O S (z : Value (.prod (.list a) (.prod (.list b) c))) => width z≤f.eval S ∧ ∀ x∈z.1,Q n O S (x,z.2.2)) ⟨f,hf⟩
  · exact oracleSafe_post _ _ _ (oracleSafe_mapFold p Q hp f) (by repeat first
                                                                    | assumption
                                                                    | exact controlled_atomic _ trivial
                                                                    | exact controlled_wordRange
                                                                    | exact controlled_boolNot
                                                                    | exact controlled_boolAnd
                                                                    | exact controlled_boolOr
                                                                    | exact controlled_natEqual
                                                                    | exact controlled_natEqZero
                                                                    | exact controlled_natSub
                                                                    | exact controlled_natDiv
                                                                    | exact controlled_natMod
                                                                    | exact controlled_natDivRem
                                                                    | exact controlled_swap
                                                                    | exact controlled_listLength
                                                                    | exact controlled_wordLength
                                                                    | exact controlled_fromList
                                                                    | exact controlled_listReverse
                                                                    | exact controlled_listAppend
                                                                    | exact controlled_productCode
                                                                    | exact controlled_wordGet
                                                                    | exact controlled_wordNot
                                                                    | exact controlled_wordCount
                                                                    | exact controlled_deficiency
                                                                    | exact controlled_listAll
                                                                    | exact controlled_splitAt
                                                                    | exact controlled_take
                                                                    | exact controlled_drop
                                                                    | exact controlled_headD
                                                                    | exact controlled_getD
                                                                    | exact controlled_normalizeRat
                                                                    | exact controlled_ratAdd
                                                                    | exact controlled_ratMul
                                                                    | exact controlled_ratDiv
                                                                    | exact controlled_ratLess
                                                                    | exact controlled_ratMinOne
                                                                    | exact controlled_ratSum
                                                                    | exact controlled_ratProduct
                                                                    | apply controlled_mapWith
                                                                    | apply controlled_filterWith
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_compose
                                                                    | apply controlled_both
                                                                    | apply controlled_branch
                                                                    | apply controlled_applyIf
                                                                    | apply controlled_onLeft
                                                                    | apply controlled_onRight
                                                                    | apply controlled_letIn)
  · intro n O S z hz y hy
    refine ⟨safe_output (hf O S z hz) hy,?_⟩
    cases hy; exact hz.2

namespace Expression
abbrev InsertState := DataType.prod NN (.prod (.list NN) (.list NN))
def insertStep : Expression (.prod NN InsertState) InsertState :=
  both (snd >>> fst) (both (both fst (snd >>> snd >>> fst) >>> Expression.cons)
    (applyIf (both fst (snd >>> fst) >>> ratLess)
      (both (snd >>> fst) (both fst (snd >>> snd >>> fst) >>> Expression.cons) >>> Expression.cons)
      (both fst (snd >>> snd >>> snd) >>> Expression.cons)))
def insertInit : Expression (.prod NN (.list NN)) InsertState :=
  both fst (both (constant (b:=.list NN) [])
    (both fst (constant (b:=.list NN) []) >>> Expression.cons (a:=NN)))
def insertRatCode : Expression (.prod NN (.list NN)) (.list NN) :=
  both (snd >>> listReverse) insertInit >>> fold insertStep >>> snd >>> snd
def sortRatCode : Expression (.list NN) (.list NN) :=
  both listReverse (constant []) >>> fold insertRatCode
def medianCode : Expression (.list NN) NN :=
  both (both sortRatCode (listLength >>> both (constant 2) ident >>> natDiv)) (constant (0,1)) >>> getDCode

lemma run_insertStep {n : ℕ} (O : IndependenceOracle n) (q x : ℚ) (hq : 0≤q) (hx : 0≤x)
    (xs ys : List ℚ) :
    run O insertStep (rationalPair x,(rationalPair q,(xs.map rationalPair,ys.map rationalPair)))=
      some (rationalPair q,((x::xs).map rationalPair,
        (if x<q then x::ys else q::x::xs).map rationalPair)) := by
  simp only [insertStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some,run_applyIf]
  rw [run_ratLess O x q hx hq]
  by_cases h : x<q <;> simp [h,run]
lemma run_insertRatCode {n : ℕ} (O : IndependenceOracle n) (q : ℚ) (hq : 0≤q)
    (xs : List ℚ) (hx : ∀ x∈xs,0≤x) :
    run O insertRatCode (rationalPair q,xs.map rationalPair)=
      some ((xs.orderedInsert (·≤·) q).map rationalPair) := by
  have hf : ∀ xs : List ℚ,(∀x∈xs,0≤x) →
      foldValue (run O insertStep) (xs.map rationalPair).reverse
        (rationalPair q,([], [rationalPair q]))=
      some (rationalPair q,(xs.map rationalPair,(xs.orderedInsert (·≤·) q).map rationalPair)) := by
    intro xs
    induction xs with
    | nil => intro hx; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.map_cons,List.reverse_cons,foldValue_append]
      rw [ih (fun y hy => hx y (by simp [hy])),Option.bind_some,foldValue]
      rw [run_insertStep O q x hq (hx x (by simp)),Option.bind_some]
      simp only [foldValue,List.orderedInsert_cons]
      by_cases h : x<q
      · simp [h,not_le.mpr h]
      · simp [h,le_of_not_gt h]
  simp only [insertRatCode,insertInit,run_compose,run_both,run_fst,run_snd,run_constant,Option.bind_some,Option.map_some]
  rw [run_listReverse]
  change ((foldValue (run O insertStep) (xs.map rationalPair).reverse
    (rationalPair q,([],[rationalPair q]))).bind fun z => some z.2.2)=_
  rw [hf xs hx]
  rfl
lemma run_sortRatCode {n : ℕ} (O : IndependenceOracle n) (xs : List ℚ) (hx : ∀ x∈xs,0≤x) :
    run O sortRatCode (xs.map rationalPair)=some ((xs.mergeSort (·≤·)).map rationalPair) := by
  have hf : ∀ xs : List ℚ,(∀x∈xs,0≤x) →
      foldValue (run O insertRatCode) (xs.map rationalPair).reverse []=
      some ((xs.insertionSort (·≤·)).map rationalPair) := by
    intro xs
    induction xs with
    | nil => intro hx; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.map_cons,List.reverse_cons,foldValue_append]
      rw [ih (fun y hy => hx y (by simp [hy])),Option.bind_some,foldValue]
      rw [run_insertRatCode O x (hx x (by simp)) _ (by
        intro y hy
        exact hx y (by simpa using Or.inr ((List.perm_insertionSort _ _).mem_iff.mp hy)))]
      rfl
  simp only [sortRatCode,run_compose,run_both,run_constant,run_listReverse,Option.bind_some,Option.map_some]
  change foldValue (run O insertRatCode) (xs.map rationalPair).reverse []=_
  rw [hf xs hx,List.mergeSort_eq_insertionSort]
lemma run_medianCode {n : ℕ} (O : IndependenceOracle n) (xs : List ℚ) (hx : ∀ x∈xs,0≤x) :
    run O medianCode (xs.map rationalPair)=some (rationalPair (rationalMedian xs)) := by
  simp only [medianCode,run_compose,run_both,run_ident,run_constant]
  rw [run_sortRatCode O xs hx]
  simp only [Option.bind_some,Option.map_some]
  rw [run_listLength]
  simp only [Option.bind_some,List.length_map]
  simp only [run_compose,run_both,run_constant,run_ident,Option.bind_some,Option.map_some]
  rw [run_natDiv]
  simp only [Option.bind_some,Option.map_some]
  rw [run_getDCode]
  unfold rationalMedian
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (xs.mergeSort (·≤·))[xs.length/2]? <;> rfl
end Expression

lemma run_insertStep_raw {n : ℕ} (O : IndependenceOracle n) (x q : Value NN)
    (xs ys : List (Value NN)) : run O insertStep (x,(q,(xs,ys)))=
      some (q,(x::xs,if x.1*q.2<q.1*x.2 then x::ys else q::x::xs)) := by
  simp only [insertStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some,
    run_applyIf,ratLess,ratCross]
  simp only [run,Option.bind_some,Option.map_some,decide_eq_true_eq]
  split <;> rfl
lemma insertFold_width {n : ℕ} (O : IndependenceOracle n) (xs : List (Value NN))
    (q : Value NN) (zs ys : List (Value NN)) (y : Value InsertState)
    (hy : foldValue (run O insertStep) xs (q,(zs,ys))=some y) :
    y.1=q ∧ width (a:=.list NN) y.2.1=width (a:=.list NN) zs+width (a:=.list NN) xs ∧
      width (a:=.list NN) y.2.2≤ max (width (a:=.list NN) ys)
        (2*width (a:=NN) q+2+width (a:=.list NN) zs)+width (a:=.list NN) xs := by
  induction xs generalizing zs ys with
  | nil => cases hy; exact ⟨rfl,by rw [width_nil,Nat.add_zero],by rw [width_nil,Nat.add_zero]; exact Nat.le_max_left _ _⟩
  | cons x xs ih =>
    rw [foldValue,run_insertStep_raw,Option.bind_some] at hy
    have hh := ih (x::zs) (if x.1*q.2<q.1*x.2 then x::ys else q::x::zs) hy
    refine ⟨hh.1,?_,?_⟩
    · simp only [width_cons (a:=NN)] at hh ⊢; omega
    · split at hh <;> simp only [width_cons (a:=NN)] at hh ⊢ <;> omega
lemma controlled_insertStep : Controlled insertStep := by unfold insertStep; repeat first
                                                                               | assumption
                                                                               | exact controlled_atomic _ trivial
                                                                               | exact controlled_wordRange
                                                                               | exact controlled_boolNot
                                                                               | exact controlled_boolAnd
                                                                               | exact controlled_boolOr
                                                                               | exact controlled_natEqual
                                                                               | exact controlled_natEqZero
                                                                               | exact controlled_natSub
                                                                               | exact controlled_natDiv
                                                                               | exact controlled_natMod
                                                                               | exact controlled_natDivRem
                                                                               | exact controlled_swap
                                                                               | exact controlled_listLength
                                                                               | exact controlled_wordLength
                                                                               | exact controlled_fromList
                                                                               | exact controlled_listReverse
                                                                               | exact controlled_listAppend
                                                                               | exact controlled_productCode
                                                                               | exact controlled_wordGet
                                                                               | exact controlled_wordNot
                                                                               | exact controlled_wordCount
                                                                               | exact controlled_deficiency
                                                                               | exact controlled_listAll
                                                                               | exact controlled_splitAt
                                                                               | exact controlled_take
                                                                               | exact controlled_drop
                                                                               | exact controlled_headD
                                                                               | exact controlled_getD
                                                                               | exact controlled_normalizeRat
                                                                               | exact controlled_ratAdd
                                                                               | exact controlled_ratMul
                                                                               | exact controlled_ratDiv
                                                                               | exact controlled_ratLess
                                                                               | exact controlled_ratMinOne
                                                                               | exact controlled_ratSum
                                                                               | exact controlled_ratProduct
                                                                               | apply controlled_mapWith
                                                                               | apply controlled_filterWith
                                                                               | apply controlled_onLeft
                                                                               | apply controlled_onRight
                                                                               | apply controlled_letIn
                                                                               | apply controlled_applyIf
                                                                               | apply controlled_compose
                                                                               | apply controlled_both
                                                                               | apply controlled_branch
                                                                               | apply controlled_compose
                                                                               | apply controlled_both
                                                                               | apply controlled_branch
                                                                               | apply controlled_applyIf
                                                                               | apply controlled_onLeft
                                                                               | apply controlled_onRight
                                                                               | apply controlled_letIn
lemma controlled_insertFold : Controlled (.fold insertStep) := by
  apply controlled_fold _ controlled_insertStep (.add (.mul (.constant 5) .input) (.constant 5))
  intro n O xs z pre post he y hy
  obtain ⟨q,zs,ys⟩ := z
  have hh := insertFold_width O pre q zs ys y hy
  have hp : width (a:=.list NN) pre≤width (a:=.list NN) xs := by
    rw [he,width_list_append]; omega
  rw [width_pair (a:=NN) (b:=.prod (.list NN) (.list NN)),hh.1,
    width_pair (a:=.list NN) (b:=.list NN),hh.2.1]
  change 2*width (a:=NN) q+1+(2*(width (a:=.list NN) zs+width (a:=.list NN) pre)+1+width (a:=.list NN) y.2.2)≤5*width (a:=.prod (.list NN) InsertState) (xs,(q,(zs,ys)))+5
  rw [width_pair (a:=.list NN) (b:=InsertState),width_pair (a:=NN) (b:=.prod (.list NN) (.list NN)),
    width_pair (a:=.list NN) (b:=.list NN)]
  omega
lemma controlled_insertRat : Controlled insertRatCode := by
  have hi := controlled_insertFold
  unfold insertRatCode insertInit; repeat first
                                     | assumption
                                     | exact controlled_atomic _ trivial
                                     | exact controlled_wordRange
                                     | exact controlled_boolNot
                                     | exact controlled_boolAnd
                                     | exact controlled_boolOr
                                     | exact controlled_natEqual
                                     | exact controlled_natEqZero
                                     | exact controlled_natSub
                                     | exact controlled_natDiv
                                     | exact controlled_natMod
                                     | exact controlled_natDivRem
                                     | exact controlled_swap
                                     | exact controlled_listLength
                                     | exact controlled_wordLength
                                     | exact controlled_fromList
                                     | exact controlled_listReverse
                                     | exact controlled_listAppend
                                     | exact controlled_productCode
                                     | exact controlled_wordGet
                                     | exact controlled_wordNot
                                     | exact controlled_wordCount
                                     | exact controlled_deficiency
                                     | exact controlled_listAll
                                     | exact controlled_splitAt
                                     | exact controlled_take
                                     | exact controlled_drop
                                     | exact controlled_headD
                                     | exact controlled_getD
                                     | exact controlled_normalizeRat
                                     | exact controlled_ratAdd
                                     | exact controlled_ratMul
                                     | exact controlled_ratDiv
                                     | exact controlled_ratLess
                                     | exact controlled_ratMinOne
                                     | exact controlled_ratSum
                                     | exact controlled_ratProduct
                                     | apply controlled_mapWith
                                     | apply controlled_filterWith
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn
                                     | apply controlled_applyIf
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_compose
                                     | apply controlled_both
                                     | apply controlled_branch
                                     | apply controlled_applyIf
                                     | apply controlled_onLeft
                                     | apply controlled_onRight
                                     | apply controlled_letIn
lemma insertRat_width {n : ℕ} (O : IndependenceOracle n) (q : Value NN) (xs ys : List (Value NN))
    (hy : run O insertRatCode (q,xs)=some ys) :
    width (a:=.list NN) ys≤width (a:=.list NN) xs+2*(2*width (a:=NN) q+2) := by
  simp only [insertRatCode,insertInit,run_compose,run_both,run_fst,run_snd,run_constant,
    Option.bind_some,Option.map_some,run_listReverse] at hy
  change ((foldValue (run O insertStep) xs.reverse (q,([],[q]))).bind fun z => some z.2.2)=some ys at hy
  cases he : foldValue (run O insertStep) xs.reverse (q,([],[q])) with
  | none => simp [he] at hy
  | some v =>
    simp only [he,Option.bind_some,Option.some.injEq] at hy
    subst ys
    have hh := (insertFold_width O xs.reverse q [] [q] v he).2.2
    simp only [width_nil (a:=NN),width_cons (a:=NN),width_list_reverse (a:=NN)] at hh
    omega
lemma sortFold_width {n : ℕ} (O : IndependenceOracle n) (xs zs ys : List (Value NN))
    (hy : foldValue (run O insertRatCode) xs zs=some ys) :
    width (a:=.list NN) ys≤width (a:=.list NN) zs+2*width (a:=.list NN) xs := by
  induction xs generalizing zs with
  | nil => cases hy; simp
  | cons x xs ih =>
    rw [foldValue] at hy
    cases he : run O insertRatCode (x,zs) with
    | none => simp [he] at hy
    | some v =>
      simp only [he,Option.bind_some] at hy
      have hv := insertRat_width O x zs v he
      have hh := ih v hy
      rw [width_cons]
      omega
lemma controlled_sortFold : Controlled (.fold insertRatCode) := by
  apply controlled_fold _ controlled_insertRat (.mul (.constant 3) .input)
  intro n O xs zs pre post he ys hy
  have hh := sortFold_width O pre zs ys hy
  have hp : width (a:=.list NN) pre≤width (a:=.list NN) xs := by
    rw [he,width_list_append]; omega
  change _≤3*width (a:=.prod (.list NN) (.list NN)) (xs,zs)
  rw [width_pair (a:=.list NN) (b:=.list NN)]
  omega
lemma controlled_sortRat : Controlled sortRatCode := by
  have hi := controlled_sortFold
  unfold sortRatCode; repeat first
                        | assumption
                        | exact controlled_atomic _ trivial
                        | exact controlled_wordRange
                        | exact controlled_boolNot
                        | exact controlled_boolAnd
                        | exact controlled_boolOr
                        | exact controlled_natEqual
                        | exact controlled_natEqZero
                        | exact controlled_natSub
                        | exact controlled_natDiv
                        | exact controlled_natMod
                        | exact controlled_natDivRem
                        | exact controlled_swap
                        | exact controlled_listLength
                        | exact controlled_wordLength
                        | exact controlled_fromList
                        | exact controlled_listReverse
                        | exact controlled_listAppend
                        | exact controlled_productCode
                        | exact controlled_wordGet
                        | exact controlled_wordNot
                        | exact controlled_wordCount
                        | exact controlled_deficiency
                        | exact controlled_listAll
                        | exact controlled_splitAt
                        | exact controlled_take
                        | exact controlled_drop
                        | exact controlled_headD
                        | exact controlled_getD
                        | exact controlled_normalizeRat
                        | exact controlled_ratAdd
                        | exact controlled_ratMul
                        | exact controlled_ratDiv
                        | exact controlled_ratLess
                        | exact controlled_ratMinOne
                        | exact controlled_ratSum
                        | exact controlled_ratProduct
                        | apply controlled_mapWith
                        | apply controlled_filterWith
                        | apply controlled_onLeft
                        | apply controlled_onRight
                        | apply controlled_letIn
                        | apply controlled_applyIf
                        | apply controlled_compose
                        | apply controlled_both
                        | apply controlled_branch
                        | apply controlled_compose
                        | apply controlled_both
                        | apply controlled_branch
                        | apply controlled_applyIf
                        | apply controlled_onLeft
                        | apply controlled_onRight
                        | apply controlled_letIn
lemma controlled_median : Controlled medianCode := by
  have hi := controlled_sortRat
  unfold medianCode; repeat first
                       | assumption
                       | exact controlled_atomic _ trivial
                       | exact controlled_wordRange
                       | exact controlled_boolNot
                       | exact controlled_boolAnd
                       | exact controlled_boolOr
                       | exact controlled_natEqual
                       | exact controlled_natEqZero
                       | exact controlled_natSub
                       | exact controlled_natDiv
                       | exact controlled_natMod
                       | exact controlled_natDivRem
                       | exact controlled_swap
                       | exact controlled_listLength
                       | exact controlled_wordLength
                       | exact controlled_fromList
                       | exact controlled_listReverse
                       | exact controlled_listAppend
                       | exact controlled_productCode
                       | exact controlled_wordGet
                       | exact controlled_wordNot
                       | exact controlled_wordCount
                       | exact controlled_deficiency
                       | exact controlled_listAll
                       | exact controlled_splitAt
                       | exact controlled_take
                       | exact controlled_drop
                       | exact controlled_headD
                       | exact controlled_getD
                       | exact controlled_normalizeRat
                       | exact controlled_ratAdd
                       | exact controlled_ratMul
                       | exact controlled_ratDiv
                       | exact controlled_ratLess
                       | exact controlled_ratMinOne
                       | exact controlled_ratSum
                       | exact controlled_ratProduct
                       | apply controlled_mapWith
                       | apply controlled_filterWith
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn
                       | apply controlled_applyIf
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_applyIf
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn

namespace Expression

def optionalRatCode : Expression (Optional NN) NN := applyIf fst (constant (0,1)) snd
def singleCode : Expression (.prod AlgorithmParams BankData) NN :=
  Effect.algorithmCode >>> fst >>> applyIf fst (constant (0,1)) (snd >>> optionalRatCode)
def amplifiedCode : Expression (.prod AlgorithmParams (.list BankData)) NN :=
  swap >>> mapWith (swap >>> singleCode) >>> medianCode
lemma run_optionalRatCode {n : ℕ} (O : IndependenceOracle n) (x : Option ℚ) :
    run O optionalRatCode (optionEncode rationalPair x)=some (rationalPair (x.getD 0)) := by
  cases x <;> rfl
lemma run_singleCode {n : ℕ} (O : IndependenceOracle n) (x : Value AlgorithmParams)
    (t : DrawTree (Option ℚ))
    (ht : Effect.Realizes O Effect.algorithmCode (optionEncode rationalPair) x t)
    (bank : Bank) :
    run O singleCode (x,bank)=some (rationalPair ((bankEval t bank).1.join.getD 0)) := by
  rw [singleCode,run_compose,ht,Option.bind_some]
  cases h : (bankEval t bank).1 with
  | none => rfl
  | some v =>
    cases v <;> rfl
lemma run_amplifiedCode {n : ℕ} (O : IndependenceOracle n) (x : Value AlgorithmParams)
    (t : DrawTree (Option ℚ))
    (ht : Effect.Realizes O Effect.algorithmCode (optionEncode rationalPair) x t)
    (banks : List Bank) (hz : ∀ bank∈banks,0≤(bankEval t bank).1.join.getD 0) :
    run O amplifiedCode (x,banks)=
      some (rationalPair (rationalMedian (banks.map (fun bank => (bankEval t bank).1.join.getD 0)))) := by
  simp only [amplifiedCode,run_compose]
  change ((run O (mapWith (swap >>> singleCode)) (banks,x)).bind (run O medianCode))=_
  have hm := run_mapWith_source O (swap >>> singleCode) (fun bank : Bank => bank)
    (fun bank => rationalPair ((bankEval t bank).1.join.getD 0)) x
    (fun bank => by change run O singleCode (x,bank)=_; exact run_singleCode O x t ht bank) banks
  simp only [List.map_id_fun',id_eq] at hm
  rw [hm]
  simp only [Option.bind_some]
  rw [show banks.map (fun bank => rationalPair ((bankEval t bank).1.join.getD 0))=
    (banks.map (fun bank => (bankEval t bank).1.join.getD 0)).map rationalPair by simp only [List.map_map]; rfl]
  apply run_medianCode
  intro q hq
  obtain ⟨bank,hbank,rfl⟩ := List.mem_map.mp hq
  exact hz bank hbank
end Expression

open Expression Effect
lemma safe_single : OracleSafe singleCode (bankScope algorithmScope) := by
  unfold singleCode
  exact oracleSafe_post _ _ _ safe_algorithm (by unfold optionalRatCode; repeat first
                                                                           | assumption
                                                                           | exact controlled_atomic _ trivial
                                                                           | exact controlled_wordRange
                                                                           | exact controlled_boolNot
                                                                           | exact controlled_boolAnd
                                                                           | exact controlled_boolOr
                                                                           | exact controlled_natEqual
                                                                           | exact controlled_natEqZero
                                                                           | exact controlled_natSub
                                                                           | exact controlled_natDiv
                                                                           | exact controlled_natMod
                                                                           | exact controlled_natDivRem
                                                                           | exact controlled_swap
                                                                           | exact controlled_listLength
                                                                           | exact controlled_wordLength
                                                                           | exact controlled_fromList
                                                                           | exact controlled_listReverse
                                                                           | exact controlled_listAppend
                                                                           | exact controlled_productCode
                                                                           | exact controlled_wordGet
                                                                           | exact controlled_wordNot
                                                                           | exact controlled_wordCount
                                                                           | exact controlled_deficiency
                                                                           | exact controlled_listAll
                                                                           | exact controlled_splitAt
                                                                           | exact controlled_take
                                                                           | exact controlled_drop
                                                                           | exact controlled_headD
                                                                           | exact controlled_getD
                                                                           | exact controlled_normalizeRat
                                                                           | exact controlled_ratAdd
                                                                           | exact controlled_ratMul
                                                                           | exact controlled_ratDiv
                                                                           | exact controlled_ratLess
                                                                           | exact controlled_ratMinOne
                                                                           | exact controlled_ratSum
                                                                           | exact controlled_ratProduct
                                                                           | apply controlled_mapWith
                                                                           | apply controlled_filterWith
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_compose
                                                                           | apply controlled_both
                                                                           | apply controlled_branch
                                                                           | apply controlled_applyIf
                                                                           | apply controlled_onLeft
                                                                           | apply controlled_onRight
                                                                           | apply controlled_letIn)
def amplificationScope : OraclePredicate (.prod AlgorithmParams (.list BankData)) :=
  fun n O S z => algorithmScope n O S z.1 ∧ width (a:=.list BankData) z.2≤S
lemma amplificationScope_width : ∀ n O S z,amplificationScope n O S z →
    width z≤(.add (.mul (.constant 2) (sourceWidthPoly 100)) (.add .input (.constant 1)) : SizePolynomial).eval S := by
  intro n O S z hz
  have hp := algorithmScope_width n O S z.1 hz.1
  have hb := hz.2
  rw [width_pair (a:=AlgorithmParams) (b:=.list BankData)]
  change _≤2*(sourceWidthPoly 100).eval S+(S+1)
  omega
lemma safe_amplified : OracleSafe amplifiedCode amplificationScope := by
  let Q : OraclePredicate (.prod BankData AlgorithmParams) := fun n O S z => bankScope algorithmScope n O S (z.2,z.1)
  let W : SizePolynomial := .add (.mul (.constant 2) .input) (.add (.constant 1) (sourceWidthPoly 100))
  have hq : OracleSafe (Expression.swap >>> singleCode) Q := by
    refine oracleSafe_pull Expression.swap singleCode Q (bankScope algorithmScope) (by repeat first
                                                                                         | assumption
                                                                                         | exact controlled_atomic _ trivial
                                                                                         | exact controlled_wordRange
                                                                                         | exact controlled_boolNot
                                                                                         | exact controlled_boolAnd
                                                                                         | exact controlled_boolOr
                                                                                         | exact controlled_natEqual
                                                                                         | exact controlled_natEqZero
                                                                                         | exact controlled_natSub
                                                                                         | exact controlled_natDiv
                                                                                         | exact controlled_natMod
                                                                                         | exact controlled_natDivRem
                                                                                         | exact controlled_swap
                                                                                         | exact controlled_listLength
                                                                                         | exact controlled_wordLength
                                                                                         | exact controlled_fromList
                                                                                         | exact controlled_listReverse
                                                                                         | exact controlled_listAppend
                                                                                         | exact controlled_productCode
                                                                                         | exact controlled_wordGet
                                                                                         | exact controlled_wordNot
                                                                                         | exact controlled_wordCount
                                                                                         | exact controlled_deficiency
                                                                                         | exact controlled_listAll
                                                                                         | exact controlled_splitAt
                                                                                         | exact controlled_take
                                                                                         | exact controlled_drop
                                                                                         | exact controlled_headD
                                                                                         | exact controlled_getD
                                                                                         | exact controlled_normalizeRat
                                                                                         | exact controlled_ratAdd
                                                                                         | exact controlled_ratMul
                                                                                         | exact controlled_ratDiv
                                                                                         | exact controlled_ratLess
                                                                                         | exact controlled_ratMinOne
                                                                                         | exact controlled_ratSum
                                                                                         | exact controlled_ratProduct
                                                                                         | apply controlled_mapWith
                                                                                         | apply controlled_filterWith
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn) W ?_ safe_single ?_
    · intro n O S z hz
      have hp := algorithmScope_width n O S z.2 hz.1
      have hb : width (a:=BankData) z.1≤S := hz.2
      rw [width_pair (a:=BankData) (b:=AlgorithmParams)]
      change 2*width (a:=BankData) z.1+1+width (a:=AlgorithmParams) z.2≤2*S+(1+(sourceWidthPoly 100).eval S)
      omega
    · intro n O S z hz y hy; cases hy; exact hz
  let T : OraclePredicate (.prod (.list BankData) AlgorithmParams) := fun n O S z => width z≤W.eval S ∧ ∀ bank∈z.1,Q n O S (bank,z.2)
  unfold amplifiedCode
  apply oracleSafe_pull Expression.swap _ amplificationScope T (by repeat first
                                                                     | assumption
                                                                     | exact controlled_atomic _ trivial
                                                                     | exact controlled_wordRange
                                                                     | exact controlled_boolNot
                                                                     | exact controlled_boolAnd
                                                                     | exact controlled_boolOr
                                                                     | exact controlled_natEqual
                                                                     | exact controlled_natEqZero
                                                                     | exact controlled_natSub
                                                                     | exact controlled_natDiv
                                                                     | exact controlled_natMod
                                                                     | exact controlled_natDivRem
                                                                     | exact controlled_swap
                                                                     | exact controlled_listLength
                                                                     | exact controlled_wordLength
                                                                     | exact controlled_fromList
                                                                     | exact controlled_listReverse
                                                                     | exact controlled_listAppend
                                                                     | exact controlled_productCode
                                                                     | exact controlled_wordGet
                                                                     | exact controlled_wordNot
                                                                     | exact controlled_wordCount
                                                                     | exact controlled_deficiency
                                                                     | exact controlled_listAll
                                                                     | exact controlled_splitAt
                                                                     | exact controlled_take
                                                                     | exact controlled_drop
                                                                     | exact controlled_headD
                                                                     | exact controlled_getD
                                                                     | exact controlled_normalizeRat
                                                                     | exact controlled_ratAdd
                                                                     | exact controlled_ratMul
                                                                     | exact controlled_ratDiv
                                                                     | exact controlled_ratLess
                                                                     | exact controlled_ratMinOne
                                                                     | exact controlled_ratSum
                                                                     | exact controlled_ratProduct
                                                                     | apply controlled_mapWith
                                                                     | apply controlled_filterWith
                                                                     | apply controlled_onLeft
                                                                     | apply controlled_onRight
                                                                     | apply controlled_letIn
                                                                     | apply controlled_applyIf
                                                                     | apply controlled_compose
                                                                     | apply controlled_both
                                                                     | apply controlled_branch
                                                                     | apply controlled_compose
                                                                     | apply controlled_both
                                                                     | apply controlled_branch
                                                                     | apply controlled_applyIf
                                                                     | apply controlled_onLeft
                                                                     | apply controlled_onRight
                                                                     | apply controlled_letIn) _ amplificationScope_width
    (oracleSafe_post _ _ _ (oracleSafe_mapWith _ Q hq W) controlled_median)
  intro n O S z hz y hy
  cases hy
  refine ⟨?_,?_⟩
  · have hp := algorithmScope_width n O S z.1 hz.1
    have hb := hz.2
    rw [width_pair (a:=.list BankData) (b:=AlgorithmParams)]
    change _≤2*S+(1+(sourceWidthPoly 100).eval S)
    omega
  · intro bank hb
    exact ⟨hz.1,(width_list_member bank z.2 hb).trans hz.2⟩

open Expression
abbrev FrozenData := DataType.prod NN (.prod NN NN)
def frozenValue (n r : ℕ) (ε δ : ℚ) : Value FrozenData :=
  ((n,r),((ε.num.natAbs,ε.den),(δ.num.natAbs,δ.den)))
namespace Expression

def natPow : ℕ → Expression .nat .nat
  | 0 => constant 1
  | k+1 => both ident (natPow k) >>> mul
lemma run_natPow {n : ℕ} (O : IndependenceOracle n) (k x : ℕ) :
    run O (natPow k) x=some (x^k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow,run_compose,ih,run,pow_succ,Nat.mul_comm]
lemma controlled_natPow (k : ℕ) : Controlled (natPow k) := by
  induction k with
  | zero => unfold natPow; repeat first
                               | assumption
                               | exact controlled_atomic _ trivial
                               | exact controlled_wordRange
                               | exact controlled_boolNot
                               | exact controlled_boolAnd
                               | exact controlled_boolOr
                               | exact controlled_natEqual
                               | exact controlled_natEqZero
                               | exact controlled_natSub
                               | exact controlled_natDiv
                               | exact controlled_natMod
                               | exact controlled_natDivRem
                               | exact controlled_swap
                               | exact controlled_listLength
                               | exact controlled_wordLength
                               | exact controlled_fromList
                               | exact controlled_listReverse
                               | exact controlled_listAppend
                               | exact controlled_productCode
                               | exact controlled_wordGet
                               | exact controlled_wordNot
                               | exact controlled_wordCount
                               | exact controlled_deficiency
                               | exact controlled_listAll
                               | exact controlled_splitAt
                               | exact controlled_take
                               | exact controlled_drop
                               | exact controlled_headD
                               | exact controlled_getD
                               | exact controlled_normalizeRat
                               | exact controlled_ratAdd
                               | exact controlled_ratMul
                               | exact controlled_ratDiv
                               | exact controlled_ratLess
                               | exact controlled_ratMinOne
                               | exact controlled_ratSum
                               | exact controlled_ratProduct
                               | apply controlled_mapWith
                               | apply controlled_filterWith
                               | apply controlled_onLeft
                               | apply controlled_onRight
                               | apply controlled_letIn
                               | apply controlled_applyIf
                               | apply controlled_compose
                               | apply controlled_both
                               | apply controlled_branch
                               | apply controlled_compose
                               | apply controlled_both
                               | apply controlled_branch
                               | apply controlled_applyIf
                               | apply controlled_onLeft
                               | apply controlled_onRight
                               | apply controlled_letIn
  | succ k ih => unfold natPow; repeat first
                                    | assumption
                                    | exact controlled_atomic _ trivial
                                    | exact controlled_wordRange
                                    | exact controlled_boolNot
                                    | exact controlled_boolAnd
                                    | exact controlled_boolOr
                                    | exact controlled_natEqual
                                    | exact controlled_natEqZero
                                    | exact controlled_natSub
                                    | exact controlled_natDiv
                                    | exact controlled_natMod
                                    | exact controlled_natDivRem
                                    | exact controlled_swap
                                    | exact controlled_listLength
                                    | exact controlled_wordLength
                                    | exact controlled_fromList
                                    | exact controlled_listReverse
                                    | exact controlled_listAppend
                                    | exact controlled_productCode
                                    | exact controlled_wordGet
                                    | exact controlled_wordNot
                                    | exact controlled_wordCount
                                    | exact controlled_deficiency
                                    | exact controlled_listAll
                                    | exact controlled_splitAt
                                    | exact controlled_take
                                    | exact controlled_drop
                                    | exact controlled_headD
                                    | exact controlled_getD
                                    | exact controlled_normalizeRat
                                    | exact controlled_ratAdd
                                    | exact controlled_ratMul
                                    | exact controlled_ratDiv
                                    | exact controlled_ratLess
                                    | exact controlled_ratMinOne
                                    | exact controlled_ratSum
                                    | exact controlled_ratProduct
                                    | apply controlled_mapWith
                                    | apply controlled_filterWith
                                    | apply controlled_onLeft
                                    | apply controlled_onRight
                                    | apply controlled_letIn
                                    | apply controlled_applyIf
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch
                                    | apply controlled_applyIf
                                    | apply controlled_onLeft
                                    | apply controlled_onRight
                                    | apply controlled_letIn

def sumE {a} (p q : Expression a .nat) : Expression a .nat := both p q >>> add
def prodE {a} (p q : Expression a .nat) : Expression a .nat := both p q >>> mul
lemma run_sumE {n : ℕ} (O : IndependenceOracle n) {a} (p q : Expression a .nat)
    (x : Value a) (u v : ℕ) (hp : run O p x=some u) (hq : run O q x=some v) :
    run O (sumE p q) x=some (u+v) := by simp [sumE,run_compose,hp,hq,run]
lemma run_prodE {n : ℕ} (O : IndependenceOracle n) {a} (p q : Expression a .nat)
    (x : Value a) (u v : ℕ) (hp : run O p x=some u) (hq : run O q x=some v) :
    run O (prodE p q) x=some (u*v) := by simp [prodE,run_compose,hp,hq,run]
lemma controlled_sumE {a} (p q : Expression a .nat) (hp : Controlled p) (hq : Controlled q) :
    Controlled (sumE p q) := by unfold sumE; repeat first
                                               | assumption
                                               | exact controlled_atomic _ trivial
                                               | exact controlled_wordRange
                                               | exact controlled_boolNot
                                               | exact controlled_boolAnd
                                               | exact controlled_boolOr
                                               | exact controlled_natEqual
                                               | exact controlled_natEqZero
                                               | exact controlled_natSub
                                               | exact controlled_natDiv
                                               | exact controlled_natMod
                                               | exact controlled_natDivRem
                                               | exact controlled_swap
                                               | exact controlled_listLength
                                               | exact controlled_wordLength
                                               | exact controlled_fromList
                                               | exact controlled_listReverse
                                               | exact controlled_listAppend
                                               | exact controlled_productCode
                                               | exact controlled_wordGet
                                               | exact controlled_wordNot
                                               | exact controlled_wordCount
                                               | exact controlled_deficiency
                                               | exact controlled_listAll
                                               | exact controlled_splitAt
                                               | exact controlled_take
                                               | exact controlled_drop
                                               | exact controlled_headD
                                               | exact controlled_getD
                                               | exact controlled_normalizeRat
                                               | exact controlled_ratAdd
                                               | exact controlled_ratMul
                                               | exact controlled_ratDiv
                                               | exact controlled_ratLess
                                               | exact controlled_ratMinOne
                                               | exact controlled_ratSum
                                               | exact controlled_ratProduct
                                               | apply controlled_mapWith
                                               | apply controlled_filterWith
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
                                               | apply controlled_applyIf
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_applyIf
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
lemma controlled_prodE {a} (p q : Expression a .nat) (hp : Controlled p) (hq : Controlled q) :
    Controlled (prodE p q) := by unfold prodE; repeat first
                                                 | assumption
                                                 | exact controlled_atomic _ trivial
                                                 | exact controlled_wordRange
                                                 | exact controlled_boolNot
                                                 | exact controlled_boolAnd
                                                 | exact controlled_boolOr
                                                 | exact controlled_natEqual
                                                 | exact controlled_natEqZero
                                                 | exact controlled_natSub
                                                 | exact controlled_natDiv
                                                 | exact controlled_natMod
                                                 | exact controlled_natDivRem
                                                 | exact controlled_swap
                                                 | exact controlled_listLength
                                                 | exact controlled_wordLength
                                                 | exact controlled_fromList
                                                 | exact controlled_listReverse
                                                 | exact controlled_listAppend
                                                 | exact controlled_productCode
                                                 | exact controlled_wordGet
                                                 | exact controlled_wordNot
                                                 | exact controlled_wordCount
                                                 | exact controlled_deficiency
                                                 | exact controlled_listAll
                                                 | exact controlled_splitAt
                                                 | exact controlled_take
                                                 | exact controlled_drop
                                                 | exact controlled_headD
                                                 | exact controlled_getD
                                                 | exact controlled_normalizeRat
                                                 | exact controlled_ratAdd
                                                 | exact controlled_ratMul
                                                 | exact controlled_ratDiv
                                                 | exact controlled_ratLess
                                                 | exact controlled_ratMinOne
                                                 | exact controlled_ratSum
                                                 | exact controlled_ratProduct
                                                 | apply controlled_mapWith
                                                 | apply controlled_filterWith
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn
                                                 | apply controlled_applyIf
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_applyIf
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn

def ceilDivCode : Expression NN .nat :=
  both fst (both (sumE snd fst) (constant 1) >>> natSub) >>> divRem >>> snd
lemma run_ceilDivCode {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) (ha : 0<a) :
    run O ceilDivCode (a,b)=some ((b+a-1)/a) := by
  simp only [ceilDivCode,sumE,run_compose,run_both,run_fst,run_snd,run_constant,
    Option.bind_some,Option.map_some]
  simp only [show run O add (b,a)=some (b+a) by rfl,Option.bind_some,]
  rw [run_natSub]
  simp [run,ha.ne']
lemma controlled_ceilDivCode : Controlled ceilDivCode := by
  unfold ceilDivCode sumE
  have h := controlled_natSub
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

def lengthNatCode : Expression .nat .nat := toBits >>> toList >>> listLength
lemma run_lengthNatCode {n : ℕ} (O : IndependenceOracle n) (x : ℕ) :
    run O lengthNatCode x=some x.bits.length := by
  change run O (listLength (a:=.bool)) x.bits=_
  exact run_listLength O _
lemma controlled_lengthNatCode : Controlled lengthNatCode := by
  unfold lengthNatCode
  have h := controlled_listLength (a:=.bool)
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

def annealLengthCode : Expression NN .nat :=
  prodE (prodE (constant 2) fst) (sumE fst (sumE snd (constant 5)))
lemma run_annealLengthCode {n : ℕ} (O : IndependenceOracle n) (x e : ℕ) :
    run O annealLengthCode (x,e)=some (2*x*(x+(e+5))) := by
  simp [annealLengthCode,prodE,sumE,run_compose,run]
lemma controlled_annealLengthCode : Controlled annealLengthCode := by unfold annealLengthCode prodE sumE; repeat first
                                                                                                            | assumption
                                                                                                            | exact controlled_atomic _ trivial
                                                                                                            | exact controlled_wordRange
                                                                                                            | exact controlled_boolNot
                                                                                                            | exact controlled_boolAnd
                                                                                                            | exact controlled_boolOr
                                                                                                            | exact controlled_natEqual
                                                                                                            | exact controlled_natEqZero
                                                                                                            | exact controlled_natSub
                                                                                                            | exact controlled_natDiv
                                                                                                            | exact controlled_natMod
                                                                                                            | exact controlled_natDivRem
                                                                                                            | exact controlled_swap
                                                                                                            | exact controlled_listLength
                                                                                                            | exact controlled_wordLength
                                                                                                            | exact controlled_fromList
                                                                                                            | exact controlled_listReverse
                                                                                                            | exact controlled_listAppend
                                                                                                            | exact controlled_productCode
                                                                                                            | exact controlled_wordGet
                                                                                                            | exact controlled_wordNot
                                                                                                            | exact controlled_wordCount
                                                                                                            | exact controlled_deficiency
                                                                                                            | exact controlled_listAll
                                                                                                            | exact controlled_splitAt
                                                                                                            | exact controlled_take
                                                                                                            | exact controlled_drop
                                                                                                            | exact controlled_headD
                                                                                                            | exact controlled_getD
                                                                                                            | exact controlled_normalizeRat
                                                                                                            | exact controlled_ratAdd
                                                                                                            | exact controlled_ratMul
                                                                                                            | exact controlled_ratDiv
                                                                                                            | exact controlled_ratLess
                                                                                                            | exact controlled_ratMinOne
                                                                                                            | exact controlled_ratSum
                                                                                                            | exact controlled_ratProduct
                                                                                                            | apply controlled_mapWith
                                                                                                            | apply controlled_filterWith
                                                                                                            | apply controlled_onLeft
                                                                                                            | apply controlled_onRight
                                                                                                            | apply controlled_letIn
                                                                                                            | apply controlled_applyIf
                                                                                                            | apply controlled_compose
                                                                                                            | apply controlled_both
                                                                                                            | apply controlled_branch
                                                                                                            | apply controlled_compose
                                                                                                            | apply controlled_both
                                                                                                            | apply controlled_branch
                                                                                                            | apply controlled_applyIf
                                                                                                            | apply controlled_onLeft
                                                                                                            | apply controlled_onRight
                                                                                                            | apply controlled_letIn

def sampleCountCode : Expression (.prod .nat NN) .nat :=
  sumE (prodE (prodE (prodE (constant (10^14))
    (sumE (snd >>> fst) (constant 1) >>> natPow 3)) (fst >>> natPow 14))
      (snd >>> snd >>> natPow 2)) (constant 1)
lemma run_sampleCountCode {n : ℕ} (O : IndependenceOracle n) (x L E : ℕ) :
    run O sampleCountCode (x,(L,E))=some (10^14*(L+1)^3*x^14*E^2+1) := by
  simp only [sampleCountCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,
    Option.bind_some,Option.map_some,run_natPow]
  rfl
lemma controlled_sampleCountCode : Controlled sampleCountCode := by
  unfold sampleCountCode
  apply controlled_sumE
  · apply controlled_prodE
    · apply controlled_prodE
      · apply controlled_prodE
        · repeat first
            | assumption
            | exact controlled_atomic _ trivial
            | exact controlled_wordRange
            | exact controlled_boolNot
            | exact controlled_boolAnd
            | exact controlled_boolOr
            | exact controlled_natEqual
            | exact controlled_natEqZero
            | exact controlled_natSub
            | exact controlled_natDiv
            | exact controlled_natMod
            | exact controlled_natDivRem
            | exact controlled_swap
            | exact controlled_listLength
            | exact controlled_wordLength
            | exact controlled_fromList
            | exact controlled_listReverse
            | exact controlled_listAppend
            | exact controlled_productCode
            | exact controlled_wordGet
            | exact controlled_wordNot
            | exact controlled_wordCount
            | exact controlled_deficiency
            | exact controlled_listAll
            | exact controlled_splitAt
            | exact controlled_take
            | exact controlled_drop
            | exact controlled_headD
            | exact controlled_getD
            | exact controlled_normalizeRat
            | exact controlled_ratAdd
            | exact controlled_ratMul
            | exact controlled_ratDiv
            | exact controlled_ratLess
            | exact controlled_ratMinOne
            | exact controlled_ratSum
            | exact controlled_ratProduct
            | apply controlled_mapWith
            | apply controlled_filterWith
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
            | apply controlled_applyIf
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_applyIf
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
        · apply controlled_compose
          · apply controlled_sumE <;> repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
          · exact controlled_natPow 3
      · apply controlled_compose
        · repeat first
            | assumption
            | exact controlled_atomic _ trivial
            | exact controlled_wordRange
            | exact controlled_boolNot
            | exact controlled_boolAnd
            | exact controlled_boolOr
            | exact controlled_natEqual
            | exact controlled_natEqZero
            | exact controlled_natSub
            | exact controlled_natDiv
            | exact controlled_natMod
            | exact controlled_natDivRem
            | exact controlled_swap
            | exact controlled_listLength
            | exact controlled_wordLength
            | exact controlled_fromList
            | exact controlled_listReverse
            | exact controlled_listAppend
            | exact controlled_productCode
            | exact controlled_wordGet
            | exact controlled_wordNot
            | exact controlled_wordCount
            | exact controlled_deficiency
            | exact controlled_listAll
            | exact controlled_splitAt
            | exact controlled_take
            | exact controlled_drop
            | exact controlled_headD
            | exact controlled_getD
            | exact controlled_normalizeRat
            | exact controlled_ratAdd
            | exact controlled_ratMul
            | exact controlled_ratDiv
            | exact controlled_ratLess
            | exact controlled_ratMinOne
            | exact controlled_ratSum
            | exact controlled_ratProduct
            | apply controlled_mapWith
            | apply controlled_filterWith
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
            | apply controlled_applyIf
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_applyIf
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
        · exact controlled_natPow 14
    · apply controlled_compose
      · repeat first
          | assumption
          | exact controlled_atomic _ trivial
          | exact controlled_wordRange
          | exact controlled_boolNot
          | exact controlled_boolAnd
          | exact controlled_boolOr
          | exact controlled_natEqual
          | exact controlled_natEqZero
          | exact controlled_natSub
          | exact controlled_natDiv
          | exact controlled_natMod
          | exact controlled_natDivRem
          | exact controlled_swap
          | exact controlled_listLength
          | exact controlled_wordLength
          | exact controlled_fromList
          | exact controlled_listReverse
          | exact controlled_listAppend
          | exact controlled_productCode
          | exact controlled_wordGet
          | exact controlled_wordNot
          | exact controlled_wordCount
          | exact controlled_deficiency
          | exact controlled_listAll
          | exact controlled_splitAt
          | exact controlled_take
          | exact controlled_drop
          | exact controlled_headD
          | exact controlled_getD
          | exact controlled_normalizeRat
          | exact controlled_ratAdd
          | exact controlled_ratMul
          | exact controlled_ratDiv
          | exact controlled_ratLess
          | exact controlled_ratMinOne
          | exact controlled_ratSum
          | exact controlled_ratProduct
          | apply controlled_mapWith
          | apply controlled_filterWith
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn
          | apply controlled_applyIf
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
          | apply controlled_applyIf
          | apply controlled_onLeft
          | apply controlled_onRight
          | apply controlled_letIn
      · apply controlled_compose
        · repeat first
            | assumption
            | exact controlled_atomic _ trivial
            | exact controlled_wordRange
            | exact controlled_boolNot
            | exact controlled_boolAnd
            | exact controlled_boolOr
            | exact controlled_natEqual
            | exact controlled_natEqZero
            | exact controlled_natSub
            | exact controlled_natDiv
            | exact controlled_natMod
            | exact controlled_natDivRem
            | exact controlled_swap
            | exact controlled_listLength
            | exact controlled_wordLength
            | exact controlled_fromList
            | exact controlled_listReverse
            | exact controlled_listAppend
            | exact controlled_productCode
            | exact controlled_wordGet
            | exact controlled_wordNot
            | exact controlled_wordCount
            | exact controlled_deficiency
            | exact controlled_listAll
            | exact controlled_splitAt
            | exact controlled_take
            | exact controlled_drop
            | exact controlled_headD
            | exact controlled_getD
            | exact controlled_normalizeRat
            | exact controlled_ratAdd
            | exact controlled_ratMul
            | exact controlled_ratDiv
            | exact controlled_ratLess
            | exact controlled_ratMinOne
            | exact controlled_ratSum
            | exact controlled_ratProduct
            | apply controlled_mapWith
            | apply controlled_filterWith
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
            | apply controlled_applyIf
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_compose
            | apply controlled_both
            | apply controlled_branch
            | apply controlled_applyIf
            | apply controlled_onLeft
            | apply controlled_onRight
            | apply controlled_letIn
        · exact controlled_natPow 2
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | exact controlled_wordRange
      | exact controlled_boolNot
      | exact controlled_boolAnd
      | exact controlled_boolOr
      | exact controlled_natEqual
      | exact controlled_natEqZero
      | exact controlled_natSub
      | exact controlled_natDiv
      | exact controlled_natMod
      | exact controlled_natDivRem
      | exact controlled_swap
      | exact controlled_listLength
      | exact controlled_wordLength
      | exact controlled_fromList
      | exact controlled_listReverse
      | exact controlled_listAppend
      | exact controlled_productCode
      | exact controlled_wordGet
      | exact controlled_wordNot
      | exact controlled_wordCount
      | exact controlled_deficiency
      | exact controlled_listAll
      | exact controlled_splitAt
      | exact controlled_take
      | exact controlled_drop
      | exact controlled_headD
      | exact controlled_getD
      | exact controlled_normalizeRat
      | exact controlled_ratAdd
      | exact controlled_ratMul
      | exact controlled_ratDiv
      | exact controlled_ratLess
      | exact controlled_ratMinOne
      | exact controlled_ratSum
      | exact controlled_ratProduct
      | apply controlled_mapWith
      | apply controlled_filterWith
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
      | apply controlled_applyIf
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_applyIf
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn

def tauCode : Expression NN .nat :=
  prodE (prodE (constant 20) (fst >>> natPow 4))
    (sumE (prodE fst (sumE snd (constant 1))) (constant 2))
def capCode : Expression NN .nat :=
  prodE (prodE (prodE (constant 2000) (sumE snd (constant 1) >>> natPow 2))
    (fst >>> natPow 2)) tauCode
lemma run_tauCode {n : ℕ} (O : IndependenceOracle n) (x L : ℕ) :
    run O tauCode (x,L)=some (20*x^4*(x*(L+1)+2)) := by
  simp only [tauCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,
    Option.bind_some,Option.map_some,run_natPow]
  rfl
lemma run_capCode {n : ℕ} (O : IndependenceOracle n) (x L : ℕ) :
    run O capCode (x,L)=some (restartCap x L) := by
  simp only [capCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,
    Option.bind_some,Option.map_some,run_natPow]
  simp only [run,Option.bind_some,Option.map_some]
  rw [run_tauCode]
  rfl
lemma controlled_tauCode : Controlled tauCode := by
  unfold tauCode prodE sumE
  have h4 := controlled_natPow 4
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_capCode : Controlled capCode := by
  unfold capCode prodE sumE
  have h2 := controlled_natPow 2
  have ht := controlled_tauCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

def chunkValues {α : Type*} (m h : ℕ) (xs : List α) : List (List α) :=
  (List.range m).map (fun i => (xs.drop (i*h)).take h)
def chunkStep {a : DataType} : Expression (.prod .nat (.prod (.list a) .nat)) (.list a) :=
  both (both (snd >>> fst) (prodE fst (snd >>> snd)) >>> dropCode) (snd >>> snd) >>> takeCode
def chunksCode {a : DataType} : Expression (.prod (.list a) NN) (.list (.list a)) :=
  both ((snd >>> fst) >>> rangeCode) (both fst (snd >>> snd)) >>> mapWith chunkStep
lemma run_chunkStep {n : ℕ} (O : IndependenceOracle n) {a : DataType}
    (i h : ℕ) (xs : List (Value a)) :
    run O chunkStep (i,(xs,h))=some ((xs.drop (i*h)).take h) := by
  simp only [chunkStep,prodE,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  simp only [run,Option.map_some,Option.bind_some]
  rw [run_dropCode,Option.bind_some,Option.bind_some,run_takeCode]
lemma run_chunksCode {n : ℕ} (O : IndependenceOracle n) {a : DataType}
    (xs : List (Value a)) (m h : ℕ) :
    run O chunksCode (xs,(m,h))=some (chunkValues m h xs) := by
  simp only [chunksCode,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_rangeCode,Option.bind_some,Option.bind_some]
  exact run_mapWith O chunkStep (fun i ctx => (ctx.1.drop (i*ctx.2)).take ctx.2)
    (fun i ctx => run_chunkStep O i ctx.2 ctx.1) _ _
lemma chunkValues_zero {α : Type*} (h : ℕ) (xs : List α) : chunkValues 0 h xs=[] := rfl
lemma chunkValues_succ {α : Type*} (m h : ℕ) (xs : List α) :
    chunkValues (m+1) h xs=xs.take h::chunkValues m h (xs.drop h) := by
  simp only [chunkValues,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.zero_mul,List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,Nat.succ_eq_add_one,List.drop_drop,Nat.add_mul,Nat.one_mul,Nat.add_comm h]
lemma chunkValues_flatten {α : Type*} (h : ℕ) (xs : List (List α))
    (hx : ∀ x∈xs,x.length=h) : chunkValues xs.length h xs.flatten=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := hx x (by simp)
    have ht := ih (fun y hy => hx y (by simp [hy]))
    rw [List.length_cons,chunkValues_succ,List.flatten_cons,←hh,List.take_left,List.drop_left,hh,ht]
lemma chunkValues_ofFn {α : Type*} (m h : ℕ) (f : Fin m → Fin h → α) :
    chunkValues m h ((List.ofFn (fun i => List.ofFn (f i))).flatten)=
      List.ofFn (fun i => List.ofFn (f i)) := by
  convert chunkValues_flatten h (List.ofFn (fun i => List.ofFn (f i))) (by
    intro xs hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact List.length_ofFn) using 1 ; simp
end Expression
lemma controlled_chunkStep {a : DataType} : Controlled (chunkStep (a:=a)) := by
  unfold chunkStep prodE
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma attr_chunksCode {a : DataType} : AttrSafe (chunksCode (a:=a)) (fun S x => x.2.1≤S) := by
  unfold chunksCode
  apply attrSafe_post
  · apply attrSafe_both
    · apply attrSafe_pull _ rangeCode _ _ (by repeat first
                                                | assumption
                                                | exact controlled_atomic _ trivial
                                                | exact controlled_wordRange
                                                | exact controlled_boolNot
                                                | exact controlled_boolAnd
                                                | exact controlled_boolOr
                                                | exact controlled_natEqual
                                                | exact controlled_natEqZero
                                                | exact controlled_natSub
                                                | exact controlled_natDiv
                                                | exact controlled_natMod
                                                | exact controlled_natDivRem
                                                | exact controlled_swap
                                                | exact controlled_listLength
                                                | exact controlled_wordLength
                                                | exact controlled_fromList
                                                | exact controlled_listReverse
                                                | exact controlled_listAppend
                                                | exact controlled_productCode
                                                | exact controlled_wordGet
                                                | exact controlled_wordNot
                                                | exact controlled_wordCount
                                                | exact controlled_deficiency
                                                | exact controlled_listAll
                                                | exact controlled_splitAt
                                                | exact controlled_take
                                                | exact controlled_drop
                                                | exact controlled_headD
                                                | exact controlled_getD
                                                | exact controlled_normalizeRat
                                                | exact controlled_ratAdd
                                                | exact controlled_ratMul
                                                | exact controlled_ratDiv
                                                | exact controlled_ratLess
                                                | exact controlled_ratMinOne
                                                | exact controlled_ratSum
                                                | exact controlled_ratProduct
                                                | apply controlled_mapWith
                                                | apply controlled_filterWith
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn
                                                | apply controlled_applyIf
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_applyIf
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn) attr_rangeCode
        (fun S T h k hk => hk.trans h)
      intro n O S x hx y hy
      cases hy; exact hx
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · exact controlled_mapWith _ controlled_chunkStep

lemma ceil_nat_ratio (a b : ℕ) (ha : 0<a) : ⌈(b:ℚ)/a⌉₊=(b+a-1)/a := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by exact_mod_cast ha)).mpr
    have h : b≤a*((b+a-1)/a) := (ceilDiv_le_iff_le_mul ha).mp (le_rfl : b⌈/⌉a≤b⌈/⌉a)
    exact_mod_cast (by simpa [Nat.mul_comm] using h)
  · change b⌈/⌉a≤⌈(b:ℚ)/a⌉₊
    apply (ceilDiv_le_iff_le_mul ha).mpr
    have h := Nat.le_ceil ((b:ℚ)/a)
    have h' := (div_le_iff₀ (by exact_mod_cast ha : (0:ℚ)<a)).mp h
    have h'' : (b:ℚ)≤(a:ℚ)*(⌈(b:ℚ)/a⌉₊:ℚ) := by simpa [mul_comm] using h'
    exact_mod_cast h''
lemma inverse_ceiling_input (ε : ℚ) (hε : 0<ε) :
    ⌈ε⁻¹⌉₊=(ε.den+ε.num.natAbs-1)/ε.num.natAbs := by
  have hp : 0<ε.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hε))
  have hn : ((ε.num.natAbs:ℕ):ℚ)=ε.num := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr hε)]
  rw [←ceil_nat_ratio _ _ hp]
  congr 1
  rw [hn]
  conv_lhs => rw [←Rat.num_div_den ε,inv_div]
open Expression Effect
namespace Expression
def frozenN : Expression FrozenData .nat := fst >>> fst
def frozenL : Expression FrozenData .nat :=
  both frozenN (snd >>> fst >>> snd >>> lengthNatCode) >>> annealLengthCode
def frozenE : Expression FrozenData .nat := snd >>> fst >>> ceilDivCode
def frozenSamples : Expression FrozenData .nat :=
  both frozenN (both frozenL frozenE) >>> sampleCountCode
def frozenParams : Expression FrozenData AlgorithmParams :=
  both fst (both (both frozenSamples frozenL)
    (both (both frozenN frozenL >>> capCode) (both frozenN frozenL >>> tauCode)))
def frozenReps : Expression FrozenData .nat :=
  prodE (constant 64) (sumE (snd >>> snd >>> snd >>> lengthNatCode) (constant 1))

abbrev Recipe3 := DataType.prod .nat NN
def drawsCode : Expression Recipe3 .nat :=
  prodE (sumE (sumE (constant 1)
     (prodE (prodE (prodE (constant 3) (snd >>> snd))
        (sumE (both fst (snd >>> snd) >>> capCode) (constant 1)))
          (both fst (snd >>> snd) >>> tauCode)))
      (prodE (constant 3) (snd >>> fst))) (sumE (snd >>> snd) (constant 1))
def wordBoundCode : Expression Recipe3 .nat :=
  sumE (sumE (sumE
    (prodE (constant 2) (sumE (sumE (constant 2) (prodE (snd >>> fst) (snd >>> snd)))
      (prodE (prodE (constant 2) fst) (prodE fst (snd >>> snd)))))
    (fst >>> natPow 2)) fst) (constant 4)
def frozenRecipe3 : Expression FrozenData Recipe3 := both frozenN (both frozenSamples frozenL)
def frozenDraws : Expression FrozenData .nat := frozenRecipe3 >>> drawsCode
def frozenWordBound : Expression FrozenData .nat := frozenRecipe3 >>> wordBoundCode
abbrev BankShape := DataType.prod .nat NN
abbrev PreparedData := DataType.prod AlgorithmParams BankShape
def frozenPrepared : Expression FrozenData PreparedData :=
  both frozenParams (both frozenReps (both frozenDraws frozenWordBound))
def bitCountCode : Expression BankShape .nat :=
  prodE (prodE (prodE fst (snd >>> snd)) (sumE (snd >>> fst) (constant 6))) (snd >>> fst)
def frozenBitCount : Expression FrozenData .nat :=
  frozenPrepared >>> snd >>> bitCountCode
lemma run_frozenN {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) :
    run O frozenN (frozenValue n r ε δ)=some n := rfl
lemma run_frozenL {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) :
    run O frozenL (frozenValue n r ε δ)=some (annealLength n (accuracyExponent ε)) := by
  simp only [frozenL,frozenN,run_compose,run_both,run_fst,run_snd,Option.bind_some,frozenValue]
  rw [run_lengthNatCode,Option.map_some,Option.bind_some,run_annealLengthCode]
  rfl
lemma run_frozenE {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    run O frozenE (frozenValue n r ε δ)=some ⌈ε⁻¹⌉₊ := by
  change run O ceilDivCode (ε.num.natAbs,ε.den)=_
  rw [run_ceilDivCode O _ _ (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hε))),inverse_ceiling_input ε hε]
lemma run_frozenSamples {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    run O frozenSamples (frozenValue n r ε δ)=some (sampleCount n (annealLength n (accuracyExponent ε)) ε) := by
  simp only [frozenSamples,run_compose,run_both,run_frozenN,run_frozenL,run_frozenE O r ε δ hε,Option.bind_some,Option.map_some]
  rw [run_sampleCountCode]; rfl
lemma run_frozenParams {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    run O frozenParams (frozenValue n r ε δ)=some (params n r (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε))) := by
  simp only [frozenParams,run_both,run_compose,run_fst,run_frozenN,run_frozenL,run_frozenSamples O r ε δ hε,Option.bind_some,Option.map_some]
  rw [run_capCode,run_tauCode]; rfl
lemma run_frozenReps {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) :
    run O frozenReps (frozenValue n r ε δ)=some (repetitionCount δ) := by
  simp only [frozenReps,prodE,sumE,run_compose,run_both,run_constant,run_snd,Option.bind_some,Option.map_some,frozenValue]
  rw [run_lengthNatCode]; rfl
lemma run_drawsCode {n : ℕ} (O : IndependenceOracle n) (x N L : ℕ) :
    run O drawsCode (x,(N,L))=some (algorithmDrawBound x N L) := by
  simp only [drawsCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_capCode O,run_tauCode O]
  rfl
lemma run_wordBoundCode {n : ℕ} (O : IndependenceOracle n) (x N L : ℕ) :
    run O wordBoundCode (x,(N,L))=some (drawWordBound x N L) := by
  simp only [wordBoundCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,Option.bind_some,Option.map_some,run_natPow]
  rfl
lemma run_frozenRecipe3 {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    run O frozenRecipe3 (frozenValue n r ε δ)=some (n,(sampleCount n (annealLength n (accuracyExponent ε)) ε,annealLength n (accuracyExponent ε))) := by
  simp only [frozenRecipe3,run_both,run_frozenN,run_frozenL,run_frozenSamples O r ε δ hε,Option.bind_some,Option.map_some]
lemma run_frozenPrepared {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    run O frozenPrepared (frozenValue n r ε δ)=some (params n r N L,(repetitionCount δ,(algorithmDrawBound n N L,drawWordBound n N L))) := by
  simp only [frozenPrepared,frozenDraws,frozenWordBound,run_both,run_compose,run_frozenParams O r ε δ hε,run_frozenReps,run_frozenRecipe3 O r ε δ hε,Option.bind_some]
  rw [run_drawsCode O,run_wordBoundCode O]
  rfl
lemma run_bitCountCode {n : ℕ} (O : IndependenceOracle n) (R M H : ℕ) :
    run O bitCountCode (R,(M,H))=some (R*H*(M+6)*M) := by
  simp only [bitCountCode,prodE,sumE,run_compose,run_both,run_constant,run_fst,run_snd,Option.bind_some,Option.map_some]
  rfl
lemma run_frozenBitCount {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    run O frozenBitCount (frozenValue n r ε δ)=some (fairBitCount n ε δ) := by
  simp only [frozenBitCount,run_compose,run_frozenPrepared O r ε δ hε,run_snd,Option.bind_some]
  rfl
lemma controlled_frozenN : Controlled frozenN := by unfold frozenN; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | exact controlled_wordRange
                                                                      | exact controlled_boolNot
                                                                      | exact controlled_boolAnd
                                                                      | exact controlled_boolOr
                                                                      | exact controlled_natEqual
                                                                      | exact controlled_natEqZero
                                                                      | exact controlled_natSub
                                                                      | exact controlled_natDiv
                                                                      | exact controlled_natMod
                                                                      | exact controlled_natDivRem
                                                                      | exact controlled_swap
                                                                      | exact controlled_listLength
                                                                      | exact controlled_wordLength
                                                                      | exact controlled_fromList
                                                                      | exact controlled_listReverse
                                                                      | exact controlled_listAppend
                                                                      | exact controlled_productCode
                                                                      | exact controlled_wordGet
                                                                      | exact controlled_wordNot
                                                                      | exact controlled_wordCount
                                                                      | exact controlled_deficiency
                                                                      | exact controlled_listAll
                                                                      | exact controlled_splitAt
                                                                      | exact controlled_take
                                                                      | exact controlled_drop
                                                                      | exact controlled_headD
                                                                      | exact controlled_getD
                                                                      | exact controlled_normalizeRat
                                                                      | exact controlled_ratAdd
                                                                      | exact controlled_ratMul
                                                                      | exact controlled_ratDiv
                                                                      | exact controlled_ratLess
                                                                      | exact controlled_ratMinOne
                                                                      | exact controlled_ratSum
                                                                      | exact controlled_ratProduct
                                                                      | apply controlled_mapWith
                                                                      | apply controlled_filterWith
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
lemma controlled_frozenL : Controlled frozenL := by
  unfold frozenL
  have hn := controlled_frozenN
  have hl := controlled_lengthNatCode
  have ha := controlled_annealLengthCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenE : Controlled frozenE := by
  unfold frozenE
  have h := controlled_ceilDivCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenSamples : Controlled frozenSamples := by
  unfold frozenSamples
  have hn := controlled_frozenN
  have hl := controlled_frozenL
  have he := controlled_frozenE
  have hs := controlled_sampleCountCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenParams : Controlled frozenParams := by
  unfold frozenParams
  have hn := controlled_frozenN
  have hl := controlled_frozenL
  have hs := controlled_frozenSamples
  have hc := controlled_capCode
  have ht := controlled_tauCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenReps : Controlled frozenReps := by
  unfold frozenReps prodE sumE
  have h := controlled_lengthNatCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_drawsCode : Controlled drawsCode := by
  unfold drawsCode prodE sumE
  have hc := controlled_capCode
  have ht := controlled_tauCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_wordBoundCode : Controlled wordBoundCode := by
  unfold wordBoundCode prodE sumE
  have h := controlled_natPow 2
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenRecipe3 : Controlled frozenRecipe3 := by
  unfold frozenRecipe3
  have hn := controlled_frozenN
  have hl := controlled_frozenL
  have hs := controlled_frozenSamples
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_frozenPrepared : Controlled frozenPrepared := by
  unfold frozenPrepared frozenDraws frozenWordBound
  have hp := controlled_frozenParams
  have hr := controlled_frozenReps
  have h3 := controlled_frozenRecipe3
  have hd := controlled_drawsCode
  have hw := controlled_wordBoundCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_bitCountCode : Controlled bitCountCode := by unfold bitCountCode prodE sumE; repeat first
                                                                                                | assumption
                                                                                                | exact controlled_atomic _ trivial
                                                                                                | exact controlled_wordRange
                                                                                                | exact controlled_boolNot
                                                                                                | exact controlled_boolAnd
                                                                                                | exact controlled_boolOr
                                                                                                | exact controlled_natEqual
                                                                                                | exact controlled_natEqZero
                                                                                                | exact controlled_natSub
                                                                                                | exact controlled_natDiv
                                                                                                | exact controlled_natMod
                                                                                                | exact controlled_natDivRem
                                                                                                | exact controlled_swap
                                                                                                | exact controlled_listLength
                                                                                                | exact controlled_wordLength
                                                                                                | exact controlled_fromList
                                                                                                | exact controlled_listReverse
                                                                                                | exact controlled_listAppend
                                                                                                | exact controlled_productCode
                                                                                                | exact controlled_wordGet
                                                                                                | exact controlled_wordNot
                                                                                                | exact controlled_wordCount
                                                                                                | exact controlled_deficiency
                                                                                                | exact controlled_listAll
                                                                                                | exact controlled_splitAt
                                                                                                | exact controlled_take
                                                                                                | exact controlled_drop
                                                                                                | exact controlled_headD
                                                                                                | exact controlled_getD
                                                                                                | exact controlled_normalizeRat
                                                                                                | exact controlled_ratAdd
                                                                                                | exact controlled_ratMul
                                                                                                | exact controlled_ratDiv
                                                                                                | exact controlled_ratLess
                                                                                                | exact controlled_ratMinOne
                                                                                                | exact controlled_ratSum
                                                                                                | exact controlled_ratProduct
                                                                                                | apply controlled_mapWith
                                                                                                | apply controlled_filterWith
                                                                                                | apply controlled_onLeft
                                                                                                | apply controlled_onRight
                                                                                                | apply controlled_letIn
                                                                                                | apply controlled_applyIf
                                                                                                | apply controlled_compose
                                                                                                | apply controlled_both
                                                                                                | apply controlled_branch
                                                                                                | apply controlled_compose
                                                                                                | apply controlled_both
                                                                                                | apply controlled_branch
                                                                                                | apply controlled_applyIf
                                                                                                | apply controlled_onLeft
                                                                                                | apply controlled_onRight
                                                                                                | apply controlled_letIn
lemma controlled_frozenBitCount : Controlled frozenBitCount := by
  unfold frozenBitCount
  have hp := controlled_frozenPrepared
  have hb := controlled_bitCountCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

abbrev Shape3 := DataType.prod .nat NN
abbrev Shape4 := DataType.prod .nat Shape3

def rowsCode : Expression (.prod (.list .bool) NN) RandomRows :=
  chunksCode >>> mapEach fromList
def bankCode : Expression (.prod (.list .bool) Shape3) BankData :=
  both (both fst (both (snd >>> fst) (prodE (snd >>> snd >>> fst) (snd >>> snd >>> snd))) >>> chunksCode)
    (snd >>> snd) >>> mapWith rowsCode
def banksCode : Expression (.prod (.list .bool) Shape4) (.list BankData) :=
  both (both fst (both (snd >>> fst) (prodE (snd >>> snd >>> fst)
      (prodE (snd >>> snd >>> snd >>> fst) (snd >>> snd >>> snd >>> snd)))) >>> chunksCode)
    (snd >>> snd) >>> mapWith bankCode
def shape4Code : Expression BankShape Shape4 :=
  both fst (both (snd >>> fst) (both (sumE (snd >>> fst) (constant 6)) (snd >>> snd)))
def reshapeCode : Expression (.prod .word BankShape) (.list BankData) :=
  both (fst >>> toList) (snd >>> shape4Code) >>> banksCode
lemma run_rowsCode {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (D H : ℕ) :
    run O rowsCode (xs,(D,H))=some (chunkValues D H xs) := by
  rw [rowsCode,run_compose,run_chunksCode,Option.bind_some]
  simpa using run_mapEach O fromList (fun x => x) (run_fromList O) (chunkValues D H xs)
lemma run_bankCode {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (M D H : ℕ) :
    run O bankCode (xs,(M,(D,H)))=
      some ((chunkValues M (D*H) xs).map (chunkValues D H)) := by
  simp only [bankCode,prodE,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  simp only [run,Option.map_some,Option.bind_some,Option.bind_assoc]
  change ((run O chunksCode (xs,(M,D*H))).bind fun ys => run O (mapWith rowsCode) (ys,(D,H)))=_
  rw [run_chunksCode,Option.bind_some]
  exact run_mapWith O rowsCode (fun ys ctx => chunkValues ctx.1 ctx.2 ys)
    (fun ys ctx => run_rowsCode O ys ctx.1 ctx.2) _ _
lemma run_banksCode {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (R M D H : ℕ) :
    run O banksCode (xs,(R,(M,(D,H))))=
      some ((chunkValues R (M*(D*H)) xs).map (fun ys =>
        (chunkValues M (D*H) ys).map (chunkValues D H))) := by
  simp only [banksCode,prodE,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  simp only [run,Option.map_some,Option.bind_some,Option.bind_assoc]
  change ((run O chunksCode (xs,(R,M*(D*H)))).bind fun ys => run O (mapWith bankCode) (ys,(M,(D,H))))=_
  rw [run_chunksCode,Option.bind_some]
  exact run_mapWith O bankCode (fun ys ctx =>
    (chunkValues ctx.1 (ctx.2.1*ctx.2.2) ys).map (chunkValues ctx.2.1 ctx.2.2))
    (fun ys ctx => run_bankCode O ys ctx.1 ctx.2.1 ctx.2.2) _ _
lemma run_shape4Code {n : ℕ} (O : IndependenceOracle n) (R M H : ℕ) :
    run O shape4Code (R,(M,H))=some (R,(M,(M+6,H))) := rfl
lemma controlled_shape4Code : Controlled shape4Code := by unfold shape4Code sumE; repeat first
                                                                                    | assumption
                                                                                    | exact controlled_atomic _ trivial
                                                                                    | exact controlled_wordRange
                                                                                    | exact controlled_boolNot
                                                                                    | exact controlled_boolAnd
                                                                                    | exact controlled_boolOr
                                                                                    | exact controlled_natEqual
                                                                                    | exact controlled_natEqZero
                                                                                    | exact controlled_natSub
                                                                                    | exact controlled_natDiv
                                                                                    | exact controlled_natMod
                                                                                    | exact controlled_natDivRem
                                                                                    | exact controlled_swap
                                                                                    | exact controlled_listLength
                                                                                    | exact controlled_wordLength
                                                                                    | exact controlled_fromList
                                                                                    | exact controlled_listReverse
                                                                                    | exact controlled_listAppend
                                                                                    | exact controlled_productCode
                                                                                    | exact controlled_wordGet
                                                                                    | exact controlled_wordNot
                                                                                    | exact controlled_wordCount
                                                                                    | exact controlled_deficiency
                                                                                    | exact controlled_listAll
                                                                                    | exact controlled_splitAt
                                                                                    | exact controlled_take
                                                                                    | exact controlled_drop
                                                                                    | exact controlled_headD
                                                                                    | exact controlled_getD
                                                                                    | exact controlled_normalizeRat
                                                                                    | exact controlled_ratAdd
                                                                                    | exact controlled_ratMul
                                                                                    | exact controlled_ratDiv
                                                                                    | exact controlled_ratLess
                                                                                    | exact controlled_ratMinOne
                                                                                    | exact controlled_ratSum
                                                                                    | exact controlled_ratProduct
                                                                                    | apply controlled_mapWith
                                                                                    | apply controlled_filterWith
                                                                                    | apply controlled_onLeft
                                                                                    | apply controlled_onRight
                                                                                    | apply controlled_letIn
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_onLeft
                                                                                    | apply controlled_onRight
                                                                                    | apply controlled_letIn
lemma attr_rowsCode : AttrSafe rowsCode (fun S z => z.2.1≤S) := by
  unfold rowsCode
  exact attrSafe_post _ _ _ attr_chunksCode (controlled_mapEach _ controlled_fromList)
lemma attr_bankCode : AttrSafe bankCode (fun S z => z.2.1≤S ∧ z.2.2.1≤S) := by
  let A : Attribute (.prod (.list (.list .bool)) NN) := fun S z => z.2.1≤S
  have hm : A.Mono := by intro S T h z hz; exact hz.trans h
  unfold bankCode
  refine attrSafe_compose _ _ _ A ?_ ?_ hm ?_
  · apply attrSafe_both
    · apply attrSafe_pull _ chunksCode _ _ (by unfold prodE; repeat first
                                                               | assumption
                                                               | exact controlled_atomic _ trivial
                                                               | exact controlled_wordRange
                                                               | exact controlled_boolNot
                                                               | exact controlled_boolAnd
                                                               | exact controlled_boolOr
                                                               | exact controlled_natEqual
                                                               | exact controlled_natEqZero
                                                               | exact controlled_natSub
                                                               | exact controlled_natDiv
                                                               | exact controlled_natMod
                                                               | exact controlled_natDivRem
                                                               | exact controlled_swap
                                                               | exact controlled_listLength
                                                               | exact controlled_wordLength
                                                               | exact controlled_fromList
                                                               | exact controlled_listReverse
                                                               | exact controlled_listAppend
                                                               | exact controlled_productCode
                                                               | exact controlled_wordGet
                                                               | exact controlled_wordNot
                                                               | exact controlled_wordCount
                                                               | exact controlled_deficiency
                                                               | exact controlled_listAll
                                                               | exact controlled_splitAt
                                                               | exact controlled_take
                                                               | exact controlled_drop
                                                               | exact controlled_headD
                                                               | exact controlled_getD
                                                               | exact controlled_normalizeRat
                                                               | exact controlled_ratAdd
                                                               | exact controlled_ratMul
                                                               | exact controlled_ratDiv
                                                               | exact controlled_ratLess
                                                               | exact controlled_ratMinOne
                                                               | exact controlled_ratSum
                                                               | exact controlled_ratProduct
                                                               | apply controlled_mapWith
                                                               | apply controlled_filterWith
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn
                                                               | apply controlled_applyIf
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_applyIf
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn) attr_chunksCode
        (fun S T h z hz => hz.trans h)
      intro n O S z hz y hy
      cases hy; exact hz.1
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · apply attrSafe_mono _ (attrSafe_mapWith rowsCode (fun S z => z.2.1≤S)
      (fun S T h z hz => hz.trans h) attr_rowsCode)
    intro S z hz xs hxs; exact hz
  · intro n O S z hz y hy
    have he := (run_both_parts O _ _ z y hy).2
    have he' : z.2.2=y.2 := Option.some.inj he
    dsimp only [A]
    rw [←he']
    exact hz.2
lemma attr_banksCode : AttrSafe banksCode (fun S z => z.2.1≤S ∧ z.2.2.1≤S ∧ z.2.2.2.1≤S) := by
  let A : Attribute (.prod (.list (.list .bool)) Shape3) := fun S z => z.2.1≤S ∧ z.2.2.1≤S
  have hm : A.Mono := by intro S T h z hz; exact ⟨hz.1.trans h,hz.2.trans h⟩
  unfold banksCode
  refine attrSafe_compose _ _ _ A ?_ ?_ hm ?_
  · apply attrSafe_both
    · apply attrSafe_pull _ chunksCode _ _ (by unfold prodE; repeat first
                                                               | assumption
                                                               | exact controlled_atomic _ trivial
                                                               | exact controlled_wordRange
                                                               | exact controlled_boolNot
                                                               | exact controlled_boolAnd
                                                               | exact controlled_boolOr
                                                               | exact controlled_natEqual
                                                               | exact controlled_natEqZero
                                                               | exact controlled_natSub
                                                               | exact controlled_natDiv
                                                               | exact controlled_natMod
                                                               | exact controlled_natDivRem
                                                               | exact controlled_swap
                                                               | exact controlled_listLength
                                                               | exact controlled_wordLength
                                                               | exact controlled_fromList
                                                               | exact controlled_listReverse
                                                               | exact controlled_listAppend
                                                               | exact controlled_productCode
                                                               | exact controlled_wordGet
                                                               | exact controlled_wordNot
                                                               | exact controlled_wordCount
                                                               | exact controlled_deficiency
                                                               | exact controlled_listAll
                                                               | exact controlled_splitAt
                                                               | exact controlled_take
                                                               | exact controlled_drop
                                                               | exact controlled_headD
                                                               | exact controlled_getD
                                                               | exact controlled_normalizeRat
                                                               | exact controlled_ratAdd
                                                               | exact controlled_ratMul
                                                               | exact controlled_ratDiv
                                                               | exact controlled_ratLess
                                                               | exact controlled_ratMinOne
                                                               | exact controlled_ratSum
                                                               | exact controlled_ratProduct
                                                               | apply controlled_mapWith
                                                               | apply controlled_filterWith
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn
                                                               | apply controlled_applyIf
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_applyIf
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn) attr_chunksCode
        (fun S T h z hz => hz.trans h)
      intro n O S z hz y hy
      cases hy; exact hz.1
    · exact attrSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _
  · apply attrSafe_mono _ (attrSafe_mapWith bankCode (fun S z => z.2.1≤S ∧ z.2.2.1≤S)
      (fun S T h z hz => ⟨hz.1.trans h,hz.2.trans h⟩) attr_bankCode)
    intro S z hz xs hxs; exact hz
  · intro n O S z hz y hy
    have he := (run_both_parts O _ _ z y hy).2
    have he' : z.2.2=y.2 := Option.some.inj he
    dsimp only [A]
    rw [←he']
    exact hz.2
lemma attr_reshapeCode : AttrSafe reshapeCode (fun S z => z.2.1≤S ∧ z.2.2.1+6≤S) := by
  unfold reshapeCode
  apply attrSafe_pull _ banksCode _ _ (by have h := controlled_shape4Code; repeat first
                                                                             | assumption
                                                                             | exact controlled_atomic _ trivial
                                                                             | exact controlled_wordRange
                                                                             | exact controlled_boolNot
                                                                             | exact controlled_boolAnd
                                                                             | exact controlled_boolOr
                                                                             | exact controlled_natEqual
                                                                             | exact controlled_natEqZero
                                                                             | exact controlled_natSub
                                                                             | exact controlled_natDiv
                                                                             | exact controlled_natMod
                                                                             | exact controlled_natDivRem
                                                                             | exact controlled_swap
                                                                             | exact controlled_listLength
                                                                             | exact controlled_wordLength
                                                                             | exact controlled_fromList
                                                                             | exact controlled_listReverse
                                                                             | exact controlled_listAppend
                                                                             | exact controlled_productCode
                                                                             | exact controlled_wordGet
                                                                             | exact controlled_wordNot
                                                                             | exact controlled_wordCount
                                                                             | exact controlled_deficiency
                                                                             | exact controlled_listAll
                                                                             | exact controlled_splitAt
                                                                             | exact controlled_take
                                                                             | exact controlled_drop
                                                                             | exact controlled_headD
                                                                             | exact controlled_getD
                                                                             | exact controlled_normalizeRat
                                                                             | exact controlled_ratAdd
                                                                             | exact controlled_ratMul
                                                                             | exact controlled_ratDiv
                                                                             | exact controlled_ratLess
                                                                             | exact controlled_ratMinOne
                                                                             | exact controlled_ratSum
                                                                             | exact controlled_ratProduct
                                                                             | apply controlled_mapWith
                                                                             | apply controlled_filterWith
                                                                             | apply controlled_onLeft
                                                                             | apply controlled_onRight
                                                                             | apply controlled_letIn
                                                                             | apply controlled_applyIf
                                                                             | apply controlled_compose
                                                                             | apply controlled_both
                                                                             | apply controlled_branch
                                                                             | apply controlled_compose
                                                                             | apply controlled_both
                                                                             | apply controlled_branch
                                                                             | apply controlled_applyIf
                                                                             | apply controlled_onLeft
                                                                             | apply controlled_onRight
                                                                             | apply controlled_letIn) attr_banksCode
    (fun S T h z hz => ⟨hz.1.trans h,hz.2.1.trans h,hz.2.2.trans h⟩)
  intro n O S z hz y hy
  cases hy
  exact ⟨hz.1,(Nat.le_add_right _ 6).trans hz.2,hz.2⟩

def preambleCode : Expression FrozenData (.prod .word PreparedData) :=
  both (frozenBitCount >>> unary) frozenPrepared
abbrev RawData := DataType.prod .word PreparedData
abbrev AmplifyInput := DataType.prod AlgorithmParams (.list BankData)
def reshapePrepared : Expression RawData AmplifyInput :=
  both (snd >>> fst) (both fst (snd >>> snd) >>> reshapeCode)
def finishCode : Expression AmplifyInput NN :=
  applyIf (fst >>> fst >>> fst >>> natEqZero) amplifiedCode (constant (1,1))
def postambleCode : Expression RawData NN := reshapePrepared >>> finishCode
end Expression
lemma safe_preamble : OracleSafe preambleCode (fun _ O S x =>
    width x≤S ∧ ∀ k,run O frozenBitCount x=some k → k≤S) := by
  unfold preambleCode
  apply oracleSafe_both
  · apply oracleSafe_compose _ unary _ (fun _ _ S k => k≤S)
      (oracleSafe_controlled _ controlled_frozenBitCount _ .input (by intro n O S x hx; exact hx.1))
      (oracleSafe_lift _ _ polySafe_unary)
    intro n O S x hx k hk; exact hx.2 k hk
  · exact oracleSafe_controlled _ controlled_frozenPrepared _ .input (by intro n O S x hx; exact hx.1)
def rawScope : OraclePredicate RawData := fun n O S z =>
  width z≤S ∧ z.2.2.1≤S ∧ z.2.2.2.1+6≤S ∧
    z.2.1.1.1=n ∧ (0<n → algorithmScope n O S z.2.1)
lemma algorithmScope_mono {n : ℕ} {O : IndependenceOracle n} {S T : ℕ} {z : Value AlgorithmParams}
    (h : algorithmScope n O S z) (hst : S≤T) : algorithmScope n O T z := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,hm.mono hst,he⟩
lemma safe_reshapePrepared : OracleSafe reshapePrepared rawScope := by
  unfold reshapePrepared
  apply oracleSafe_both
  · exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _ .input (by intro n O S x hx; exact hx.1)
  · apply oracleSafe_attr _ (fun S (z : Value RawData) => z.2.2.1≤S ∧ z.2.2.2.1+6≤S)
      (fun S T h z hz => ⟨hz.1.trans h,hz.2.trans h⟩) ?_ rawScope .input
      (by intro n O S z hz; exact hz.1) (by intro n O S z hz; exact ⟨hz.2.1,hz.2.2.1⟩)
    apply attrSafe_pull _ reshapeCode _ _ (by repeat first
                                                | assumption
                                                | exact controlled_atomic _ trivial
                                                | exact controlled_wordRange
                                                | exact controlled_boolNot
                                                | exact controlled_boolAnd
                                                | exact controlled_boolOr
                                                | exact controlled_natEqual
                                                | exact controlled_natEqZero
                                                | exact controlled_natSub
                                                | exact controlled_natDiv
                                                | exact controlled_natMod
                                                | exact controlled_natDivRem
                                                | exact controlled_swap
                                                | exact controlled_listLength
                                                | exact controlled_wordLength
                                                | exact controlled_fromList
                                                | exact controlled_listReverse
                                                | exact controlled_listAppend
                                                | exact controlled_productCode
                                                | exact controlled_wordGet
                                                | exact controlled_wordNot
                                                | exact controlled_wordCount
                                                | exact controlled_deficiency
                                                | exact controlled_listAll
                                                | exact controlled_splitAt
                                                | exact controlled_take
                                                | exact controlled_drop
                                                | exact controlled_headD
                                                | exact controlled_getD
                                                | exact controlled_normalizeRat
                                                | exact controlled_ratAdd
                                                | exact controlled_ratMul
                                                | exact controlled_ratDiv
                                                | exact controlled_ratLess
                                                | exact controlled_ratMinOne
                                                | exact controlled_ratSum
                                                | exact controlled_ratProduct
                                                | apply controlled_mapWith
                                                | apply controlled_filterWith
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn
                                                | apply controlled_applyIf
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_compose
                                                | apply controlled_both
                                                | apply controlled_branch
                                                | apply controlled_applyIf
                                                | apply controlled_onLeft
                                                | apply controlled_onRight
                                                | apply controlled_letIn) attr_reshapeCode
      (fun S T h z hz => ⟨hz.1.trans h,hz.2.trans h⟩)
    intro n O S z hz y hy; cases hy; exact hz
def finishScope : OraclePredicate AmplifyInput := fun n O S z =>
  width z≤S ∧ z.1.1.1=n ∧ (0<n → algorithmScope n O S z.1)
lemma safe_finish : OracleSafe finishCode finishScope := by
  unfold finishCode
  apply oracleSafe_applyIf _ _ _ finishScope
  · exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _ .input (by intro n O S z hz; exact hz.1)
  · apply oracleSafe_mono _ safe_amplified
    intro n O S z hz
    have hn : 0<n := by
      have he : decide (z.1.1.1<1)=false := Option.some.inj hz.2
      rw [hz.1.2.1] at he
      have hh : ¬ n<1 := of_decide_eq_false he
      omega
    exact ⟨hz.1.2.2 hn,(width_snd (a:=AlgorithmParams) (b:=.list BankData) z).trans hz.1.1⟩
  · exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) _ .input (by intro n O S z hz; exact hz.1.1)
lemma safe_postamble : OracleSafe postambleCode rawScope := by
  obtain ⟨f,hf⟩ := safe_reshapePrepared
  let g : SizePolynomial := .add f .input
  unfold postambleCode
  apply oracleSafe_compose _ _ rawScope (fun n O S z => finishScope n O (g.eval S) z)
    ⟨f,hf⟩ (oracleSafe_reparam _ _ safe_finish g)
  intro n O S z hz y hy
  have he : z.2.1=y.1 := Option.some.inj (run_both_parts O _ _ z y hy).1
  refine ⟨(safe_output (hf O S z hz) hy).trans (Nat.le_add_right _ _),?_,?_⟩
  · rw [←he]; exact hz.2.2.2.1
  · intro hn
    rw [←he]
    exact algorithmScope_mono (hz.2.2.2.2 hn) (Nat.le_add_left _ _)

def coinPush {k : ℕ} (a : Fin (k+8)) : Block k := fork .coin (push a false) (push a true)
lemma runs_coinPush {k n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (R : Registers k) (a : Fin (k+8)) :
    Runs (coinPush a) O bits R (Function.update R a (bits 0::R a)) 2 0 2 := by
  cases h : bits 0
  · exact fork_run_no .coin _ _ O bits (by simp [Test.result,h])
      (runs_push O (fun i => bits (1+i)) R a false)
  · exact fork_run_yes .coin _ _ O bits (by simp [Test.result,h])
      (runs_push O (fun i => bits (1+i)) R a true)

def sampledWord : ℕ → (ℕ → Bool) → Word
  | 0,_ => []
  | m+1,bits => sampledWord m (fun i => bits (3+i)) ++ [bits 1]
lemma sampledWord_length (m : ℕ) (bits : ℕ → Bool) : (sampledWord m bits).length=m := by
  induction m generalizing bits with
  | zero => rfl
  | succ m ih => simp [sampledWord,ih]
lemma sampledWord_get (m : ℕ) (bits : ℕ → Bool) (i : ℕ) (hi : i < m) :
    (sampledWord m bits)[i]'(by rw [sampledWord_length]; exact hi)=
      bits (3*(m-1-i)+1) := by
  induction m generalizing bits i with
  | zero => omega
  | succ m ih =>
    by_cases him : i < m
    · simp only [sampledWord]
      rw [List.getElem_append_left (by rw [sampledWord_length]; exact him),ih _ _ him]
      congr 1
      omega
    · have he : i=m := by omega
      subst i
      simp [sampledWord,List.getElem_append_right,sampledWord_length]
lemma sampledWord_ofFn (m : ℕ) (bits : ℕ → Bool) :
    sampledWord m bits=List.ofFn (fun i : Fin m => bits (3*(m-1-i.val)+1)) := by
  apply List.ext_getElem
  · simp [sampledWord_length]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    exact sampledWord_get m bits i (by simpa [sampledWord_length] using hi)
lemma runs_coinLoop {k n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (R : Registers k) (a b : Fin (k+8)) (hab : a≠b) (xs : Word) :
    Runs (repeatBlock (coinPush b) a) O bits (Function.update R a xs)
      (Function.update (Function.update R b (sampledWord xs.length bits ++ R b)) a [])
      (3*xs.length+1) 0 (3*xs.length+1) := by
  induction xs generalizing R bits with
  | nil =>
    intro q w
    have h := repeatProgram_empty (coinPush b).code a O R q w bits
    convert h using 1 <;> simp [repeatBlock,sampledWord,state,loopConfig] ; rfl
  | cons x xs ih =>
    have hp := runs_coinPush O (fun i => bits (1+i)) (Function.update R a xs) b
    have hi := ih (fun i => bits (3+i)) (Function.update R b (bits 1::R b))
    have hc : Function.update (Function.update R a xs) b (bits 1::(Function.update R a xs) b)=
        Function.update (Function.update R b (bits 1::R b)) a xs := by
      rw [Function.update_of_ne hab.symm]
      exact Function.update_comm hab ..
    rw [hc] at hp
    have h := runs_repeat_cons (b:=x) hp hi
    convert h using 1 <;> simp only [sampledWord,List.length_cons]
    · simp only [Function.update_self,List.append_assoc,List.singleton_append]
      rw [Function.update_idem]
    · omega
    · omega

lemma runs_pack_any {k n : ℕ} (a d : Fin (k+8)) (had : a≠d)
    (O : IndependenceOracle n) (R : Registers k) (bits : ℕ → Bool) :
    Runs (pack a d) O bits R
      (Function.update (Function.update R a []) d (pair (R a) (R d)))
      (3*(R a).length+2) 0 (3*(R a).length+2) := by
  have h := runs_pack a d had O R (R a) (R d) bits
  have he : pairRegisters R a d (R a) (R d)=R := by
    simp [pairRegisters]
  rw [he] at h
  exact h
lemma runs_move_any {k n : ℕ} (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Registers k) (hb : R b=[]) (hd : R d=[])
    (bits : ℕ → Bool) :
    Runs (move a b d) O bits R (Function.update (Function.update R a []) d (R a))
      (4*(R a).length+2) 0 (4*(R a).length+2) := by
  have h := runs_move a b d hab had hbd O R (R a) [] bits
  have he : tripleRegisters R a b d (R a) [] []=R := by
    unfold tripleRegisters pairRegisters
    rw [Function.update_eq_self]
    have h1 : Function.update R b []=R := by rw [←hb, Function.update_eq_self]
    rw [h1]
    rw [←hd,Function.update_eq_self]
  rw [he] at h
  simp only [List.append_nil] at h
  convert h using 1
  simp only [tripleRegisters, pairRegisters]
  rw [Function.update_comm hab,show Function.update R b []=R by rw [←hb,Function.update_eq_self]]
def sixRegs (a b c d e f : Word) : Registers 1 := fun i =>
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => []
def inputPack : Block 1 :=
  seq (pack 4 5) (seq (pack 2 3) (seq (pack 3 5) (seq (pack 0 1)
    (seq (pack 1 5) (move 5 2 0)))))
def inputTime (a b c d e f : Word) : ℕ :=
  (3*e.length+2)+((3*c.length+2)+((3*(pair c d).length+2)+((3*a.length+2)+
    ((3*(pair a b).length+2)+(4*(pair (pair a b) (pair (pair c d) (pair e f))).length+2)))))
lemma runs_inputPack {n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (a b c d e f : Word) :
    Runs inputPack O bits (sixRegs a b c d e f)
      (regs (pair (pair a b) (pair (pair c d) (pair e f))) [] [] [])
      (inputTime a b c d e f) 0 (inputTime a b c d e f) := by
  have h1 (bits) : Runs (pack 4 5) O bits (sixRegs a b c d e f)
      (sixRegs a b c d [] (pair e f)) (3*e.length+2) 0 (3*e.length+2) := by
    convert runs_pack_any (k:=1) 4 5 (by decide) O (sixRegs a b c d e f) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs])
  have h2 (bits) : Runs (pack 2 3) O bits (sixRegs a b c d [] (pair e f))
      (sixRegs a b [] (pair c d) [] (pair e f)) (3*c.length+2) 0 (3*c.length+2) := by
    convert runs_pack_any (k:=1) 2 3 (by decide) O (sixRegs a b c d [] (pair e f)) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs])
  have h3 (bits) : Runs (pack 3 5) O bits (sixRegs a b [] (pair c d) [] (pair e f))
      (sixRegs a b [] [] [] (pair (pair c d) (pair e f)))
      (3*(pair c d).length+2) 0 (3*(pair c d).length+2) := by
    convert runs_pack_any (k:=1) 3 5 (by decide) O (sixRegs a b [] (pair c d) [] (pair e f)) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs])
  have h4 (bits) : Runs (pack 0 1) O bits (sixRegs a b [] [] [] (pair (pair c d) (pair e f)))
      (sixRegs [] (pair a b) [] [] [] (pair (pair c d) (pair e f)))
      (3*a.length+2) 0 (3*a.length+2) := by
    convert runs_pack_any (k:=1) 0 1 (by decide) O (sixRegs a b [] [] [] (pair (pair c d) (pair e f))) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs])
  have h5 (bits) : Runs (pack 1 5) O bits (sixRegs [] (pair a b) [] [] [] (pair (pair c d) (pair e f)))
      (sixRegs [] [] [] [] [] (pair (pair a b) (pair (pair c d) (pair e f))))
      (3*(pair a b).length+2) 0 (3*(pair a b).length+2) := by
    convert runs_pack_any (k:=1) 1 5 (by decide) O (sixRegs [] (pair a b) [] [] [] (pair (pair c d) (pair e f))) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs])
  have h6 (bits) : Runs (move 5 2 0) O bits
      (sixRegs [] [] [] [] [] (pair (pair a b) (pair (pair c d) (pair e f))))
      (regs (pair (pair a b) (pair (pair c d) (pair e f))) [] [] [])
      (4*(pair (pair a b) (pair (pair c d) (pair e f))).length+2) 0
      (4*(pair (pair a b) (pair (pair c d) (pair e f))).length+2) := by
    convert runs_move_any (k:=1) 5 2 0 (by decide) (by decide) (by decide) O
      (sixRegs [] [] [] [] [] (pair (pair a b) (pair (pair c d) (pair e f)))) rfl rfl bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [sixRegs,regs])
  exact runs_seq O bits (h1 _) (runs_seq O _ (h2 _) (runs_seq O _ (h3 _)
    (runs_seq O _ (h4 _) (runs_seq O _ (h5 _) (h6 _)))))
lemma inputTime_bound (a b c d e f : Word) :
    inputTime a b c d e f≤100*(6+a.length+b.length+c.length+d.length+e.length+f.length) := by
  simp only [inputTime,pair_length]
  omega
lemma frozen_width (n r : ℕ) (ε δ : ℚ) :
    width (frozenValue n r ε δ)≤4*inputLength n r ε δ := by
  simp only [width,frozenValue,encode,pair_length]
  unfold inputLength
  omega
lemma initialConfig_state (s n r : ℕ) (ε δ : ℚ) :
    initialConfig 1 s n r ε δ=state (sixRegs n.bits r.bits ε.num.natAbs.bits ε.den.bits
      δ.num.natAbs.bits δ.den.bits) 0 0 0 := rfl

open Expression
def preparedValue (n r : ℕ) (ε δ : ℚ) : Value PreparedData :=
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  (params n r N L,(repetitionCount δ,(algorithmDrawBound n N L,drawWordBound n N L)))
def rawValue (n r : ℕ) (ε δ : ℚ) (w : BitWord (fairBitCount n ε δ)) : Value RawData :=
  (List.ofFn w,preparedValue n r ε δ)

open Expression
namespace SizePolynomial
def pow (p : SizePolynomial) : ℕ → SizePolynomial
  | 0 => .constant 1
  | k+1 => .mul (pow p k) p
lemma eval_pow (p : SizePolynomial) (k x : ℕ) : (p.pow k).eval x=(p.eval x)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow,eval,ih,pow_succ]
end SizePolynomial

def masterParameter (n r : ℕ) (ε δ : ℚ) : ℕ :=
  1+n+inputLength n r ε δ+⌈ε⁻¹⌉₊+Nat.clog 2 ⌈δ⁻¹⌉₊
def atomPoly : SizePolynomial := .mul (.constant (10^22)) (.pow (.add .input (.constant 1)) 24)
def tauPoly : SizePolynomial :=
  .mul (.mul (.constant 20) (atomPoly.pow 4))
    (.add (.mul atomPoly (.add atomPoly (.constant 1))) (.constant 2))
def capPoly : SizePolynomial :=
  .mul (.mul (.mul (.constant 2000) ((SizePolynomial.add atomPoly (.constant 1)).pow 2)) (atomPoly.pow 2)) tauPoly
def fairPoly : SizePolynomial := .mul (.constant (10^66)) ((SizePolynomial.add .input (.constant 1)).pow 73)
def sourceEnvelope : SizePolynomial :=
  .add (.add (.add (.add atomPoly tauPoly) capPoly) fairPoly) (.constant 6)
def scopeEnvelope : SizePolynomial := .mul (.constant 100) (.add sourceEnvelope (.constant 1))
lemma master_pos (n r : ℕ) (ε δ : ℚ) : 0 < masterParameter n r ε δ := by
  unfold masterParameter; omega
lemma rank_le_ground {n r : ℕ} (M : Matroid (Fin n)) (hr : M.eRank=(r:ℕ∞)) : r ≤ n := by
  have h := M.eRank_le_encard_ground
  rw [hr] at h
  have hg : M.E.encard ≤ n := (Set.encard_mono (Set.subset_univ _)).trans_eq (by simp)
  exact_mod_cast h.trans hg
lemma master_fields (n r : ℕ) (ε δ : ℚ) :
    n ≤ masterParameter n r ε δ ∧ inputLength n r ε δ ≤ masterParameter n r ε δ ∧
    ε.den.bits.length ≤ masterParameter n r ε δ ∧ δ.den.bits.length ≤ masterParameter n r ε δ ∧
    ⌈ε⁻¹⌉₊ ≤ masterParameter n r ε δ ∧ bitResourceParameter n ε δ ≤ masterParameter n r ε δ := by
  unfold masterParameter bitResourceParameter inputLength
  omega
lemma atom_ge (T : ℕ) : T ≤ atomPoly.eval T ∧ 1 ≤ atomPoly.eval T := by
  simp only [atomPoly,SizePolynomial.eval,SizePolynomial.eval_pow]
  have h : T+1 ≤ (T+1)^24 := Nat.le_self_pow (by decide) _
  constructor <;> omega
lemma recipe_atom_bounds (n r : ℕ) (ε δ : ℚ) :
    let T := masterParameter n r ε δ
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    n ≤ atomPoly.eval T ∧ L ≤ atomPoly.eval T ∧ N ≤ atomPoly.eval T ∧
      drawWordBound n N L ≤ atomPoly.eval T ∧ algorithmDrawBound n N L ≤ atomPoly.eval T ∧
      repetitionCount δ ≤ atomPoly.eval T := by
  let T := masterParameter n r ε δ
  have hf := master_fields n r ε δ
  have hh := polynomial_recipe_bounds n ε.den.bits.length δ.den.bits.length ⌈ε⁻¹⌉₊ T
    (master_pos n r ε δ) hf.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
  have hp (k : ℕ) (hk : k ≤ 24) : T^k ≤ (T+1)^24 :=
    (Nat.pow_le_pow_left (by omega : T ≤ T+1) k).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ T+1) hk)
  have h1 := hp 1 (by omega)
  simp only [pow_one] at h1
  refine ⟨hf.1.trans (atom_ge T).1,?_,?_,?_,?_,?_⟩
  all_goals simp only [atomPoly,SizePolynomial.eval_pow,SizePolynomial.eval]
  all_goals dsimp only [T] at h1 hp hh
  · exact hh.1.trans (by have h := hp 2 (by omega); omega)
  · exact hh.2.1.trans (by have h := hp 22 (by omega); omega)
  · exact hh.2.2.1.trans (by have h := hp 24 (by omega); omega)
  · exact hh.2.2.2.1.trans (by have h := hp 24 (by omega); omega)
  · exact hh.2.2.2.2.trans (by omega)
lemma envelope_parameters (n r : ℕ) (ε δ : ℚ) (hr : r ≤ n) :
    let T := masterParameter n r ε δ
    let S := sourceEnvelope.eval T
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    n ≤ S ∧ r ≤ S ∧ N ≤ S ∧ L ≤ S ∧ restartCap n L ≤ S ∧ 20*n^4*(n*(L+1)+2) ≤ S ∧
      repetitionCount δ ≤ S ∧ algorithmDrawBound n N L+6 ≤ S ∧ drawWordBound n N L ≤ S ∧
      fairBitCount n ε δ ≤ S ∧ inputLength n r ε δ ≤ S := by
  let T := masterParameter n r ε δ
  let A := atomPoly.eval T
  let L := annealLength n (accuracyExponent ε)
  have hh := recipe_atom_bounds n r ε δ
  have ht : 20*n^4*(n*(L+1)+2) ≤ tauPoly.eval T := by
    simp only [tauPoly,SizePolynomial.eval,SizePolynomial.eval_pow]
    gcongr
    · exact hh.1
    · exact hh.1
    · exact hh.2.1
  have hc : restartCap n L ≤ capPoly.eval T := by
    unfold restartCap
    simp only [capPoly,SizePolynomial.eval,SizePolynomial.eval_pow]
    gcongr <;> first | exact hh.2.1 | exact hh.1
  have hb : fairBitCount n ε δ ≤ fairPoly.eval T := by
    apply (fairBitCount_polynomial n ε δ).trans
    simp only [fairPoly,SizePolynomial.eval,SizePolynomial.eval_pow]
    gcongr
    have hf := (master_fields n r ε δ).2.2.2.2.2
    omega
  have hi : inputLength n r ε δ ≤ atomPoly.eval T :=
    (master_fields n r ε δ).2.1.trans (atom_ge T).1
  dsimp only [sourceEnvelope,SizePolynomial.eval]
  dsimp only at hh
  dsimp only [T,L] at ht hc hb hi
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

open Expression Effect
lemma width_six (a b c d e f : ℕ) :
    width (a:=FrozenData) ((a,b),((c,d),(e,f)))=
      4*a.bits.length+2*b.bits.length+4*c.bits.length+2*d.bits.length+
        2*e.bits.length+f.bits.length+7 := by
  rw [width_pair (a:=NN) (b:=.prod NN NN),width_pair (a:=NN) (b:=NN)]
  simp only [width_pair (a:=.nat) (b:=.nat),width_nat]
  omega
lemma width_frozen (n r : ℕ) (ε δ : ℚ) :
    width (frozenValue n r ε δ)≤4*inputLength n r ε δ := by
  rw [frozenValue,width_six]
  unfold inputLength
  omega
lemma width_prepared_bound (n r : ℕ) (ε δ : ℚ) (hr : r≤n) :
    width (preparedValue n r ε δ)≤35*sourceEnvelope.eval (masterParameter n r ε δ)+17 := by
  have hh := envelope_parameters n r ε δ hr
  dsimp only at hh
  have hn := (bits_length_le_value n).trans hh.1
  have hr := (bits_length_le_value r).trans hh.2.1
  have hN := (bits_length_le_value _).trans hh.2.2.1
  have hL := (bits_length_le_value _).trans hh.2.2.2.1
  have hc := (bits_length_le_value _).trans hh.2.2.2.2.1
  have ht := (bits_length_le_value _).trans hh.2.2.2.2.2.1
  have hR := (bits_length_le_value _).trans hh.2.2.2.2.2.2.1
  have hM := (bits_length_le_value _).trans (show algorithmDrawBound n
    (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε))≤
    sourceEnvelope.eval (masterParameter n r ε δ) from by omega)
  have hH := (bits_length_le_value _).trans hh.2.2.2.2.2.2.2.2.1
  rw [preparedValue,width_pair (a:=AlgorithmParams) (b:=BankShape),params,width_six,
    width_pair (a:=.nat) (b:=NN),width_pair (a:=.nat) (b:=.nat)]
  simp only [width_nat]
  omega
lemma scopeEnvelope_ge (T : ℕ) : sourceEnvelope.eval T≤ scopeEnvelope.eval T := by
  simp only [scopeEnvelope,SizePolynomial.eval]
  omega
lemma rawValue_scope {n : ℕ} (r : ℕ) (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (ε δ : ℚ) (w : BitWord (fairBitCount n ε δ)) :
    rawScope n O (scopeEnvelope.eval (masterParameter n r ε δ)) (rawValue n r ε δ w) := by
  have hr := rank_le_ground M₁ hr₁
  have hs := scopeEnvelope_ge (masterParameter n r ε δ)
  have hh := envelope_parameters n r ε δ hr
  dsimp only at hh
  have hw := width_prepared_bound n r ε δ hr
  refine ⟨?_,hh.2.2.2.2.2.2.1.trans hs,hh.2.2.2.2.2.2.2.1.trans hs,rfl,?_⟩
  · rw [rawValue,width_pair (a:=.word) (b:=PreparedData),width_word,List.length_ofFn]
    simp only [scopeEnvelope,SizePolynomial.eval]
    omega
  · intro hn
    let m : SamplerModel n O := ⟨M₁,M₂,hO,hE₁,hE₂,hn,r,
      sampleCount n (annealLength n (accuracyExponent ε)) ε,annealLength n (accuracyExponent ε)⟩
    refine ⟨m,?_,rfl⟩
    exact ⟨hh.1.trans hs,hh.2.1.trans hs,hh.2.2.1.trans hs,hh.2.2.2.1.trans hs,
      hh.2.2.2.2.1.trans hs,hh.2.2.2.2.2.1.trans hs⟩
lemma frozen_preamble_scope {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ)
    (hr : r≤n) (hε : 0<ε) :
    width (frozenValue n r ε δ)≤ scopeEnvelope.eval (masterParameter n r ε δ) ∧
      ∀ k,run O frozenBitCount (frozenValue n r ε δ)=some k →
        k≤ scopeEnvelope.eval (masterParameter n r ε δ) := by
  have hh := envelope_parameters n r ε δ hr
  dsimp only at hh
  constructor
  · have hw := width_frozen n r ε δ
    simp only [scopeEnvelope,SizePolynomial.eval]
    omega
  · intro k hk
    rw [run_frozenBitCount O r ε δ hε,Option.some.injEq] at hk
    rw [←hk]
    exact hh.2.2.2.2.2.2.2.2.2.1.trans (scopeEnvelope_ge _)

open Expression
lemma compile_safe_bound {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression a b) (S : ℕ) (x : Value a) (y : Value b)
    (hs : Safe O S p x) (hr : run O p x=some y) :
    Bounded (compile p) O (encode x) (encode y)
      (chargeCoefficient p*(S+n+1)^chargeDegree p) := by
  rw [←evaluate_forget] at hr
  cases he : evaluate O p x with
  | none => simp [he] at hr
  | some v =>
    rcases v with ⟨y',c⟩
    simp only [he,Option.map_some,Option.some.injEq] at hr
    subst y'
    exact bounded_mono (compile_correct O p x y c he) (evaluate_polynomial O p S x y c hs he)

def compiledMajorant {a b : DataType} (p : Expression a b) (f : SizePolynomial) : SizePolynomial :=
  .mul (.constant (chargeCoefficient p)) ((SizePolynomial.add
    (.add f .input) (.constant 1)).pow (chargeDegree p))
lemma compile_majorant {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression a b) (f : SizePolynomial) (T : ℕ) (hn : n≤T)
    (x : Value a) (y : Value b) (hs : Safe O (f.eval T) p x) (hr : run O p x=some y) :
    Bounded (compile p) O (encode x) (encode y) ((compiledMajorant p f).eval T) := by
  apply bounded_mono (compile_safe_bound O p (f.eval T) x y hs hr)
  simp only [compiledMajorant,SizePolynomial.eval,SizePolynomial.eval_pow]
  gcongr

lemma frozen_uniform_safe : ∃ fp fq : SizePolynomial,
    ∀ (n r : ℕ) (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n) (ε δ : ℚ),
      ExactOracles M₁ M₂ O → M₁.E=Set.univ → M₂.E=Set.univ → M₁.eRank=(r:ℕ∞) → 0<ε →
      Safe O (fp.eval (masterParameter n r ε δ)) preambleCode (frozenValue n r ε δ) ∧
      ∀ w : BitWord (fairBitCount n ε δ),
        Safe O (fq.eval (masterParameter n r ε δ)) postambleCode (rawValue n r ε δ w) := by
  obtain ⟨fp,hp⟩ := safe_preamble
  obtain ⟨fq,hq⟩ := safe_postamble
  refine ⟨fp.subst scopeEnvelope,fq.subst scopeEnvelope,?_⟩
  intro n r M₁ M₂ O ε δ hO hE₁ hE₂ hr hε
  simp only [SizePolynomial.eval_subst]
  refine ⟨hp O _ _ (frozen_preamble_scope O r ε δ (rank_le_ground M₁ hr) hε),?_⟩
  intro w
  exact hq O _ _ (rawValue_scope r M₁ M₂ O hO hE₁ hE₂ hr ε δ w)
lemma SizePolynomial.monomial_bound (p : SizePolynomial) (T : ℕ) (hT : 0<T) :
    p.eval T ≤ (p.coefficient*2^p.degree+1)*T^p.degree := by
  have h : T+1≤2*T := by omega
  calc
    p.eval T ≤ p.coefficient*(T+1)^p.degree := p.bound T
    _ ≤ p.coefficient*(2*T)^p.degree := by gcongr
    _ ≤ (p.coefficient*2^p.degree+1)*T^p.degree := by
      rw [mul_pow,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

def outRegs (a b : Word) : Registers 1 := fun i => if i=6 then a else if i=7 then b else []
def outputPack : Block 1 := seq (unpack 0 6) (move 0 1 7)
def outputTime (a b : Word) : ℕ := (3*a.length+1)+(4*b.length+2)
lemma runs_outputPack {n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool) (a b : Word) :
    Runs outputPack O bits (regs (pair a b) [] [] []) (outRegs a b)
      (outputTime a b) 0 (outputTime a b) := by
  let mid : Registers 1 := fun i => if i=0 then b else if i=6 then a else []
  have h1 (bits) : Runs (unpack 0 6) O bits (regs (pair a b) [] [] []) mid
      (3*a.length+1) 0 (3*a.length+1) := by
    convert runs_unpack_packed (k:=1) 0 6 (by decide) O (fun _ => []) a b bits using 1 <;>
      funext i <;> fin_cases i <;> simp [pairRegisters,regs,mid,pair]
  have h2 (bits) : Runs (move 0 1 7) O bits mid (outRegs a b)
      (4*b.length+2) 0 (4*b.length+2) := by
    convert runs_move_any (k:=1) 0 1 7 (by decide) (by decide) (by decide) O mid
      (by simp [mid]) (by simp [mid]) bits using 1
    all_goals first | rfl | (funext i; fin_cases i <;> simp [mid,outRegs])
  exact runs_seq O bits (h1 _) (h2 _)
lemma outputTime_bound (a b : Word) : outputTime a b≤4*(a.length+b.length)+3 := by
  unfold outputTime
  omega
lemma runs_coinLoop_regs {n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (x counter : Word) :
    Runs (repeatBlock (coinPush 2) 1) O bits (regs x counter [] [])
      (regs x [] (sampledWord counter.length bits) [])
      (3*counter.length+1) 0 (3*counter.length+1) := by
  have h := runs_coinLoop O bits (regs x [] [] []) 1 2 (by decide) counter
  simpa only [update_regs_one,update_regs_two,regs_two,List.append_nil] using h
lemma runs_randomPack {n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool) (p w : Word) :
    Runs (pack 2 0) O bits (regs p [] w []) (regs (pair w p) [] [] [])
      (3*w.length+2) 0 (3*w.length+2) := by
  simpa only [update_regs_zero,update_regs_two,regs_two,regs_zero] using
    runs_pack_any (k:=1) 2 0 (by decide) O (regs p [] w []) bits

def pipeline (pre post : Block 1) : Block 1 :=
  seq inputPack (seq pre (seq (unpack 0 1) (seq (repeatBlock (coinPush 2) 1)
    (seq (pack 2 0) (seq post outputPack)))))
def pipelineTime (i pre f post a b : ℕ) : ℕ :=
  i+(pre+((3*f+1)+((3*f+1)+((3*f+2)+(post+((3*a+1)+(4*b+2)))))))
lemma runs_pipeline {n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (a b c d e f : Word) (pre post : Block 1) (counter params x y : Word)
    (tp qp wp tq qq wq : ℕ)
    (hp : Computes pre O (pair (pair a b) (pair (pair c d) (pair e f)))
      (pair counter params) tp qp wp)
    (hq : Computes post O
      (pair (sampledWord counter.length (fun j => bits (inputTime a b c d e f+tp+(3*counter.length+1)+j))) params)
        (pair x y) tq qq wq) :
    Runs (pipeline pre post) O bits (sixRegs a b c d e f) (outRegs x y)
      (pipelineTime (inputTime a b c d e f) tp counter.length tq x.length y.length)
      (qp+qq)
      (pipelineTime (inputTime a b c d e f) wp counter.length wq x.length y.length) := by
  have h0 := runs_inputPack O bits a b c d e f
  have h1 := hp [] (fun j => bits (inputTime a b c d e f+j))
  have h2 := split_pair O counter params [] [] (fun j => bits (inputTime a b c d e f+(tp+j)))
  simp only [List.append_nil] at h2
  let bs := fun j => bits (inputTime a b c d e f+(tp+((3*counter.length+1)+j)))
  have h3 := runs_coinLoop_regs O bs params counter
  have h4 := runs_randomPack O (fun j => bs (3*counter.length+1+j)) params (sampledWord counter.length bs)
  have h5 := hq [] (fun j => bs (3*counter.length+1+(3*(sampledWord counter.length bs).length+2+j)))
  have he : (fun j => bits (inputTime a b c d e f+tp+(3*counter.length+1)+j))=bs := by
    funext j; dsimp [bs]; congr 1; omega
  rw [he] at h5
  have h6 := runs_outputPack O
    (fun j => bs (3*counter.length+1+(3*(sampledWord counter.length bs).length+2+(tq+j)))) x y
  have h := runs_seq O bits h0 (runs_seq O _ h1 (runs_seq O _ h2
    (runs_seq O _ h3 (runs_seq O _ h4 (runs_seq O _ h5 h6)))))
  simpa only [pipeline,pipelineTime,outputTime,sampledWord_length,Nat.zero_add,Nat.add_zero] using h

def physicalWord (start m : ℕ) (bits : ℕ → Bool) : BitWord m :=
  fun i => bits (start+3*(m-1-i.val)+1)
lemma sampledWord_physical (start m : ℕ) (bits : ℕ → Bool) :
    sampledWord m (fun j => bits (start+j))=List.ofFn (physicalWord start m bits) := by
  rw [sampledWord_ofFn]
  apply congrArg List.ofFn
  funext i
  unfold physicalWord
  congr 1
def physicalPosition (start m B : ℕ) (h : start+3*m+1≤B) (i : Fin m) : Fin B :=
  ⟨start+3*(m-1-i.val)+1,by have hi := i.isLt; omega⟩
lemma physicalPosition_injective (start m B : ℕ) (h : start+3*m+1≤B) :
    Function.Injective (physicalPosition start m B h) := by
  intro i j he
  have hh := congrArg Fin.val he
  dsimp only [physicalPosition] at hh
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega
lemma physicalWord_finite (start m B : ℕ) (h : start+3*m+1≤B) (w : BitWord B) :
    physicalWord start m (finiteBits w)=fun i => w (physicalPosition start m B h i) := by
  funext i
  unfold physicalWord finiteBits physicalPosition
  simp only [dif_pos (show start+3*(m-1-i.val)+1<B by have hi := i.isLt; omega)]
lemma physicalWord_law (start m B : ℕ) (h : start+3*m+1≤B) (φ : BitWord m → ℝ) :
    uniformAverage (fun w : BitWord B => φ (physicalWord start m (finiteBits w)))=uniformAverage φ := by
  simp_rw [physicalWord_finite start m B h]
  exact uniformAverage_bitEmbedding m B _ (physicalPosition_injective start m B h) φ

def terminalState (p : Block 1) (x y : Word) (q w : ℕ) : MachineConfig 1 p.size :=
  ⟨outRegs x y,lastLabel p.size,some ((binaryValue x:ℚ)/(binaryValue y:ℚ)),q,w+x.length+y.length+1⟩
lemma runs_terminal {n : ℕ} (p : Block 1) (O : IndependenceOracle n) (bits : ℕ → Bool)
    (R : Registers 1) (x y : Word) (t q w : ℕ) (h : Runs p O bits R (outRegs x y) t q w) :
    execution p.code O (state R 0 0 0) bits (t+1)=terminalState p x y q w := by
  rw [execution,h 0 0]
  simp only [Nat.zero_add]
  unfold machineStep state
  simp only [Option.isSome_none,Bool.false_eq_true,ite_false,p.exit_halt]
  simp only [outRegs,]
  rfl
lemma input_state (s n r : ℕ) (ε δ : ℚ) :
    initialConfig 1 s n r ε δ=state
      (sixRegs n.bits r.bits ε.num.natAbs.bits ε.den.bits δ.num.natAbs.bits δ.den.bits) 0 0 0 := rfl
lemma terminal_rational (p : Block 1) (z : ℚ) (hz : 0≤z) (q w : ℕ) :
    (terminalState p (rationalPair z).1.bits (rationalPair z).2.bits q w).output=some z := by
  change some ((binaryValue (rationalPair z).1.bits:ℚ)/(binaryValue (rationalPair z).2.bits:ℚ))=some z
  rw [binaryValue_bits,binaryValue_bits,rationalPair_value hz]

def pipelineBudget (i F cp cq W : ℕ) : ℕ := i+cp+9*F+cq+5*W+10
lemma pipeline_budget (i F cp cq W tp qp wp tq qq wq a b : ℕ)
    (htp : tp≤cp) (hqp : qp≤cp) (hwp : wp≤cp)
    (htq : tq≤cq) (hqq : qq≤cq) (hwq : wq≤cq) (ho : 2*a+1+b≤W) :
    pipelineTime i tp F tq a b+1≤pipelineBudget i F cp cq W ∧
    qp+qq≤pipelineBudget i F cp cq W ∧
    pipelineTime i wp F wq a b+a+b+1≤pipelineBudget i F cp cq W ∧
    i+tp+(3*F+1)+3*F+1≤pipelineBudget i F cp cq W := by
  unfold pipelineTime pipelineBudget
  omega

lemma pipeline_budgeted {n : ℕ} (O : IndependenceOracle n)
    (a b c d e f : Word) (pre post : Block 1) (counter params : Word)
    (cp cq W B : ℕ)
    (hp : Bounded pre O (pair (pair a b) (pair (pair c d) (pair e f)))
      (pair counter params) cp)
    (v : BitWord counter.length → ℚ) (hv : ∀ w,0≤v w)
    (hq : ∀ w,Bounded post O (pair (List.ofFn w) params)
      (pair (rationalPair (v w)).1.bits (rationalPair (v w)).2.bits) cq ∧
      2*(rationalPair (v w)).1.bits.length+1+(rationalPair (v w)).2.bits.length≤W)
    (hB : pipelineBudget (inputTime a b c d e f) counter.length cp cq W≤B) :
    ∃ start,start+3*counter.length+1≤B ∧ ∀ bits : ℕ → Bool,
      let out := execution (pipeline pre post).code O (state (sixRegs a b c d e f) 0 0 0) bits B
      out.output=some (v (physicalWord start counter.length bits)) ∧
        out.oracleCalls≤B ∧ out.bitOperations≤B := by
  obtain ⟨tp,qp,wp,htp,hqp,hwp,hp⟩ := hp
  let start := inputTime a b c d e f+tp+(3*counter.length+1)
  have hs : start+3*counter.length+1≤B := by
    apply le_trans _ hB
    unfold start pipelineBudget
    omega
  refine ⟨start,hs,?_⟩
  intro bits
  let w := physicalWord start counter.length bits
  obtain ⟨⟨tq,qq,wq,htq,hqq,hwq,hq⟩,ho⟩ := hq w
  have hr := runs_pipeline O bits a b c d e f pre post counter params
    (rationalPair (v w)).1.bits (rationalPair (v w)).2.bits tp qp wp tq qq wq hp
    (by rw [sampledWord_physical]; exact hq)
  have hb := pipeline_budget (inputTime a b c d e f) counter.length cp cq W
    tp qp wp tq qq wq (rationalPair (v w)).1.bits.length (rationalPair (v w)).2.bits.length
    htp hqp hwp htq hqq hwq ho
  have ht := runs_terminal (pipeline pre post) O bits _ _ _ _ _ _ hr
  have hout := terminal_rational (pipeline pre post) (v w) (hv w) (qp+qq)
    (pipelineTime (inputTime a b c d e f) wp counter.length wq
      (rationalPair (v w)).1.bits.length (rationalPair (v w)).2.bits.length)
  have hsome : (execution (pipeline pre post).code O (state (sixRegs a b c d e f) 0 0 0) bits
      (pipelineTime (inputTime a b c d e f) tp counter.length tq
        (rationalPair (v w)).1.bits.length (rationalPair (v w)).2.bits.length+1)).output.isSome := by
    rw [ht,hout]; rfl
  have he := execution_extend_output (pipeline pre post).code O (state (sixRegs a b c d e f) 0 0 0)
    bits _ B (hb.1.trans hB) hsome
  dsimp only
  rw [he,ht]
  exact ⟨hout,hb.2.1.trans hB,hb.2.2.1.trans hB⟩

lemma pipeline_budgeted_length {n : ℕ} (O : IndependenceOracle n)
    (a b c d e f : Word) (pre post : Block 1) (counter params : Word)
    (F cp cq W B : ℕ) (hF : counter.length=F)
    (hp : Bounded pre O (pair (pair a b) (pair (pair c d) (pair e f)))
      (pair counter params) cp)
    (v : BitWord F → ℚ) (hv : ∀ w,0≤v w)
    (hq : ∀ w,Bounded post O (pair (List.ofFn w) params)
      (pair (rationalPair (v w)).1.bits (rationalPair (v w)).2.bits) cq ∧
      2*(rationalPair (v w)).1.bits.length+1+(rationalPair (v w)).2.bits.length≤W)
    (hB : pipelineBudget (inputTime a b c d e f) F cp cq W≤B) :
    ∃ start,start+3*F+1≤B ∧ ∀ bits : ℕ → Bool,
      let out := execution (pipeline pre post).code O (state (sixRegs a b c d e f) 0 0 0) bits B
      out.output=some (v (physicalWord start F bits)) ∧
        out.oracleCalls≤B ∧ out.bitOperations≤B := by
  subst F
  exact pipeline_budgeted O a b c d e f pre post counter params cp cq W B hp v hv hq hB

open Expression

def totalResourcePoly (fp fq : SizePolynomial) : SizePolynomial :=
  .mul (.constant 200) (.add (.add (.add sourceEnvelope (compiledMajorant preambleCode fp))
    (compiledMajorant postambleCode fq)) (.add fq (.constant 1)))
lemma totalResourcePoly_budget (fp fq : SizePolynomial) (n r : ℕ) (ε δ : ℚ) (hr : r≤n) :
    pipelineBudget
      (inputTime n.bits r.bits ε.num.natAbs.bits ε.den.bits δ.num.natAbs.bits δ.den.bits)
      (fairBitCount n ε δ) ((compiledMajorant preambleCode fp).eval (masterParameter n r ε δ))
      ((compiledMajorant postambleCode fq).eval (masterParameter n r ε δ))
      (fq.eval (masterParameter n r ε δ)) ≤
      (totalResourcePoly fp fq).eval (masterParameter n r ε δ) := by
  have hi := inputTime_bound n.bits r.bits ε.num.natAbs.bits ε.den.bits δ.num.natAbs.bits δ.den.bits
  change _ ≤ 100*inputLength n r ε δ at hi
  have ha := envelope_parameters n r ε δ hr
  have hF := ha.2.2.2.2.2.2.2.2.2.1
  have hI := ha.2.2.2.2.2.2.2.2.2.2
  simp only [pipelineBudget,totalResourcePoly,SizePolynomial.eval]
  omega

def fprasBlock : Block 1 := pipeline (compile preambleCode) (compile postambleCode)

open Expression Effect
open scoped Classical
noncomputable def treeBankOutput (t : DrawTree (Option ℚ)) (bank : Bank) : ℚ :=
  (bankEval t bank).1.join.getD 0
noncomputable def treeBanksOutput (t : DrawTree (Option ℚ)) (banks : List Bank) : ℚ :=
  rationalMedian (banks.map (treeBankOutput t))
lemma treeBankOutput_all (t : DrawTree (Option ℚ)) (Z : ℕ)
    (ht : DrawTree.All (fun a : Option ℚ => ∀ z,a=some z → 0≤z ∧ (Z=0 → z=0)) t)
    (bank : Bank) : 0≤treeBankOutput t bank ∧ (Z=0 → treeBankOutput t bank=0) := by
  unfold treeBankOutput
  cases h : (bankEval t bank).1 with
  | none => simp
  | some a =>
    cases a with
    | none => simp
    | some z =>
      simpa only [Option.join_some,Option.getD_some] using bankEval_all t _ ht bank (some z) h z rfl
lemma treeBanksOutput_all (t : DrawTree (Option ℚ)) (Z : ℕ)
    (ht : DrawTree.All (fun a : Option ℚ => ∀ z,a=some z → 0≤z ∧ (Z=0 → z=0)) t)
    (banks : List Bank) : 0≤treeBanksOutput t banks ∧ (Z=0 → treeBanksOutput t banks=0) := by
  constructor
  · apply rationalMedian_all (fun z => 0≤z) _ (by norm_num)
    intro z hz
    obtain ⟨bank,hbank,rfl⟩ := List.mem_map.mp hz
    exact (treeBankOutput_all t Z ht bank).1
  · intro hZ
    apply rationalMedian_all (fun z => z=0) _ rfl
    intro z hz
    obtain ⟨bank,hbank,rfl⟩ := List.mem_map.mp hz
    exact (treeBankOutput_all t Z ht bank).2 hZ
lemma reindexed_bank_law {t u : DrawTree (Option ℚ)} (h : DrawTree.Reindexed t u)
    (H D M : ℕ) (ht : DrawTree.Fits H M t) (φ : ℚ → ℝ) :
    uniformAverage (fun bits : Fin M → Fin D → BitWord H => φ (treeBankOutput u (bankEncode bits)))=
      uniformAverage (fun bits : Fin M → Fin D → BitWord H => φ ((DrawTree.run H D M t bits).join.getD 0)) := by
  unfold treeBankOutput
  simp only [bankEval_run H D M u (h.fits H M ht)]
  exact (h.run_observable H D M ht (fun a : Option (Option ℚ) => φ (a.join.getD 0))).symm
lemma reindexed_banks_law {t u : DrawTree (Option ℚ)} (h : DrawTree.Reindexed t u)
    (H D M R : ℕ) (ht : DrawTree.Fits H M t) (φ : ℚ → ℝ) :
    uniformAverage (fun bits : Fin R → Fin M → Fin D → BitWord H =>
      φ (treeBanksOutput u (List.ofFn (fun i => bankEncode (bits i)))))=
      uniformAverage (fun bits : Fin R → Fin M → Fin D → BitWord H =>
        φ (rationalMedian (List.ofFn (fun i => (DrawTree.run H D M t (bits i)).join.getD 0)))) := by
  simp only [treeBanksOutput,List.map_ofFn,Function.comp_def]
  exact uniformAverage_independent_eq (fun bits => treeBankOutput u (bankEncode bits))
    (fun bits => (DrawTree.run H D M t bits).join.getD 0) (reindexed_bank_law h H D M ht) R
    (fun z => φ (rationalMedian (List.ofFn z)))
lemma canonicalTree_all {n : ℕ} (hn : 0<n) (r N L : ℕ) (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) :
    DrawTree.All (fun a : Option ℚ => ∀ z,a=some z → 0≤z ∧ (commonBaseCount M₁ M₂=0 → z=0))
      (canonicalAlgorithmTree n hn r O N L) := by
  apply DrawTree.All.mono
    ((canonicalAlgorithmTree_to_rational n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂).symm.all _
      (rationalAlgorithmTree_all n hn M₁ M₂ N L))
  intro a ha z hz
  exact ⟨(ha z hz).1,(ha z hz).2 hE₂ (hr₁.trans hr₂.symm)⟩

open Expression
lemma bitMatrix_apply (a b : ℕ) (w : BitWord (a*b)) (i : Fin a) (j : Fin b) :
    bitMatrixEquiv a b w i j=w (finProdFinEquiv (i,j)) := rfl
lemma ofFn_bitMatrix (a b : ℕ) (w : BitWord (a*b)) :
    List.ofFn w=(List.ofFn (fun i => List.ofFn (bitMatrixEquiv a b w i))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [bitMatrix_apply]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
lemma chunks_bitMatrix (a b : ℕ) (w : BitWord (a*b)) :
    chunkValues a b (List.ofFn w)=List.ofFn (fun i => List.ofFn (bitMatrixEquiv a b w i)) := by
  rw [ofFn_bitMatrix,chunkValues_ofFn]
lemma run_banksCode_four {n : ℕ} (O : IndependenceOracle n) (R M D H : ℕ)
    (w : BitWord (R*(M*(D*H)))) :
    run O banksCode (List.ofFn w,(R,(M,(D,H))))=
      some (List.ofFn (fun i => bankEncode (fourBitEquiv R M D H w i))) := by
  rw [run_banksCode]
  simp only [chunks_bitMatrix,List.map_ofFn,Function.comp_def]
  rfl
lemma ofFn_finCongr {a b : ℕ} (h : a=b) (w : BitWord a) :
    List.ofFn w=List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) w) := by
  subst b
  rfl
lemma run_reshapeCode_four {n : ℕ} (O : IndependenceOracle n) (R M H : ℕ)
    (w : BitWord (R*(M*((M+6)*H)))) :
    run O reshapeCode (List.ofFn w,(R,(M,H)))=
      some (List.ofFn (fun i => bankEncode (fourBitEquiv R M (M+6) H w i))) := by
  change run O banksCode (List.ofFn w,(R,(M,(M+6,H))))=_
  exact run_banksCode_four O R M (M+6) H w
lemma run_reshapeCode_cast {n a : ℕ} (O : IndependenceOracle n) (R M H : ℕ)
    (h : a=R*(M*((M+6)*H))) (w : BitWord a) :
    run O reshapeCode (List.ofFn w,(R,(M,H)))=
      some (List.ofFn (fun i => bankEncode (fourBitEquiv R M (M+6) H
        ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) w) i))) := by
  subst a
  exact run_reshapeCode_four O R M H w

def bankReshapeEquiv {a : ℕ} (R M H : ℕ) (h : a=R*(M*((M+6)*H))) :
    BitWord a ≃ (Fin R → Fin M → Fin (M+6) → BitWord H) :=
  (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).trans (fourBitEquiv R M (M+6) H)
lemma run_reshapeCode_equiv {n a : ℕ} (O : IndependenceOracle n) (R M H : ℕ)
    (h : a=R*(M*((M+6)*H))) (w : BitWord a) :
    run O reshapeCode (List.ofFn w,(R,(M,H)))=
      some (List.ofFn (fun i => bankEncode (bankReshapeEquiv R M H h w i))) := by
  exact run_reshapeCode_cast O R M H h w
lemma reshape_count (n : ℕ) (ε δ : ℚ) :
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    let M := algorithmDrawBound n N L
    let H := drawWordBound n N L
    fairBitCount n ε δ=repetitionCount δ*(M*((M+6)*H)) := by
  change repetitionCount δ * drawWordBound n (sampleCount n (annealLength n (accuracyExponent ε)) ε)
    (annealLength n (accuracyExponent ε)) * _ * _ = _
  ac_rfl

def reshapeWordEquiv (n : ℕ) (ε δ : ℚ) : BitWord (fairBitCount n ε δ) ≃ FPRASBank n ε δ :=
  bankReshapeEquiv (repetitionCount δ)
    (algorithmDrawBound n (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε)))
    (drawWordBound n (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε)))
    (reshape_count n ε δ)
lemma run_reshapeCode_source {n : ℕ} (O : IndependenceOracle n) (ε δ : ℚ)
    (w : BitWord (fairBitCount n ε δ)) :
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    run O reshapeCode (List.ofFn w,(repetitionCount δ,(algorithmDrawBound n N L,drawWordBound n N L)))=
      some (List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i))) := by
  exact run_reshapeCode_equiv O _ _ _ (reshape_count n ε δ) w

open Expression
open scoped Classical

lemma run_preamble_generic {n : ℕ} (O : IndependenceOracle n) (x : Value FrozenData)
    (F : ℕ) (p : Value PreparedData)
    (hF : run O frozenBitCount x=some F) (hp : run O frozenPrepared x=some p) :
    ∃ counter : Word,counter.length=F ∧ run O preambleCode x=some (counter,p) := by
  obtain ⟨counter,hc,hl⟩ := run_unary O F
  refine ⟨counter,hl,?_⟩
  simp only [preambleCode,run_both,run_compose,hF,hc,hp,Option.bind_some,Option.map_some]
lemma run_preambleCode {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ) (hε : 0<ε) :
    ∃ counter : Word,counter.length=fairBitCount n ε δ ∧
      run O preambleCode (frozenValue n r ε δ)=some (counter,preparedValue n r ε δ) := by
  exact run_preamble_generic O _ _ _ (run_frozenBitCount O r ε δ hε) (run_frozenPrepared O r ε δ hε)

lemma run_reshapePrepared_generic {n : ℕ} (O : IndependenceOracle n) (w : Word)
    (p : Value AlgorithmParams) (shape : Value BankShape) (banks : Value (.list BankData))
    (h : run O reshapeCode (w,shape)=some banks) :
    run O reshapePrepared (w,(p,shape))=some (p,banks) := by
  simp only [reshapePrepared,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some,h]
lemma run_reshapePrepared {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (ε δ : ℚ)
    (w : BitWord (fairBitCount n ε δ)) :
    let L := annealLength n (accuracyExponent ε)
    let N := sampleCount n L ε
    run O reshapePrepared (rawValue n r ε δ w)=
      some (params n r N L,List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i))) := by
  exact run_reshapePrepared_generic O _ _ _ _ (run_reshapeCode_source O ε δ w)

def OutputCertificate {n : ℕ} (r : ℕ) (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (ε δ : ℚ)
    (v : BitWord (fairBitCount n ε δ) → ℚ) : Prop :=
  (∀ w,run O postambleCode (rawValue n r ε δ w)=some (rationalPair (v w))) ∧
  (∀ w,0≤v w ∧ (commonBaseCount M₁ M₂=0 → v w=0)) ∧
  (∀ φ : ℚ → ℝ,uniformAverage (fun w => φ (v w))=
    uniformAverage (fun banks : FPRASBank n ε δ => φ (canonicalBoundedOutput n r O ε δ banks)))
lemma output_certificate {n : ℕ} (r : ℕ) (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) : ∃ v,OutputCertificate r M₁ M₂ O ε δ v := by
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  by_cases hn : 0<n
  · obtain ⟨u,hu,he⟩ := algorithmCode_source M₁ M₂ O hO hE₁ hE₂ r N L hn
    have ht := canonicalTree_all hn r N L M₁ M₂ O hO hE₁ hE₂ hr₁ hr₂
    have huall := hu.all _ ht
    let v : BitWord (fairBitCount n ε δ) → ℚ := fun w =>
      treeBanksOutput u (List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i)))
    refine ⟨v,?_,?_,?_⟩
    · intro w
      rw [postambleCode,run_compose,run_reshapePrepared,Option.bind_some]
      have hz : ∀ bank∈List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i)),
          0≤(bankEval u bank).1.join.getD 0 := fun bank _ => (treeBankOutput_all u _ huall bank).1
      have hh := run_amplifiedCode O (params n r N L) u he _ hz
      have hc : run O (Expression.compose fst (Expression.compose fst (Expression.compose fst natEqZero)) : Expression AmplifyInput .bool)
          (params n r N L,List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i)))=some false := by
        simp [params,run_natEqZero,run_compose,run_fst,ne_of_gt hn]
      rw [finishCode,run_applyIf,hc,Option.bind_some]
      simp only [Bool.false_eq_true,ite_false]
      exact hh
    · intro w; exact treeBanksOutput_all u _ huall _
    · intro φ
      have hfit := canonicalAlgorithmTree_fits n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂
        (by dsimp [N,sampleCount]; omega)
      have hb := reindexed_banks_law hu (drawWordBound n N L) (algorithmDrawBound n N L+6)
        (algorithmDrawBound n N L) (repetitionCount δ) hfit φ
      calc
        _ = uniformAverage (fun banks : FPRASBank n ε δ =>
            φ (treeBanksOutput u (List.ofFn (fun i => bankEncode (banks i))))) :=
          uniformAverage_equiv (reshapeWordEquiv n ε δ) _
        _ = _ := by simpa only [canonicalBoundedOutput,dif_pos hn,
          canonicalAmplifiedOutput,canonicalFairOutput] using hb
  · refine ⟨fun _ => 1,?_,?_,?_⟩
    · intro w
      rw [postambleCode,run_compose,run_reshapePrepared,Option.bind_some]
      have hc : run O (Expression.compose fst (Expression.compose fst (Expression.compose fst natEqZero)) : Expression AmplifyInput .bool)
          (params n r N L,List.ofFn (fun i => bankEncode (reshapeWordEquiv n ε δ w i)))=some true := by
        simp [params,run_natEqZero,run_compose,run_fst,show n=0 by omega]
      rw [finishCode,run_applyIf,hc,Option.bind_some,if_pos rfl]
      rfl
    · intro w
      have hn0 : n=0 := by omega
      subst n
      simp [commonBaseCount_empty]
    · intro φ
      simp only [canonicalBoundedOutput,dif_neg hn,uniformAverage_const]

open Expression
lemma encode_natPair (z : Value NN) : encode z=pair z.1.bits z.2.bits := rfl
lemma encode_rawValue (n r : ℕ) (ε δ : ℚ) (w : BitWord (fairBitCount n ε δ)) :
    encode (rawValue n r ε δ w)=pair (List.ofFn w) (encode (preparedValue n r ε δ)) := rfl
lemma width_natPair (z : Value NN) : width z=2*z.1.bits.length+1+z.2.bits.length := by
  rw [width,encode_natPair,pair_length]

lemma frozen_machine (fp fq : SizePolynomial) (n r : ℕ)
    (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n) (ε δ : ℚ)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) (hε : 0<ε)
    (hp : Safe O (fp.eval (masterParameter n r ε δ)) preambleCode (frozenValue n r ε δ))
    (hq : ∀ w : BitWord (fairBitCount n ε δ),
      Safe O (fq.eval (masterParameter n r ε δ)) postambleCode (rawValue n r ε δ w))
    (B : ℕ) (hB : (totalResourcePoly fp fq).eval (masterParameter n r ε δ)≤B) :
    ∃ (v : BitWord (fairBitCount n ε δ) → ℚ) (start : ℕ),
      OutputCertificate r M₁ M₂ O ε δ v ∧ start+3*fairBitCount n ε δ+1≤B ∧
      ∀ bits : ℕ → Bool,
        let out := execution fprasBlock.code O (initialConfig 1 fprasBlock.size n r ε δ) bits B
        out.output=some (v (physicalWord start (fairBitCount n ε δ) bits)) ∧
          out.oracleCalls≤B ∧ out.bitOperations≤B := by
  obtain ⟨v,hv⟩ := output_certificate r M₁ M₂ O hO hE₁ hE₂ hr₁ hr₂ ε δ
  obtain ⟨counter,hc,hpc⟩ := run_preambleCode O r ε δ hε
  have hn := (master_fields n r ε δ).1
  have hpre := compile_majorant O preambleCode fp (masterParameter n r ε δ) hn _ _ hp hpc
  have hpost (w : BitWord (fairBitCount n ε δ)) :
      Bounded (compile postambleCode) O (pair (List.ofFn w) (encode (preparedValue n r ε δ)))
        (pair (rationalPair (v w)).1.bits (rationalPair (v w)).2.bits)
        ((compiledMajorant postambleCode fq).eval (masterParameter n r ε δ)) ∧
      2*(rationalPair (v w)).1.bits.length+1+(rationalPair (v w)).2.bits.length≤
        fq.eval (masterParameter n r ε δ) := by
    constructor
    · have hm := compile_majorant O postambleCode fq (masterParameter n r ε δ) hn
        (rawValue n r ε δ w) (rationalPair (v w)) (hq w) (hv.1 w)
      rw [encode_rawValue,encode_natPair] at hm
      exact hm
    · have hw := safe_output (hq w) (hv.1 w)
      rw [width_natPair] at hw
      exact hw
  have hb := (totalResourcePoly_budget fp fq n r ε δ (rank_le_ground M₁ hr₁)).trans hB
  obtain ⟨start,hs,he⟩ := pipeline_budgeted_length O n.bits r.bits ε.num.natAbs.bits ε.den.bits
    δ.num.natAbs.bits δ.den.bits (compile preambleCode) (compile postambleCode)
    counter (encode (preparedValue n r ε δ)) (fairBitCount n ε δ)
    ((compiledMajorant preambleCode fp).eval (masterParameter n r ε δ))
    ((compiledMajorant postambleCode fq).eval (masterParameter n r ε δ))
    (fq.eval (masterParameter n r ε δ)) B hc hpre v (fun w => (hv.2.1 w).1) hpost hb
  exact ⟨v,start,hv,hs,he⟩

open scoped Classical

lemma physical_accuracy {n : ℕ} (r : ℕ) (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (ε δ : ℚ)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (hε : 0<ε) (hε1 : ε<1) (hδ : 0<δ)
    (v : BitWord (fairBitCount n ε δ) → ℚ) (hv : OutputCertificate r M₁ M₂ O ε δ v)
    (start B : ℕ) (hstart : start+3*fairBitCount n ε δ+1≤B) :
    (1-δ)*(2:ℚ)^B ≤ (Nat.card {bits : BitWord B // relativeAccuracy ε (commonBaseCount M₁ M₂)
      (v (physicalWord start (fairBitCount n ε δ) (finiteBits bits)))}:ℚ) := by
  have h := (canonical_bounded_fair_experiment n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ ε δ hε hε1 hδ).2
  rw [←hv.2.2 (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then (1:ℝ) else 0)] at h
  rw [←physicalWord_law start (fairBitCount n ε δ) B hstart
    (fun w => if relativeAccuracy ε (commonBaseCount M₁ M₂) (v w) then (1:ℝ) else 0)] at h
  rw [uniformAverage_indicator_card] at h
  have hcard : Fintype.card (BitWord B)=2^B := by simp [BitWord]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
  have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2^B)).mp h
  exact_mod_cast hh
end MachineCode
end CommonBasesFPRAS

open CommonBasesFPRAS CommonBasesFPRAS.MachineCode

theorem common_bases_fpras : CommonBasesFPRAS.MainTheorem := by
  classical
  obtain ⟨fp,fq,hs⟩ := frozen_uniform_safe
  let p := totalResourcePoly fp fq
  refine ⟨1,fprasBlock.size,fprasBlock.code,p.coefficient*2^p.degree+1,p.degree,by omega,?_⟩
  intro n r M₁ M₂ O ε δ hE₁ hE₂ hr₁ hr₂ hO hε hε1 hδ hδ1
  have hh := hs n r M₁ M₂ O ε δ hO hE₁ hE₂ hr₁ hε
  let B := resourceBound (p.coefficient*2^p.degree+1) p.degree n r ε δ
  have hB : p.eval (masterParameter n r ε δ)≤B :=
    p.monomial_bound _ (master_pos n r ε δ)
  obtain ⟨v,start,hv,hstart,he⟩ := frozen_machine fp fq n r M₁ M₂ O ε δ hO hE₁ hE₂ hr₁ hr₂ hε hh.1 hh.2 B hB
  constructor
  · intro bits
    have h := he bits
    refine ⟨?_,h.2.1,h.2.2,?_⟩
    · rw [h.1]; rfl
    · intro z hz
      rw [h.1] at hz
      have hez := Option.some.inj hz
      subst z
      exact hv.2.1 _
  · have ha := physical_accuracy r M₁ M₂ O ε δ hO hE₁ hE₂ hr₁ hr₂ hε hε1 hδ v hv start B hstart
    have hpred (bits : BitWord B) :
        (∃ z,(execution fprasBlock.code O (initialConfig 1 fprasBlock.size n r ε δ) (finiteBits bits) B).output=some z ∧
          relativeAccuracy ε (commonBaseCount M₁ M₂) z) ↔
        relativeAccuracy ε (commonBaseCount M₁ M₂) (v (physicalWord start (fairBitCount n ε δ) (finiteBits bits))) := by
      rw [(he (finiteBits bits)).1]
      simp only [Option.some.injEq,exists_eq_left']
    change (1-δ)*(2:ℚ)^B ≤ (Nat.card {bits : BitWord B // ∃ z,
      (execution fprasBlock.code O (initialConfig 1 fprasBlock.size n r ε δ) (finiteBits bits) B).output=some z ∧
        relativeAccuracy ε (commonBaseCount M₁ M₂) z}:ℚ)
    simpa only [hpred] using ha

end OAI


