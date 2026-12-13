-- Prove2me | Definitions.hex_37.hex_30.Def_COAICombinatoricsMatroidCountingCommonBasesY2
-- name    : COAICombinatoricsMatroidCountingCommonBasesY2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T03:11:34.076016+00:00
-- url     : https://prove2.me/theorems/37306cbd-d1ca-53e9-aa27-1584d8d3c9b2
-- title:
--   Contingency COAICombinatoricsMatroidCountingCommonBasesY2
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap). CommonBases chunk Y2 (tactic macros expanded).

import Mathlib
import Definitions.hex_be.hex_b1.Def_COAICombinatoricsMatroidCountingCommonBasesX2

namespace OAI

namespace CommonBasesFPRAS

namespace MachineCode

lemma bankEval_all {A : Type*} (t : DrawTree A) (P : A → Prop)
    (ht : DrawTree.All P t) (bank : Bank) (x : A)
    (hx : (bankEval t bank).1=some x) : P x := by
  induction t generalizing bank with
  | leaf a =>
    have he : a=x := Option.some.inj hx
    exact he ▸ ht
  | draw v k ih =>
    cases bank with
    | nil => cases hx
    | cons row bank =>
      simp only [bankEval] at hx
      split at hx
      · cases hx
      · exact ih _ (ht _) bank hx
open Expression
namespace Effect
lemma RealizesLaw.outputs_all {n : ℕ} {O : IndependenceOracle n}
    {A : Type*} {a b : DataType} {p : Effect a b} {e : A → Value b}
    {x : Value a} {t : DrawTree A} (h : RealizesLaw O p e x t)
    (P : A → Prop) (ht : DrawTree.All P t) (bank : Bank) :
    ∃ y : Option A,∃ rest : Bank,
      run O p (x,bank)=some (optionalValue b (y.map e),rest) ∧
      width (a:=BankData) rest≤width (a:=BankData) bank ∧
      ∀ v,y=some v → P v := by
  obtain ⟨u,hu,hp⟩ := h
  refine ⟨(bankEval u bank).1,(bankEval u bank).2,hp bank,bankEval_rest_width u bank,?_⟩
  intro v hv
  exact bankEval_all u P (hu.all P ht) bank v hv
lemma RealizesLaw.output_some_all {n : ℕ} {O : IndependenceOracle n}
    {A : Type*} {a b : DataType} {p : Effect a b} {e : A → Value b}
    {x : Value a} {t : DrawTree A} (h : RealizesLaw O p e x t)
    (P : A → Prop) (ht : DrawTree.All P t) (bank : Bank)
    (y : Value b) (rest : Bank) (hy : run O p (x,bank)=some ((true,y),rest)) :
    ∃ v,y=e v ∧ P v ∧ width (a:=BankData) rest≤width (a:=BankData) bank := by
  obtain ⟨v,r,he,hw,hv⟩ := h.outputs_all P ht bank
  rw [hy] at he
  have hh := Option.some.inj he
  cases v with
  | none => cases (congrArg (fun z => z.1.1) hh)
  | some v =>
    have hry : rest=r := congrArg Prod.snd hh
    have hyy : y=e v := congrArg (fun z => z.1.2) hh
    exact ⟨v,hyy,hv v rfl,hry ▸ hw⟩
lemma RealizesLaw.run_bound {n : ℕ} {O : IndependenceOracle n}
    {A : Type*} {a b : DataType} {p : Effect a b} {e : A → Value b}
    {x : Value a} {t : DrawTree A} (h : RealizesLaw O p e x t)
    (W : ℕ) (R : Value b → Prop)
    (ht : DrawTree.All (fun v => width (e v)≤W ∧ R (e v)) t)
    (bank : Bank) (y : Value (.prod (Optional b) BankData))
    (hy : run O p (x,bank)=some y) :
    width y≤2*(width (zeroValue b)+W+3)+1+width (a:=BankData) bank ∧
    (y.1.1=true → R y.1.2) := by
  obtain ⟨v,rest,he,hrest,hv⟩ := h.outputs_all _ ht bank
  have he' : y=(optionalValue b (v.map e),rest) := Option.some.inj (hy.symm.trans he)
  subst y
  constructor
  · have hw : width (optionalValue b (v.map e))≤width (zeroValue b)+W+3 := by
      apply width_optionalValue
      intro z hz
      obtain ⟨u,hu,hz⟩ := Option.map_eq_some_iff.mp hz
      subst z
      exact (hv u hu).1
    rw [width_pair (a:=Optional b) (b:=BankData)]
    omega
  · cases v with
    | none => intro h; cases h
    | some z => intro _; exact (hv z rfl).2
lemma RealizesLaw.rest_width {n : ℕ} {O : IndependenceOracle n}
    {A : Type*} {a b : DataType} {p : Effect a b} {e : A → Value b}
    {x : Value a} {t : DrawTree A} (h : RealizesLaw O p e x t)
    (bank : Bank) (y : Value (.prod (Optional b) BankData))
    (hy : run O p (x,bank)=some y) : width (a:=BankData) y.2≤width (a:=BankData) bank := by
  obtain ⟨v,rest,he,hrest⟩ := h.outputs bank
  have he' : y=(optionalValue b (v.map e),rest) := Option.some.inj (hy.symm.trans he)
  exact he' ▸ hrest

def BankMonotone {a b : DataType} (p : Effect a b) : Prop :=
  ∀ {n : ℕ} (O : IndependenceOracle n) (x : Value a) (bank : Bank) z,
    run O p (x,bank)=some z → width (a:=BankData) z.2≤width (a:=BankData) bank
lemma bank_pure {a b : DataType} (p : Expression a b) : BankMonotone (pure p) := by
  intro n O x bank z hz
  have hh := (run_both_parts (a:=.prod a BankData) (b:=Optional b) (c:=BankData) O (both (constant (b:=.bool) true) (fst >>> p)) snd (x,bank) z hz).2
  have he : bank=z.2 := Option.some.inj hh
  exact he ▸ le_rfl
lemma bank_fail {a b : DataType} : BankMonotone (fail (a:=a) (b:=b)) := by
  intro n O x bank z hz
  cases hz
  exact le_rfl
lemma bank_bind {a b c : DataType} (p : Effect a b) (q : Effect b c)
    (hp : BankMonotone p) (hq : BankMonotone q) : BankMonotone (bind p q) := by
  intro n O x bank z hz
  rw [bind,run_compose] at hz
  cases he : run O p (x,bank) with
  | none => simp [he] at hz
  | some y =>
    simp only [he,Option.bind_some] at hz
    obtain ⟨⟨v,y⟩,rest⟩ := y
    have hb := hp O x bank ((v,y),rest) he
    cases v
    · cases hz; exact hb
    · exact (hq O y rest z hz).trans hb
lemma run_keep_value {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Effect a b) (x : Value a) (bank : Bank) (v : Value (.prod (Optional b) BankData))
    (hp : run O p (x,bank)=some v) :
    run O (keep p) (x,bank)=some
      ((if v.1.1 then optionalValue (.prod a b) (some (x,v.1.2)) else optionalValue (.prod a b) none),v.2) := by
  rw [keep,run_letIn,hp]
  obtain ⟨⟨flag,y⟩,rest⟩ := v
  cases flag <;> rfl
lemma run_keep_some {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Effect a b) (x : Value a) (bank : Bank) (x' : Value a) (y : Value b) (rest : Bank)
    (h : run O (keep p) (x,bank)=some ((true,(x',y)),rest)) :
    x'=x ∧ run O p (x,bank)=some ((true,y),rest) := by
  cases he : run O p (x,bank) with
  | none => simp only [keep,run_letIn,he,Option.bind_none] at h; contradiction
  | some v =>
    rw [run_keep_value O p x bank v he] at h
    obtain ⟨⟨flag,y'⟩,r⟩ := v
    cases flag
    · cases h
    · cases h
      exact ⟨rfl,rfl⟩
lemma bank_keep {a b : DataType} (p : Effect a b) (hp : BankMonotone p) : BankMonotone (keep p) := by
  intro n O x bank z hz
  cases he : run O p (x,bank) with
  | none => simp only [keep,run_letIn,he,Option.bind_none] at hz; contradiction
  | some v =>
    rw [run_keep_value O p x bank v he] at hz
    cases hz
    exact hp O x bank v he
lemma bank_letIn {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (hp : BankMonotone p) (hq : BankMonotone q) : BankMonotone (letIn p q) :=
  bank_bind _ _ (bank_keep p hp) hq
lemma bank_precompose {a b c : DataType} (p : Expression a b) (q : Effect b c)
    (hq : BankMonotone q) : BankMonotone (precompose p q) := by
  intro n O x bank z hz
  cases he : run O p x with
  | none => simp only [precompose,onLeft,run_compose,run_both,run_fst,run_snd,Option.bind_some,he,Option.bind_none] at hz; contradiction
  | some y =>
    rw [run_precompose O p q x y bank he] at hz
    exact hq O y bank z hz
lemma bank_map {a b c : DataType} (p : Effect a b) (q : Expression b c)
    (hp : BankMonotone p) : BankMonotone (map p q) := bank_bind _ _ hp (bank_pure q)
lemma bank_choose {a b : DataType} (t : Expression a .bool) (p q : Effect a b)
    (hp : BankMonotone p) (hq : BankMonotone q) : BankMonotone (choose t p q) := by
  intro n O x bank z hz
  cases he : run O t x with
  | none => simp only [choose,run_applyIf,run_compose,run_fst,Option.bind_some,he,Option.bind_none] at hz; contradiction
  | some flag =>
    rw [run_choose O t p q x bank flag he] at hz
    cases flag
    · exact hp O x bank z hz
    · exact hq O x bank z hz
lemma bank_draw : BankMonotone draw := by
  intro n O v bank z hz
  rw [run_draw] at hz
  cases hz
  exact width_drop (a:=RandomRows) bank 1
end Effect

open Expression
abbrev Attribute (a : DataType) := ℕ → Value a → Prop
def Attribute.Mono {a : DataType} (R : Attribute a) : Prop :=
  ∀ S T,S≤T → ∀ x,R S x → R T x
def AttrSafe {a b : DataType} (p : Expression a b) (R : Attribute a) : Prop :=
  PolySafe p (fun S x => width x≤S ∧ R S x)
lemma attrSafe_controlled {a b : DataType} (p : Expression a b) (hp : Controlled p)
    (R : Attribute a) : AttrSafe p R :=
  polySafe_of_controlled p hp _ .input (by intro S x hx; exact hx.1)
lemma attrSafe_mono {a b : DataType} (p : Expression a b) {R Q : Attribute a}
    (hp : AttrSafe p Q) (h : ∀ S x,R S x → Q S x) : AttrSafe p R :=
  polySafe_mono p hp (by intro S x hx; exact ⟨hx.1,h S x hx.2⟩)
lemma attrSafe_compose {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : Attribute a) (Q : Attribute b) (hp : AttrSafe p R) (hq : AttrSafe q Q)
    (hm : Q.Mono)
    (h : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → Q S y) :
    AttrSafe (p >>> q) R := by
  obtain ⟨f,hf⟩ := hp
  let g : SizePolynomial := .add f .input
  apply polySafe_compose p q _ (fun S y => width y≤g.eval S ∧ Q (g.eval S) y) ⟨f,hf⟩
    (polySafe_reparam q _ hq g)
  intro n O S x hx y hy
  exact ⟨(safe_output (hf O S x hx) hy).trans (Nat.le_add_right _ _),
    hm S _ (Nat.le_add_left _ _) y (h O S x hx.2 y hy)⟩
lemma attrSafe_both {a b c : DataType} (p : Expression a b) (q : Expression a c)
    (R : Attribute a) (hp : AttrSafe p R) (hq : AttrSafe q R) : AttrSafe (both p q) R :=
  polySafe_both p q _ hp hq
lemma attrSafe_post {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : Attribute a) (hp : AttrSafe p R) (hq : Controlled q) : AttrSafe (p >>> q) R :=
  polySafe_post p q _ hp hq
lemma attrSafe_pull {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : Attribute a) (Q : Attribute b) (hp : Controlled p) (hq : AttrSafe q Q)
    (hm : Q.Mono)
    (h : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → Q S y) :
    AttrSafe (p >>> q) R :=
  attrSafe_compose p q R Q (attrSafe_controlled p hp R) hq hm h
lemma attrSafe_branch {a b : DataType} (p q : Expression a b) (R : Attribute a)
    (hp : AttrSafe p R) (hq : AttrSafe q R) : AttrSafe (branch p q) (fun S x => R S x.2) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add .input (.add f g),fun O S z hz => ?_⟩
  obtain ⟨v,x⟩ := z
  have hw : width x≤S := (width_snd (a:=.bool) (b:=a) (v,x)).trans hz.1
  have hpf := safe_mono p x (hf O S x ⟨hw,hz.2⟩) (show f.eval S≤S+(f.eval S+g.eval S) by omega)
  have hqf := safe_mono q x (hg O S x ⟨hw,hz.2⟩) (show g.eval S≤S+(f.eval S+g.eval S) by omega)
  refine ⟨hz.1.trans (Nat.le_add_right _ _),?_,?_⟩
  · intro y hy
    cases v
    · exact safe_output hpf hy
    · exact safe_output hqf hy
  · cases v
    · exact hpf
    · exact hqf
lemma attrSafe_applyIf {a b : DataType} (t : Expression a .bool) (p q : Expression a b)
    (R : Attribute a) (hm : R.Mono) (ht : AttrSafe t R) (hp : AttrSafe p R) (hq : AttrSafe q R) :
    AttrSafe (applyIf t p q) R := by
  unfold applyIf
  apply attrSafe_compose _ _ R (fun S (z : Value (.prod .bool a)) => R S z.2)
    (attrSafe_both t ident R ht (attrSafe_controlled ident (by repeat first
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
                                                                 | apply controlled_letIn) R)) (attrSafe_branch p q R hp hq)
  · intro S T h z hz; exact hm S T h z.2 hz
  · intro n O S x hx z hz
    have he : x=z.2 := Option.some.inj (run_both_parts O t ident x z hz).2
    exact he ▸ hx
namespace Effect
abbrev EffectSafe {a b : DataType} (p : Effect a b) (R : Attribute a) :=
  AttrSafe p (fun S x => R S x.1)
lemma attr_pure {a b : DataType} (p : Expression a b) (R : Attribute a) (hm : R.Mono)
    (hp : AttrSafe p R) : EffectSafe (pure p) R := by
  unfold pure
  apply attrSafe_both
  · apply attrSafe_both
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
    · apply attrSafe_pull _ p _ R (by repeat first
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
                                        | apply controlled_letIn) hp hm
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
lemma attr_precompose {a b c : DataType} (p : Expression a b) (q : Effect b c)
    (R : Attribute a) (Q : Attribute b) (hp : AttrSafe p R) (hq : EffectSafe q Q)
    (hmR : R.Mono) (hmQ : Q.Mono)
    (h : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → Q S y) :
    EffectSafe (precompose p q) R := by
  unfold precompose onLeft
  apply attrSafe_compose _ q _ _ ?_ hq
  · intro S T h z hz; exact hmQ S T h z.1 hz
  · intro n O S x hx y hy
    exact h O S x.1 hx y.1 (run_both_parts O _ _ x y hy).1
  · apply attrSafe_both
    · apply attrSafe_pull _ p _ R (by repeat first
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
                                        | apply controlled_letIn) hp hmR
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
lemma attr_keep {a b : DataType} (p : Effect a b) (R : Attribute a)
    (hp : EffectSafe p R) : EffectSafe (keep p) R := by
  unfold keep Expression.letIn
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
                                                           | apply controlled_letIn) _) hp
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
lemma attr_bind {a b c : DataType} (p : Effect a b) (q : Effect b c)
    (R : Attribute a) (Q : Attribute b) (hmQ : Q.Mono)
    (hp : EffectSafe p R) (hq : EffectSafe q Q)
    (h : ∀ {n : ℕ} (O : IndependenceOracle n) S x bank,R S x → ∀ y rest,
      run O p (x,bank)=some ((true,y),rest) → Q S y) : EffectSafe (bind p q) R := by
  let T : Attribute (.prod (Optional b) BankData) := fun S z => z.1.1=true → Q S z.1.2
  have hmT : T.Mono := by intro S U h z hz hf; exact hmQ S U h z.1.2 (hz hf)
  have hq' : AttrSafe (applyIf (fst >>> fst) (both (constant (optionalValue c none)) snd)
      (both (fst >>> snd) snd >>> q)) T := by

    apply (show OracleSafe _ (fun _ _ S x => width x≤S ∧ T S x) from ?_)
    apply oracleSafe_applyIf _ _ _ (fun _ _ S x => width x≤S ∧ T S x)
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
                                          | apply controlled_letIn) _ .input (by intro n O S x hx; exact hx.1.1)
    · apply oracleSafe_pull _ q _ (fun _ _ S x => width x≤S ∧ Q S x.1) (by repeat first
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
        (.mul (.constant 2) .input)
        (by intro n O S x hx; exact hx.1.1.trans (by dsimp [SizePolynomial.eval]; omega))
      · exact oracleSafe_lift q _ hq
      · intro n O S x hx y hy
        have hv : x.1.1=true := Option.some.inj hx.2
        cases hy
        refine ⟨?_,hx.1.2 hv⟩
        have hb := width_fst (a:=Optional b) (b:=BankData) x
        have hs := width_snd (a:=.bool) (b:=b) x.1
        rw [width_pair (a:=b) (b:=BankData)]
        have hi := hx.1.1
        rw [width_pair (a:=Optional b) (b:=BankData),width_pair (a:=.bool) (b:=b),width_bool] at hi
        omega
  unfold bind
  apply attrSafe_compose p _ _ T hp hq' hmT
  intro n O S x hx z hz hv
  obtain ⟨⟨flag,y⟩,rest⟩ := z
  dsimp only [Prod.fst] at hv
  subst flag
  exact h O S x.1 x.2 hx y rest hz
lemma attr_letIn {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (R : Attribute a) (Q : Attribute (.prod a b)) (hmQ : Q.Mono)
    (hp : EffectSafe p R) (hq : EffectSafe q Q)
    (h : ∀ S x y,R S x → Q S (x,y)) : EffectSafe (letIn p q) R := by
  apply attr_bind (keep p) q R Q hmQ (attr_keep p R hp) hq
  intro n O S x bank hx z rest hz
  obtain ⟨x',y⟩ := z
  have he := (run_keep_some O p x bank x' y rest hz).1
  subst x'
  exact h S x y hx

lemma attr_controlled {a b : DataType} (p : Effect a b) (hp : Controlled p) (R : Attribute a) :
    EffectSafe p R := attrSafe_controlled p hp _
lemma attr_choose {a b : DataType} (t : Expression a .bool) (p q : Effect a b)
    (R : Attribute a) (hm : R.Mono) (ht : Controlled t) (hp : EffectSafe p R) (hq : EffectSafe q R) :
    EffectSafe (choose t p q) R := by
  apply attrSafe_applyIf _ _ _ (fun S (x : Value (.prod a BankData)) => R S x.1) (fun S T h x hx => hm S T h x.1 hx) _ hp hq
  exact attrSafe_controlled _ (by repeat first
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
lemma attr_letControlled {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (R : Attribute a) (hp : EffectSafe p R) (hq : Controlled q) : EffectSafe (letIn p q) R :=
  attr_letIn p q R (fun _ _ => True) (by unfold Attribute.Mono; intros; trivial) hp (attr_controlled q hq _) (by intros; trivial)
lemma attr_mapControlled {a b c : DataType} (p : Effect a b) (q : Expression b c)
    (R : Attribute a) (hp : EffectSafe p R) (hq : Controlled q) : EffectSafe (map p q) R :=
  attr_bind p (pure q) R (fun _ _ => True) (by unfold Attribute.Mono; intros; trivial) hp
    (attr_controlled _ (controlled_pure q hq) _) (by intros; trivial)
lemma attr_preControlled {a b c : DataType} (p : Expression a b) (q : Effect b c)
    (R : Attribute a) (hm : R.Mono) (hp : AttrSafe p R) (hq : Controlled q) : EffectSafe (precompose p q) R :=
  attr_precompose p q R (fun _ _ => True) hp (attr_controlled q hq _) hm (by unfold Attribute.Mono; intros; trivial) (by intros; trivial)
lemma attr_withContext {a b c : DataType} (p : Effect (.prod c a) b) (R : Attribute (.prod c a))
    (hp : EffectSafe p R) : EffectSafe (withContext p) R := by
  unfold withContext
  exact attr_letControlled _ _ R hp (by repeat first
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
lemma attr_retainOption {a b : DataType} (p : Effect a (Optional b)) (R : Attribute a)
    (hp : EffectSafe p R) : EffectSafe (retainOption p) R := by
  unfold retainOption
  exact attr_letControlled _ _ R hp (by repeat first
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
lemma attr_some {a b : DataType} (p : Effect a b) (R : Attribute a)
    (hp : EffectSafe p R) : EffectSafe (someCode p) R := by
  unfold someCode
  exact attr_mapControlled _ _ R hp (by repeat first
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

lemma oracleSafe_loopStep {a : DataType} (p : Effect a a)
    (R : OraclePredicate a) (hp : OracleSafe p (bankScope R))
    (g : SizePolynomial) :
    OracleSafe (loopStep p) (fun n O S x => width x≤g.eval S ∧
      (x.1.1=true → R n O S x.1.2 ∧ width (a:=BankData) x.2≤S)) := by
  unfold loopStep
  apply oracleSafe_applyIf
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
                                        | apply controlled_letIn) _ g (by intro n O S x hx; exact hx.1)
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
                                        | apply controlled_letIn) _ g (by intro n O S x hx; exact hx.1.1)
  · apply oracleSafe_pull _ p _ (bankScope R) (by repeat first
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
                                                    | apply controlled_letIn) g
      (by intro n O S x hx; exact hx.1.1) hp
    intro n O S x hx y hy
    have hv : x.1.1=true := Option.some.inj hx.2
    cases hy
    exact hx.1.2 hv

lemma oracleSafe_repeat_scoped {a : DataType} (p : Effect a a)
    (R : OraclePredicate (.prod .nat a)) (Q : OraclePredicate a)
    (hp : OracleSafe p (bankScope Q)) (g : SizePolynomial)
    (hinput : ∀ n O S k x,R n O S (k,x) → k+width (a:=a) x≤g.eval S)
    (hprefix : ∀ n O S k x bank,R n O S (k,x) → width (a:=BankData) bank≤S →
      ∀ j,j≤k → ∀ y,iterateM (run O (loopStep p)) j (optionalValue a (some x),bank)=some y →
       width (a:=.prod (Optional a) BankData) y≤g.eval S ∧
       (y.1.1=true → Q n O S y.1.2 ∧ width (a:=BankData) y.2≤S)) :
    OracleSafe (repeatCode p) (bankScope R) := by
  let T : OraclePredicate (.prod .nat (.prod (Optional a) BankData)) := fun n O S z =>
    ∃ k x bank,R n O S (k,x) ∧ width (a:=BankData) bank≤S ∧ z=(k,(optionalValue a (some x),bank))
  let W : SizePolynomial := .add (.mul (.constant 20) g) (.add (.mul (.constant 2) .input) (.constant 20))
  have htwidth : ∀ n O S x,bankScope R n O S x → width x≤W.eval S := by
    intro n O S x hx
    obtain ⟨⟨k,z⟩,bank⟩ := x
    have hi : k+width (a:=a) z≤g.eval S := hinput n O S k z hx.1
    have h₁ := Nat.mul_le_mul_left 4 hi
    have hb : width (a:=BankData) bank≤S := hx.2
    have hk := bits_length_le_value k
    rw [width_pair (a:=.prod .nat a) (b:=BankData),width_pair (a:=.nat) (b:=a),width_nat]
    dsimp [W,SizePolynomial.eval]
    omega
  unfold repeatCode
  apply oracleSafe_pull _ _ (bankScope R) T (by repeat first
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
                                                  | apply controlled_letIn) W htwidth
  · apply oracleSafe_iterateNat _ T _ (oracleSafe_loopStep p Q hp g) W
    · intro n O S k z hz
      obtain ⟨k',x,bank,hx,hb,he⟩ := hz
      cases he
      have hi : k+width (a:=a) x≤g.eval S := hinput n O S k x hx
      have h₁ := Nat.mul_le_mul_left 2 hi
      rw [width_pair (a:=Optional a) (b:=BankData),width_pair (a:=.bool) (b:=a),width_bool]
      change k+(2*(2*1+1+width (a:=a) x)+1+width (a:=BankData) bank)≤_
      have harith : ∀ (k v b G S : ℕ),k+v≤G → b≤S →
          k+(2*(2*1+1+v)+1+b)≤20*G+(2*S+20) := by
        intros; omega
      exact harith k (width (a:=a) x) (width (a:=BankData) bank) (g.eval S) S hi hb
    · intro n O S k z hz j hj y hy
      obtain ⟨k',x,bank,hx,hb,he⟩ := hz
      cases he
      have hh := (hprefix n O S k x bank hx hb j hj y hy).1
      dsimp [W,SizePolynomial.eval]
      omega
    · intro n O S k z hz j hj y hy
      obtain ⟨k',x,bank,hx,hb,he⟩ := hz
      cases he
      exact hprefix n O S k x bank hx hb j hj.le y hy
  · intro n O S x hx y hy
    cases hy
    exact ⟨x.1.1,x.1.2,x.2,hx.1,hx.2,rfl⟩

lemma oracleSafe_repeat_law {a : DataType} (p : Effect a a)
    (R : OraclePredicate (.prod .nat a)) (Q : OraclePredicate a)
    (hp : OracleSafe p (bankScope Q)) (g : SizePolynomial)
    (hinput : ∀ n O S k x,R n O S (k,x) → k+width (a:=a) x≤g.eval S)
    (hlaw : ∀ n O S k x,R n O S (k,x) → ∀ j,j≤k →
      ∃ (A : Type) (e : A → Value a) (t : DrawTree A),
        RealizesLaw O (repeatCode p) e (j,x) t ∧
        DrawTree.All (fun v => width (e v)≤g.eval S ∧ Q n O S (e v)) t) :
    OracleSafe (repeatCode p) (bankScope R) := by
  let W : SizePolynomial := .add (.mul (.constant 2) g)
    (.add .input (.constant (2*(width (zeroValue a)+3)+1)))
  apply oracleSafe_repeat_scoped p R Q hp W
  · intro n O S k x hx
    have hh : k+width (a:=a) x≤g.eval S := hinput n O S k x hx
    exact hh.trans (by omega :
      g.eval S≤2*g.eval S+(S+(2*(width (zeroValue a)+3)+1)))
  · intro n O S k x bank hx hb j hj y hy
    obtain ⟨A,e,t,ht,he⟩ := hlaw n O S k x hx j hj
    have hyr : run O (repeatCode p) ((j,x),bank)=some y := by rw [run_repeat]; exact hy
    have hh := ht.run_bound (g.eval S) (Q n O S) he bank y hyr
    have hr := ht.rest_width bank y hyr
    refine ⟨?_,fun hv => ⟨hh.2 hv,hr.trans hb⟩⟩
    dsimp [W,SizePolynomial.eval]
    omega

lemma oracleSafe_mapControlled {a b c : DataType} (p : Effect a b) (q : Expression b c)
    (R : OraclePredicate (.prod a BankData)) (hp : OracleSafe p R) (hq : Controlled q) :
    OracleSafe (map p q) R := by
  unfold map bind
  apply oracleSafe_post _ _ R hp
  have hh := controlled_pure q hq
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
lemma oracleSafe_letControlled {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (R : OraclePredicate (.prod a BankData)) (hp : OracleSafe p R) (hq : Controlled q) :
    OracleSafe (letIn p q) R := by
  unfold letIn bind
  apply oracleSafe_post _ _ R (oracleSafe_keep p R hp)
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
lemma oracleSafe_withContext {a b c : DataType} (p : Effect (.prod c a) b)
    (R : OraclePredicate (.prod (.prod c a) BankData)) (hp : OracleSafe p R) :
    OracleSafe (withContext p) R := by
  unfold withContext
  exact oracleSafe_letControlled _ _ R hp (by repeat first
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
lemma oracleSafe_retainOption {a b : DataType} (p : Effect a (Optional b))
    (R : OraclePredicate (.prod a BankData)) (hp : OracleSafe p R) :
    OracleSafe (retainOption p) R := by
  unfold retainOption
  exact oracleSafe_letControlled _ _ R hp (by repeat first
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
lemma oracleSafe_withOptionContext {a b c : DataType} (p : Effect (.prod c a) (Optional b))
    (R : OraclePredicate (.prod (.prod c a) BankData)) (hp : OracleSafe p R) :
    OracleSafe (withOptionContext p) R := by
  unfold withOptionContext
  exact oracleSafe_letControlled _ _ R hp (by repeat first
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
end Effect

lemma oracleSafe_attr {a b : DataType} (p : Expression a b) (A : Attribute a)
    (hA : A.Mono) (hp : AttrSafe p A) (R : OraclePredicate a) (g : SizePolynomial)
    (hw : ∀ n O S x,R n O S x → width x≤g.eval S)
    (ha : ∀ n O S x,R n O S x → A S x) : OracleSafe p R := by
  let W : SizePolynomial := .add g .input
  apply oracleSafe_mono p (oracleSafe_reparam p _ (oracleSafe_lift p _ hp) W)
  intro n O S x hx
  exact ⟨(hw n O S x hx).trans (Nat.le_add_right _ _),
    hA S _ (Nat.le_add_left _ _) x (ha n O S x hx)⟩
namespace Effect
lemma oracleSafe_effectAttr {a b : DataType} (p : Effect a b) (A : Attribute a)
    (hA : A.Mono) (hp : EffectSafe p A) (R : OraclePredicate a) (g : SizePolynomial)
    (hw : ∀ n O S x,R n O S x → width x≤g.eval S)
    (ha : ∀ n O S x,R n O S x → A S x) : OracleSafe p (bankScope R) := by
  apply oracleSafe_attr p (fun S x => A S x.1) (fun S T h x hx => hA S T h x.1 hx) hp _
    (.add (.mul (.constant 2) g) (.add .input (.constant 1)))
  · intro n O S x hx
    have hw' := hw n O S x.1 hx.1
    have hb := hx.2
    rw [width_pair (a:=a) (b:=BankData)]
    dsimp [SizePolynomial.eval]
    omega
  · intro n O S x hx; exact ha n O S x.1 hx.1
lemma oracleSafe_choose {a b : DataType} (test : Expression a .bool) (p q : Effect a b)
    (R : OraclePredicate (.prod a BankData)) (ht : Controlled test)
    (hp : OracleSafe p R) (hq : OracleSafe q R) : OracleSafe (choose test p q) R := by
  obtain ⟨f,hf⟩ := oracleSafe_input_bound p R hp
  apply oracleSafe_applyIf _ _ _ R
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
                                        | apply controlled_letIn) R f hf
  · exact oracleSafe_mono p hp (by intro n O S x hx; exact hx.1)
  · exact oracleSafe_mono q hq (by intro n O S x hx; exact hx.1)
lemma oracleSafe_letIn {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (R : OraclePredicate a) (Q : OraclePredicate (.prod a b))
    (hp : OracleSafe p (bankScope R)) (hq : OracleSafe q (bankScope Q))
    (h : ∀ n O S x bank,R n O S x → width (a:=BankData) bank≤S → ∀ y rest,
      run O p (x,bank)=some ((true,y),rest) → Q n O S (x,y) ∧ width (a:=BankData) rest≤S) :
    OracleSafe (letIn p q) (bankScope R) := by
  apply oracleSafe_bind (keep p) q R Q (oracleSafe_keep p _ hp) hq
  intro n O S x bank hx hb z rest hz
  obtain ⟨x',y⟩ := z
  have he := run_keep_some O p x bank x' y rest hz
  rw [he.1]
  exact h n O S x bank hx hb y rest he.2

def optionScope {a : DataType} (R : OraclePredicate a) : OraclePredicate (Optional a) :=
  fun n O S x => x=optionalValue a none ∨ x.1=true ∧ R n O S x.2
lemma optionScope_encode {A : Type*} {a : DataType} (R : OraclePredicate a)
    {n : ℕ} (O : IndependenceOracle n) (S : ℕ) (e : A → Value a)
    (he : ∀ z,R n O S (e z)) (v : Option A) : optionScope R n O S (optionEncode e v) := by
  cases v with
  | none => exact Or.inl rfl
  | some z => exact Or.inr ⟨rfl,he z⟩
lemma optionScope_width {a : DataType} (R : OraclePredicate a) (g : SizePolynomial)
    (hw : ∀ n O S x,R n O S x → width x≤g.eval S) :
    ∀ n O S x,optionScope R n O S x → width x≤
      (.add g (.constant (width (zeroValue a)+3)) : SizePolynomial).eval S := by
  intro n O S x hx
  rcases hx with rfl | ⟨hflag,hx⟩
  · rw [width_pair (a:=.bool) (b:=a),width_bool]
    change 2*1+1+width (zeroValue a)≤_
    dsimp [SizePolynomial.eval]
    omega
  · have hh := hw n O S x.2 hx
    rw [width_pair (a:=.bool) (b:=a),width_bool]
    dsimp [SizePolynomial.eval]
    omega
lemma oracleSafe_optionContinue {a b : DataType} (p : Effect a (Optional b))
    (R : OraclePredicate a) (hp : OracleSafe p (bankScope R)) :
    OracleSafe (optionContinue p) (bankScope (optionScope R)) := by
  obtain ⟨f,hf⟩ := oracleSafe_input_bound p (bankScope R) hp
  have hu : ∀ n O S x,R n O S x → width (a:=a) x≤f.eval S := by
    intro n O S x hx
    exact (width_fst (a:=a) (b:=BankData) (x,([] : Bank))).trans (hf n O S (x,[]) ⟨hx,by exact Nat.zero_le S⟩)
  let W : SizePolynomial := .add (.mul (.constant 2)
    (.add f (.constant (width (zeroValue a)+3)))) (.add .input (.constant 1))
  have hw : ∀ n O S x,bankScope (optionScope R) n O S x → width x≤W.eval S := by
    intro n O S x hx
    have hh := optionScope_width R f hu n O S x.1 hx.1
    have hb := hx.2
    rw [width_pair (a:=Optional a) (b:=BankData)]
    dsimp [W,SizePolynomial.eval] at *
    omega
  unfold optionContinue choose
  apply oracleSafe_applyIf _ _ _ _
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
                                        | apply controlled_letIn) _ W (by intro n O S x hx; exact hw n O S x hx.1)
  · unfold precompose onLeft
    apply oracleSafe_pull _ p _ (bankScope R) (by repeat first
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
                                                    | apply controlled_letIn) W
      (by intro n O S x hx; exact hw n O S x hx.1) hp
    intro n O S x hx y hy
    have hv : x.1.1=true := Option.some.inj hx.2
    have he : (x.1.2,x.2)=y := Option.some.inj hy
    subst y
    refine ⟨?_,hx.1.2⟩
    rcases hx.1.1 with hnone | ⟨_,hh⟩
    · rw [hnone] at hv; cases hv
    · exact hh
lemma oracleSafe_optionBind {a b c : DataType} (p : Effect a (Optional b))
    (q : Effect b (Optional c)) (R : OraclePredicate a) (Q : OraclePredicate b)
    (hp : OracleSafe p (bankScope R)) (hq : OracleSafe q (bankScope Q))
    (h : ∀ n O S x bank,R n O S x → width (a:=BankData) bank≤S → ∀ y rest,
      run O p (x,bank)=some ((true,y),rest) → optionScope Q n O S y ∧ width (a:=BankData) rest≤S) :
    OracleSafe (optionBind p q) (bankScope R) :=
  oracleSafe_bind p _ R _ hp (oracleSafe_optionContinue q Q hq) h
end Effect

def contextAttr (S : ℕ) (x : Value WeightContext) : Prop := x.1.1≤S ∧ x.1.2≤S
def weightAttr (S : ℕ) (x : Value WeightInput) : Prop := contextAttr S x.1
lemma contextAttr_mono : Attribute.Mono (a:=WeightContext) contextAttr := by intro S T h x hx; exact ⟨hx.1.trans h,hx.2.trans h⟩
lemma weightAttr_mono : Attribute.Mono (a:=WeightInput) weightAttr := by intro S T h x hx; exact contextAttr_mono S T h x.1 hx
lemma attr_weight : AttrSafe weightCode weightAttr :=
  polySafe_mono weightCode polySafe_weight (by intro S x hx; exact ⟨hx.1,hx.2.1,hx.2.2⟩)
def acceptanceAttr (S : ℕ) (x : Value AcceptanceInput) : Prop := contextAttr S x.1
lemma acceptanceAttr_mono : Attribute.Mono (a:=AcceptanceInput) acceptanceAttr := by intro S T h x hx; exact contextAttr_mono S T h x.1 hx
lemma attr_acceptance : AttrSafe acceptanceCode acceptanceAttr := by
  unfold acceptanceCode
  apply attrSafe_post
  · apply attrSafe_both
    · apply attrSafe_pull _ weightCode acceptanceAttr weightAttr (by repeat first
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
                                                                       | apply controlled_letIn) attr_weight weightAttr_mono
      intro n O S x hx y hy
      cases hy
      exact hx
    · apply attrSafe_pull _ weightCode acceptanceAttr weightAttr (by repeat first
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
                                                                       | apply controlled_letIn) attr_weight weightAttr_mono
      intro n O S x hx y hy
      cases hy
      exact hx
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
namespace Effect
def offerAttr (S : ℕ) (x : Value OfferInput) : Prop := weightAttr S x.1
lemma offerAttr_mono : Attribute.Mono (a:=OfferInput) offerAttr := by intro S T h x hx; exact weightAttr_mono S T h x.1 hx
lemma attr_offerCore : EffectSafe offerCore offerAttr := by
  unfold offerCore
  apply attr_choose _ _ _ offerAttr offerAttr_mono (by have h := controlled_chainCode; repeat first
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
  · exact attr_controlled _ (by repeat first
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
                                  | apply controlled_letIn) _
  · apply attr_letControlled
    · apply attr_preControlled _ bernoulliCode offerAttr offerAttr_mono _ controlled_bernoulli
      apply attrSafe_pull acceptancePrep acceptanceCode offerAttr acceptanceAttr (by unfold acceptancePrep; repeat first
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
        attr_acceptance acceptanceAttr_mono
      intro n O S x hx y hy
      cases hy
      exact hx
    · repeat first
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
        | apply controlled_letIn
def pairOfferAttr (S : ℕ) (x : Value (.prod WeightInput NN)) : Prop := weightAttr S x.1
lemma pairOfferAttr_mono : Attribute.Mono (a:=(.prod WeightInput NN)) pairOfferAttr := by intro S T h x hx; exact weightAttr_mono S T h x.1 hx
lemma attr_offer : EffectSafe offerCode pairOfferAttr := by
  have he := controlled_exchangeSet
  unfold offerCode
  apply attr_precompose _ _ pairOfferAttr offerAttr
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
                                 | apply controlled_letIn) _) attr_offerCore pairOfferAttr_mono offerAttr_mono
  intro n O S x hx y hy
  have hh : x.1=y.1 := Option.some.inj (run_both_parts O _ _ x y hy).1
  change weightAttr S y.1
  rw [←hh]
  exact hx
lemma attr_activeStep : EffectSafe activeStepCode weightAttr := by
  unfold activeStepCode
  apply attr_letIn _ _ weightAttr pairOfferAttr pairOfferAttr_mono
    (attr_controlled _ (by have h := controlled_proposal; repeat first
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
                                                            | apply controlled_letIn) _) attr_offer
  intro S x y hx
  exact hx
lemma attr_step : EffectSafe stepCode weightAttr := by
  unfold stepCode
  apply attr_letIn _ _ weightAttr (fun S x => weightAttr S x.1)
    (fun S T h (x : Value (.prod WeightInput .bool)) hx => weightAttr_mono S T h x.1 hx)
    (attr_controlled _ (by have h := controlled_bernoulli; repeat first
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
                                                             | apply controlled_letIn) _)
  · apply attr_choose _ _ _ _ (fun S T h (x : Value (.prod WeightInput .bool)) hx => weightAttr_mono S T h x.1 hx) (by repeat first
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
    · apply attr_precompose _ _ _ weightAttr (attrSafe_controlled _ (by repeat first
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
                                                                          | apply controlled_letIn) _) attr_activeStep
        (fun S T h (x : Value (.prod WeightInput .bool)) hx => weightAttr_mono S T h x.1 hx) weightAttr_mono
      intro n O S x hx y hy
      cases hy; exact hx
    · exact attr_controlled _ (by repeat first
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
                                    | apply controlled_letIn) _
  · intro S x y hx; exact hx
end Effect

open scoped Classical
lemma width_stateEncode {n : ℕ} (T : Set (Fin n⊕Fin n)) : width (a:=StateData) (stateEncode T)=3*n+1 := by
  rw [width_pair (a:=.word) (b:=.word),width_word,width_word,stateEncode_left_length,stateEncode_right_length]
  omega
lemma width_sampleEncode {n : ℕ} (xs : List (Set (Fin n⊕Fin n))) :
    width (a:=SampleData) (sampleEncode xs)=xs.length*(6*n+4) := by
  induction xs with
  | nil => change width (a:=.list StateData) []=0*(6*n+4); rw [width_nil,Nat.zero_mul]
  | cons x xs ih =>
    change width (a:=.list StateData) (stateEncode x::sampleEncode xs)=_
    rw [width_cons (a:=StateData),width_stateEncode,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
lemma width_observation {n N : ℕ} (v : PhaseSample n N) :
    width (a:=SampleData) (sampleEncode (observedSets n N v))≤(N+1)*(6*n+4) := by
  rw [width_sampleEncode]
  have hl : (observedSets n N v).length=N-1+1 := by
    simp only [observedSets,List.length_map]
    exact FiniteChain.Sample.toList_length v
  rw [hl]
  exact Nat.mul_le_mul_right _ (by omega)
lemma width_history_observed {n N : ℕ} (h : List (PhaseSample n N)) :
    width (a:=HistoryData) (historyEncode (h.map (observedSets n N)))≤h.length*(2*((N+1)*(6*n+4))+2) := by
  unfold historyEncode
  apply (width_list_le _ _ ?_).trans
  · simp only [List.length_map]; rfl
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact width_observation u

open Expression
open Effect
open scoped Classical

structure SamplerModel (n : ℕ) (O : IndependenceOracle n) where
  M₁ : Matroid (Fin n)
  M₂ : Matroid (Fin n)
  exact : ExactOracles M₁ M₂ O
  ground₁ : M₁.E=Set.univ
  ground₂ : M₂.E=Set.univ
  positive : 0<n
  rank : ℕ
  samples : ℕ
  phases : ℕ
namespace SamplerModel
variable {n : ℕ} {O : IndependenceOracle n}
def tau (m : SamplerModel n O) := 20*n^4*(n*(m.phases+1)+2)
def cap (m : SamplerModel n O) := restartCap n m.phases
def Bounded (m : SamplerModel n O) (S : ℕ) : Prop :=
  n≤S ∧ m.rank≤S ∧ m.samples≤S ∧ m.phases≤S ∧ m.cap≤S ∧ m.tau≤S
abbrev Hist (m : SamplerModel n O) := List (PhaseSample n m.samples)
noncomputable def histValue (m : SamplerModel n O) (history : m.Hist) : Value HistoryData :=
  historyEncode (history.map (observedSets n m.samples))
noncomputable def weightContext (m : SamplerModel n O) (h : m.Hist) (j : ℕ) : Value WeightContext :=
  ((m.rank,j),m.histValue h)
noncomputable def weightValue (m : SamplerModel n O) (h : m.Hist) (j : ℕ)
    (x : ChainIndex (pairedSlots n)) : Value WeightInput := (m.weightContext h j,stateEncode x.val)
noncomputable def restartContext (m : SamplerModel n O) (h : m.Hist) : Value RestartContext :=
  ((m.rank,m.histValue h),(m.cap,m.tau))
noncomputable def restartValue (m : SamplerModel n O) (h : m.Hist) (j : ℕ)
    (x : PlainIndex (pairedSlots n)) : Value RestartState := ((m.restartContext h,j),stateEncode x.val.val)
noncomputable def phaseValue (m : SamplerModel n O) (h : m.Hist) : Value PhaseInput :=
  (params n m.rank m.samples m.phases,m.histValue h)
lemma width_histValue (m : SamplerModel n O) (S : ℕ) (hm : m.Bounded S)
    (h : m.Hist) (hh : h.length≤S) : width (m.histValue h)≤20*(S+1)^3 := by
  have he := width_history_observed h
  have hb : h.length*(2*((m.samples+1)*(6*n+4))+2)≤S*(2*((S+1)*(6*S+4))+2) := by
    gcongr
    · exact hm.2.2.1
    · exact hm.1
  exact he.trans (hb.trans (by nlinarith))
lemma width_weightValue (m : SamplerModel n O) (S : ℕ) (hm : m.Bounded S)
    (h : m.Hist) (hh : h.length≤S) (j : ℕ) (hj : j≤S) (x : ChainIndex (pairedSlots n)) :
    width (m.weightValue h j x)≤100*(S+1)^3 := by
  have hr := (bits_length_le_value m.rank).trans hm.2.1
  have hb := (bits_length_le_value j).trans hj
  have hs := width_stateEncode x.val
  have hn := hm.1
  have hh := m.width_histValue S hm h hh
  rw [weightValue,weightContext,width_pair (a:=WeightContext) (b:=StateData),
    width_pair (a:=NN) (b:=HistoryData),width_pair (a:=.nat) (b:=.nat),width_nat,width_nat,hs]
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
lemma width_restartValue (m : SamplerModel n O) (S : ℕ) (hm : m.Bounded S)
    (h : m.Hist) (hh : h.length≤S) (j : ℕ) (hj : j≤S) (x : PlainIndex (pairedSlots n)) :
    width (m.restartValue h j x)≤200*(S+1)^3 := by
  have hr := (bits_length_le_value m.rank).trans hm.2.1
  have hb := (bits_length_le_value j).trans hj
  have hc := (bits_length_le_value m.cap).trans hm.2.2.2.2.1
  have ht := (bits_length_le_value m.tau).trans hm.2.2.2.2.2
  have hs := width_stateEncode x.val.val
  have hn := hm.1
  have hh := m.width_histValue S hm h hh
  rw [restartValue,restartContext,width_pair (a:=.prod RestartContext .nat) (b:=StateData),
    width_pair (a:=RestartContext) (b:=.nat),width_pair (a:=.prod .nat HistoryData) (b:=NN),
    width_pair (a:=.nat) (b:=HistoryData),width_pair (a:=.nat) (b:=.nat),
    width_nat,width_nat,width_nat,width_nat,hs]
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
lemma width_phaseValue (m : SamplerModel n O) (S : ℕ) (hm : m.Bounded S)
    (h : m.Hist) (hh : h.length≤S) : width (m.phaseValue h)≤100*(S+1)^3 := by
  have hn := (bits_length_le_value n).trans hm.1
  have hr := (bits_length_le_value m.rank).trans hm.2.1
  have hs := (bits_length_le_value m.samples).trans hm.2.2.1
  have hl := (bits_length_le_value m.phases).trans hm.2.2.2.1
  have hc := (bits_length_le_value m.cap).trans hm.2.2.2.2.1
  have ht := (bits_length_le_value m.tau).trans hm.2.2.2.2.2
  have hh := m.width_histValue S hm h hh
  rw [phaseValue,width_pair (a:=AlgorithmParams) (b:=HistoryData)]
  rw [params,width_pair (a:=NN) (b:=.prod NN NN),width_pair (a:=NN) (b:=NN),
    width_pair (a:=.nat) (b:=.nat),width_pair (a:=.nat) (b:=.nat),width_pair (a:=.nat) (b:=.nat)]
  simp only [width_nat]
  dsimp only [cap,tau] at hc ht
  have hp : S+1≤(S+1)^3 := Nat.le_self_pow (by decide) _
  omega
end SamplerModel

def sourceWidthPoly (c : ℕ) : SizePolynomial :=
  .mul (.constant c) (.mul (.add .input (.constant 1))
    (.mul (.add .input (.constant 1)) (.add .input (.constant 1))))
lemma eval_sourceWidthPoly (c S : ℕ) : (sourceWidthPoly c).eval S=c*(S+1)^3 := by
  simp only [sourceWidthPoly,SizePolynomial.eval]; ring

def weightScope : OraclePredicate WeightInput := fun n O S z =>
  ∃ (m : SamplerModel n O),m.Bounded S ∧ ∃ h : m.Hist,h.length≤S ∧
    ∃ j,j≤S ∧ ∃ x : ChainIndex (pairedSlots n),z=m.weightValue h j x
lemma weightScope_width : ∀ n O S z,weightScope n O S z → width z≤(sourceWidthPoly 100).eval S := by
  intro n O S z hz
  obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
  rw [eval_sourceWidthPoly]
  exact m.width_weightValue S hm h hh j hj x
namespace Effect
lemma safe_step : OracleSafe stepCode (bankScope weightScope) := by
  apply oracleSafe_effectAttr stepCode weightAttr weightAttr_mono attr_step weightScope
    (sourceWidthPoly 100) weightScope_width
  intro n O S z hz
  obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
  exact ⟨hm.2.1,hj⟩
lemma attr_storedStep : EffectSafe storedStepCode weightAttr := by
  unfold storedStepCode
  apply attr_precompose storedStepPrep stepCode weightAttr weightAttr
    (attrSafe_controlled _ (by unfold storedStepPrep; repeat first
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
                                                        | apply controlled_letIn) _) attr_step weightAttr_mono weightAttr_mono
  intro n O S x hx y hy
  unfold storedStepPrep at hy
  have he := run_both_parts O _ _ x y hy
  have hc := run_both_parts O _ _ x y.1 he.1
  have hp : x.1.1=y.1.1 := Option.some.inj hc.1
  change x.1.1.1≤S ∧ x.1.1.2≤S at hx
  change y.1.1.1≤S ∧ y.1.1.2≤S
  rw [←hp]; exact hx
lemma safe_storedStep : OracleSafe storedStepCode (bankScope weightScope) := by
  apply oracleSafe_effectAttr storedStepCode weightAttr weightAttr_mono attr_storedStep weightScope
    (sourceWidthPoly 100) weightScope_width
  intro n O S z hz
  obtain ⟨m,hm,h,hh,j,hj,x,rfl⟩ := hz
  exact ⟨hm.2.1,hj⟩
end Effect
end MachineCode

namespace DrawTree
lemma all_of_forall {A : Type*} (t : DrawTree A) (P : A → Prop) (h : ∀ x,P x) : All P t := by
  induction t with
  | leaf x => exact h x
  | draw n k ih => exact ih
end DrawTree


