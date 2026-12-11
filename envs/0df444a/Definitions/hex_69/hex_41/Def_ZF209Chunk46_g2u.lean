-- Prove2me | Definitions.hex_69.hex_41.Def_ZF209Chunk46_g2u
-- name    : ZF209Chunk46_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:11:44.97816+00:00
-- url     : https://prove2.me/theorems/6941f594-da2f-517a-8a83-e138ea24d078
-- title:
--   ZF209Chunk46_g2u
-- statement:
--   ZF209Chunk46_g2u is a chunk in the ZF209 development, the 46 successor importing only the published Def_ZF209Chunk45_g2u and AesopInit modules. It contains the arithmetic translation, equations, well-formedness, commutation, substitution, and transport units for the first-order arithmetic bootstrapping syntax.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_e7.hex_9c.Def_ZF209Chunk45_g2u

set_option autoImplicit false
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
/-! unit: Internal.Arith.Translate (from ProofSources/Internal/Arith/Translate.lean) -/
section
/-! # The formula translation `J`

`J ι ε n p` translates an internal ℒₒᵣ formula with `n` bound variables in scope at
the marker `ε`. Under each binder `n` grows by one and `ε` is shifted. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The graph function `(n, t) ↦ G n t`. -/
noncomputable def GDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 :=
  ((Graph.blueprint ι).result ℒₒᵣ).rew (Rew.subst ![#0, #3, #2, #1])

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- The relation template for an ℒₒᵣ relation index. -/
noncomputable def relT (R : V) : V := if R = eqIndex then (tq ι.eq : V) else (tq ι.lt : V)

/-- An atom: `∃∃ (G t₀ [#1] ∧ G t₁ [#0] ∧ R(e, #1, #0))`. -/
noncomputable def atomJ (ε n R t₀ t₁ : V) : V :=
  ^∃ ^∃ ((subst ℒₛₑₜ (^#1 ∷ bv2 n) (G ι ε n t₀) ^⋏ subst ℒₛₑₜ (^#0 ∷ bv2 n) (G ι ε n t₁)) ^⋏
    subst ℒₛₑₜ (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ 0) (relT ι R))

instance G_defined : 𝚺ᴬ₁-Function₃ (fun ε n t : V => G ι ε n t) via GDef ι := .mk fun v => by
  have h := (Graph.construction ι (V := V)).result_defined (L := ℒₒᵣ) |>.iff
    (v := ![v 0, v 3, v 2, v 1])
  have e : (fun i : Fin 2 => (![v 0, v 3, v 2, v 1] : Fin 4 → V) i.succ.succ) = ![v 2, v 1] := by
    funext i; match i with | 0 => rfl | 1 => rfl
  simp only [GDef, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_rew,
    Function.comp_def]
  simpa [G, e, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

instance G_definable : 𝚺ᴬ₁-Function₃ (G ι : V → V → V → V) := (G_defined ι).to_definable
instance G_definable' (Γ m) : Γᴬ_[m + 1]-Function₃ (G ι : V → V → V → V) :=
  (G_definable ι).of_sigmaOne

end

noncomputable def atomJDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((GDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((GDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bv2Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 13), (FFL.FirstOrder.Semiterm.numeral eqIndex)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral (tq ι.eq))])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 13), (FFL.FirstOrder.Semiterm.numeral eqIndex)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral (tq ι.lt))]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 19) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))))))))))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

lemma atomJ_defined : 𝚺ᴬ₁-Function₅ (atomJ ι : V → V → V → V → V → V) via atomJDef ι :=
  .mk fun v => by
    by_cases h : v 3 = eqIndex <;>
      simp [atomJDef, atomJ, relT, h, (G_defined (V := V) ι).iff, bv2_defined.iff,
        subst.defined.iff, bs_defined.iff, numeral_eq_natCast]

end

namespace JRec

noncomputable def blueprint (ι : Interp) : UformulaRec1.Blueprint where
  rel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) ((atomJDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
  nrel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((atomJDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))) ((negGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))
  verum := .mkSigma (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  falsum := .mkSigma (qqFalsumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))
  and := .mkSigma (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  or := .mkSigma (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((unDef (tq ι.dom)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((negGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((unDef (tq ι.dom)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
  allChanges := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))
  exsChanges := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

noncomputable def construction : UformulaRec1.Construction V (blueprint ι) where
  rel q _ R v := atomJ ι (π₂ q) (π₁ q) R v.[0] v.[1]
  nrel q _ R v := neg ℒₛₑₜ (atomJ ι (π₂ q) (π₁ q) R v.[0] v.[1])
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ y₁ y₂ := y₁ ^⋏ y₂
  or _ _ _ y₁ y₂ := y₁ ^⋎ y₂
  all q _ ys := ^∀ (neg ℒₛₑₜ (un (tq ι.dom) (bs (π₂ q)) ^#0) ^⋎ ys.[0])
  exs q _ ys := ^∃ (un (tq ι.dom) (bs (π₂ q)) ^#0 ^⋏ ys.[0])
  allChanges q _ := (pair (π₁ q + 1) (bs (π₂ q)))
  exsChanges q _ := (pair (π₁ q + 1) (bs (π₂ q)))
  rel_defined := .mk fun v => by simp [blueprint, (atomJ_defined (V := V) ι).iff]
  nrel_defined := .mk fun v => by
    simp [blueprint, (atomJ_defined (V := V) ι).iff, neg.defined.iff]
  verum_defined := .mk fun v => by simp [blueprint]
  falsum_defined := .mk fun v => by simp [blueprint]
  and_defined := .mk fun v => by simp [blueprint]
  or_defined := .mk fun v => by simp [blueprint]
  all_defined := .mk fun v => by
    simp [blueprint, neg.defined.iff, (un_defined (V := V) _).iff, bs_defined.iff,
      numeral_eq_natCast]
  exs_defined := .mk fun v => by
    simp [blueprint, (un_defined (V := V) _).iff, bs_defined.iff, numeral_eq_natCast]
  allChanges_defined := .mk fun v => by simp [blueprint, bs_defined.iff]
  exChanges_defined := .mk fun v => by simp [blueprint, bs_defined.iff]

end JRec

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- The translation of a formula with `n` bound variables in scope, at marker `ε`. -/
noncomputable def J (ε n p : V) : V := (JRec.construction ι).result ℒₒᵣ (pair (n) (ε)) p

noncomputable def JDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (((JRec.blueprint ι).result ℒₒᵣ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))))

instance J_defined : 𝚺ᴬ₁-Function₃ (J ι : V → V → V → V) via JDef ι := .mk fun v => by
  simp [JDef, J, (JRec.construction ι).result_defined (L := ℒₒᵣ) |>.iff]

instance J_definable : 𝚺ᴬ₁-Function₃ (J ι : V → V → V → V) := (J_defined ι).to_definable

instance J_definable' (Γ m) : Γᴬ_[m + 1]-Function₃ (J ι : V → V → V → V) :=
  (J_definable ι).of_sigmaOne

variable {ι}

@[simp] lemma J_rel {ε n k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    J ι ε n (^rel k R v) = atomJ ι ε n R v.[0] v.[1] := by
  simp [J, hR, hv, JRec.construction]

@[simp] lemma J_nrel {ε n k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    J ι ε n (^nrel k R v) = neg ℒₛₑₜ (atomJ ι ε n R v.[0] v.[1]) := by
  simp [J, hR, hv, JRec.construction]

@[simp] lemma J_verum (ε n : V) : J ι ε n ^⊤ = ^⊤ := by simp [J, JRec.construction]
@[simp] lemma J_falsum (ε n : V) : J ι ε n ^⊥ = ^⊥ := by simp [J, JRec.construction]

@[simp] lemma J_and {ε n p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    J ι ε n (p ^⋏ q) = J ι ε n p ^⋏ J ι ε n q := by simp [J, hp, hq, JRec.construction]

@[simp] lemma J_or {ε n p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    J ι ε n (p ^⋎ q) = J ι ε n p ^⋎ J ι ε n q := by simp [J, hp, hq, JRec.construction]

@[simp] lemma J_all {ε n p : V} (hp : IsUFormula ℒₒᵣ p) :
    J ι ε n (^∀ p) = ^∀ (neg ℒₛₑₜ (un (tq ι.dom) (bs ε) ^#0) ^⋎ J ι (bs ε) (n + 1) p) := by
  simp [J, hp, JRec.construction]

@[simp] lemma J_exs {ε n p : V} (hp : IsUFormula ℒₒᵣ p) :
    J ι ε n (^∃ p) = ^∃ (un (tq ι.dom) (bs ε) ^#0 ^⋏ J ι (bs ε) (n + 1) p) := by
  simp [J, hp, JRec.construction]

end

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Equations (from ProofSources/Internal/Arith/Equations.lean) -/
section
/-! # Code equations for the arithmetic translation

Consecutive-variable vectors, well-formedness of graphs and translations, and the
facts that the translation commutes with negation and with the shift of free
variables. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Consecutive variables -/

lemma idv_spec : ∀ n : V, IsSemitermVec ℒₛₑₜ n n (idv n) ∧ ∀ i < n, (idv n).[i] = ^#i := by
  intro n
  induction n using ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · simp
  · rename_i n ih
    refine ⟨by simpa using ih.1.qVec, ?_⟩
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [qVec]
    · have hi' : i < n := by simpa using hi
      simp [qVec, ih.1.lh, nth_termBShiftVec ih.1.isUTerm hi', ih.2 i hi']

lemma idv_semitermVec (n : V) : IsSemitermVec ℒₛₑₜ n n (idv n) := (idv_spec n).1
@[simp] lemma nth_idv {n i : V} (hi : i < n) : (idv n).[i] = ^#i := (idv_spec n).2 i hi
@[simp] lemma len_idv (n : V) : len (idv n) = n := (idv_semitermVec n).lh

lemma bv2_semitermVec (n : V) : IsSemitermVec ℒₛₑₜ n (n + 2) (bv2 n) := by
  have := (idv_semitermVec n).termBShiftVec.termBShiftVec
  simpa [bv2, add_assoc, one_add_one_eq_two] using this

lemma bv3_semitermVec (n : V) : IsSemitermVec ℒₛₑₜ n (n + 3) (bv3 n) := by
  have := (bv2_semitermVec n).termBShiftVec
  simpa [bv3, add_assoc, show (2 : V) + 1 = 3 by norm_num] using this

@[simp] lemma nth_bv2 {n i : V} (hi : i < n) : (bv2 n).[i] = ^#(i + 2) := by
  have h := idv_semitermVec n
  simp [bv2, nth_termBShiftVec h.termBShiftVec.isUTerm hi, nth_termBShiftVec h.isUTerm hi,
    nth_idv hi, add_assoc, one_add_one_eq_two]

@[simp] lemma nth_bv3 {n i : V} (hi : i < n) : (bv3 n).[i] = ^#(i + 3) := by
  have h := bv2_semitermVec n
  simp [bv3, nth_termBShiftVec h.isUTerm hi, nth_bv2 hi, add_assoc,
    show (2 : V) + 1 = 3 by norm_num]

@[simp] lemma len_bv2 (n : V) : len (bv2 n) = n := (bv2_semitermVec n).lh
@[simp] lemma len_bv3 (n : V) : len (bv3 n) = n := (bv3_semitermVec n).lh

/-! ## Templates -/

lemma semiformula_mono {n m p : V} (h : IsSemiformula ℒₛₑₜ n p) (hnm : n ≤ m) :
    IsSemiformula ℒₛₑₜ m p := ⟨h.isUFormula, le_trans h.bv_le hnm⟩

lemma tq_semiformula {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : IsSemiformula ℒₛₑₜ (k : V) (tq φ : V) := by
  rw [tq_eq]; simp

@[simp] lemma shift_tq {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : shift ℒₛₑₜ (tq φ : V) = (tq φ : V) := by
  rw [tq_eq, Sentence.quote_def, ← Semiformula.quote_shift]
  congr 1
  unfold Rewriting.emb Rewriting.shift
  rw [← TransitiveRewriting.comp_app]; congr 2
  ext x <;> simp

lemma lor_func_cases {k f : V} (h : (ℒₒᵣ).IsFunc k f) :
    (k = 0 ∧ f = zeroIndex) ∨ (k = 0 ∧ f = oneIndex) ∨ (k = 2 ∧ f = addIndex) ∨
      (k = 2 ∧ f = mulIndex) := by
  have e₀ : (⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ : V) = zeroIndex := rfl
  have e₁ : (⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ : V) = oneIndex := rfl
  have e₂ : (⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ : V) = addIndex := rfl
  have e₃ : (⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ : V) = mulIndex := rfl
  simpa [isFunc_iff_LOR, e₀, e₁, e₂, e₃] using h

lemma vec2_eq' {v : V} (h : len v = 2) : v.[0] ∷ v.[1] ∷ 0 = v := by
  apply nth_ext' 2 (by simp [one_add_one_eq_two]) h
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · exfalso; have : i + 1 + 1 < 2 := hi; simp [← one_add_one_eq_two] at this

/-! ## Graph equations -/

section
variable (ι : Interp)

lemma G_func2 {ε n s t : V} (g : V) (hg : (ℒₒᵣ).IsFunc 2 g) (hs : IsUTerm ℒₒᵣ s)
    (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (^func 2 g (s ∷ t ∷ (0 : V))) =
      funcG ι ε n 2 g (G ι ε n s ∷ G ι ε n t ∷ (0 : V)) := by
  have hv : IsUTermVec ℒₒᵣ 2 (s ∷ t ∷ (0 : V)) := by simp [hs, ht]
  rw [G, (Graph.construction ι).result_func' hg hv]
  have h2 : (2 : V) = 1 + 1 := one_add_one_eq_two.symm
  have hv1 : IsUTermVec ℒₒᵣ 1 (t ∷ (0 : V)) := by
    simpa using (show IsUTermVec ℒₒᵣ (0 + 1) (t ∷ (0 : V)) from
      (show IsUTermVec ℒₒᵣ 0 (0 : V) by simp).adjoin ht)
  have e : (Graph.construction ι).resultVec ℒₒᵣ ![n, ε] 2 (s ∷ t ∷ (0 : V)) =
      G ι ε n s ∷ G ι ε n t ∷ (0 : V) := by
    rw [h2, (Graph.construction ι).resultVec_cons ℒₒᵣ _ (by simpa using hv1) hs]
    have e1 := (Graph.construction ι).resultVec_cons ℒₒᵣ ![n, ε]
      (show IsUTermVec ℒₒᵣ 0 (0 : V) by simp) ht
    simp only [zero_add] at e1
    rw [e1]; simp [G]
  rw [e]; rfl

lemma G_add {ε n s t : V} (hs : IsUTerm ℒₒᵣ s) (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (s ^+ t) = binG (tq ι.add) ε n (G ι ε n s) (G ι ε n t) := by
  unfold qqAdd
  rw [G_func2 ι _ (by simp) hs ht]
  simp [funcG]

lemma G_mul {ε n s t : V} (hs : IsUTerm ℒₒᵣ s) (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (s ^* t) = binG (tq ι.mul) ε n (G ι ε n s) (G ι ε n t) := by
  unfold qqMul
  rw [G_func2 ι _ (by simp) hs ht]
  simp [funcG, addIndex_ne_mulIndex.symm]

lemma G_zero (ε n : V) : G ι ε n (𝟎 : V) = un (tq ι.zero) (bs ε) ^#0 := by
  rw [qqZero_eq_qqFunc, G, (Graph.construction ι).result_func' (by simp) (by simp)]
  show funcG ι ε n 0 _ _ = _
  simp [funcG]

lemma G_one (ε n : V) : G ι ε n (𝟏 : V) = un (tq ι.one) (bs ε) ^#0 := by
  rw [qqOne_eq_qqFunc, G, (Graph.construction ι).result_func' (by simp) (by simp)]
  show funcG ι ε n 0 _ _ = _
  simp [funcG, zeroIndex_ne_oneIndex.symm]

/-- Every ℒₒᵣ term is a variable, a constant, a sum or a product. -/
lemma lor_term_cases {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    (∃ z < n, t = ^#z) ∨ (∃ x, t = ^&x) ∨ t = 𝟎 ∨ t = 𝟏 ∨
      (∃ a b, IsSemiterm ℒₒᵣ n a ∧ IsSemiterm ℒₒᵣ n b ∧ t = a ^+ b) ∨
      (∃ a b, IsSemiterm ℒₒᵣ n a ∧ IsSemiterm ℒₒᵣ n b ∧ t = a ^* b) := by
  rcases IsSemiterm.case_iff.mp ht with h | h | ⟨k, f, v, hf, hv, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; left; rw [qqZero_eq_qqFunc]; simp [show v = 0 by simpa using hv]
    · right; right; right; left; rw [qqOne_eq_qqFunc]; simp [show v = 0 by simpa using hv]
    · right; right; right; right; left
      refine ⟨v.[0], v.[1], hv.nth (by simp), hv.nth (by simp), ?_⟩
      unfold qqAdd; rw [vec2_eq' hv.lh]
    · right; right; right; right; right
      refine ⟨v.[0], v.[1], hv.nth (by simp), hv.nth (by simp), ?_⟩
      unfold qqMul; rw [vec2_eq' hv.lh]

end

lemma zero_lt_three' : (0 : V) < 3 := by
  rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]; simp
lemma one_lt_three' : (1 : V) < 3 := by
  rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp
lemma two_lt_three' : (2 : V) < 3 := by
  rw [show (3 : V) = 2 + 1 by norm_num]; exact lt_add_one 2
lemma zero_lt_two' : (0 : V) < 2 := by simp

lemma lt_add_three {n a : V} (ha : a < 3) : a < n + 1 + 1 + 1 :=
  lt_of_lt_of_le ha (by
    rw [show n + 1 + 1 + 1 = n + 3 by rw [add_assoc, add_assoc]; norm_num]
    exact le_add_of_nonneg_left (by simp))

lemma lt_add_two {n a : V} (ha : a < 2) : a < n + 1 + 1 :=
  lt_of_lt_of_le ha (by
    rw [show n + 1 + 1 = n + 2 by rw [add_assoc, one_add_one_eq_two]]
    exact le_add_of_nonneg_left (by simp))

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.WellFormed (from ProofSources/Internal/Arith/WellFormed.lean) -/
section
/-! # Well-formedness, negation and shift for the arithmetic translation -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

lemma tq_semiformula' {k : ℕ} (φ : Semisentence ℒₛₑₜ k) {m : V} (h : (k : V) ≤ m) :
    IsSemiformula ℒₛₑₜ m (tq φ : V) := semiformula_mono (tq_semiformula φ) h

lemma eqAt_semiformula {m ε a b : V} (he : IsSemiterm ℒₛₑₜ m ε) (ha : IsSemiterm ℒₛₑₜ m a)
    (hb : IsSemiterm ℒₛₑₜ m b) : IsSemiformula ℒₛₑₜ m (eqAt ι ε a b) := by
  have h3 : IsSemiformula ℒₛₑₜ 3 (tq ι.eq : V) := by simpa using tq_semiformula (V := V) ι.eq
  exact h3.subst (m := m) (by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    simp [he, ha, hb])

lemma un_semiformula (φ : Semisentence ℒₛₑₜ 2) {m ε a : V} (he : IsSemiterm ℒₛₑₜ m ε)
    (ha : IsSemiterm ℒₛₑₜ m a) : IsSemiformula ℒₛₑₜ m (un (tq φ) ε a) := by
  have h2 : IsSemiformula ℒₛₑₜ 2 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  exact h2.subst (m := m) (by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    simp [he, ha])

lemma bs_semiterm {n ε : V} (he : IsSemiterm ℒₛₑₜ n ε) : IsSemiterm ℒₛₑₜ (n + 1) (bs ε) :=
  he.termBShift

lemma vec_bvar_cons {n m a w : V} (ha : a < m) (hw : IsSemitermVec ℒₛₑₜ n m w) :
    IsSemitermVec ℒₛₑₜ (n + 1) m (^#a ∷ w) := IsSemitermVec.cons_iff.mpr ⟨by simp [ha], hw⟩

lemma binG_semiformula (φ : Semisentence ℒₛₑₜ 4) {ε n a b : V} (he : IsSemiterm ℒₛₑₜ n ε)
    (ha : IsSemiformula ℒₛₑₜ (n + 1) a) (hb : IsSemiformula ℒₛₑₜ (n + 1) b) :
    IsSemiformula ℒₛₑₜ (n + 1) (binG (tq φ) ε n a b) := by
  have h4 : IsSemiformula ℒₛₑₜ 4 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hv := bv3_semitermVec n
  have e : n + 1 + 1 + 1 = n + 3 := by rw [add_assoc, add_assoc]; norm_num
  have l : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1 + 1) (^#1 ∷ bv3 n) :=
    vec_bvar_cons (lt_add_three one_lt_three') (by rw [e]; exact hv)
  have r : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1 + 1) (^#0 ∷ bv3 n) :=
    vec_bvar_cons (lt_add_three zero_lt_three') (by rw [e]; exact hv)
  have o : IsSemitermVec ℒₛₑₜ 4 (n + 1 + 1 + 1) (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (4 : V) = 0 + 1 + 1 + 1 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨bs_semiterm (bs_semiterm (bs_semiterm he)),
      vec_bvar_cons (lt_add_three one_lt_three') (vec_bvar_cons (lt_add_three zero_lt_three')
      (vec_bvar_cons (lt_add_three two_lt_three') (by simp)))⟩
  simp only [binG, IsSemiformula.exs, IsSemiformula.and]
  exact ⟨⟨ha.subst l, hb.subst r⟩, h4.subst o⟩

lemma G_semiformula {ε n : V} (he : IsSemiterm ℒₛₑₜ n ε) :
    ∀ t, IsSemiterm ℒₒᵣ n t → IsSemiformula ℒₛₑₜ (n + 1) (G ι ε n t) := by
  refine IsSemiterm.induction 𝚷 (P := fun t => IsSemiformula ℒₛₑₜ (n + 1) (G ι ε n t)) ?_ ?_ ?_ ?_
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz
    simp only [G_bvar]
    exact eqAt_semiformula ι (bs_semiterm he) (by simp) (by simp [hz])
  · intro x
    simp only [G_fvar]
    exact eqAt_semiformula ι (bs_semiterm he) (by simp) (by simp)
  · intro k f v hf hv ih
    rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (zeroIndex : V) 0 : V) = 𝟎 by rw [qqZero_eq_qqFunc], G_zero]
      exact un_semiformula ι.zero (bs_semiterm he) (by simp)
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (oneIndex : V) 0 : V) = 𝟏 by rw [qqOne_eq_qqFunc], G_one]
      exact un_semiformula ι.one (bs_semiterm he) (by simp)
    · rw [← vec2_eq' hv.lh, show (^func (2 : V) (addIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^+ v.[1] by rfl, G_add ι (hv.nth (by simp)).isUTerm (hv.nth (by simp)).isUTerm]
      exact binG_semiformula ι.add he (ih 0 (by simp)) (ih 1 (by simp))
    · rw [← vec2_eq' hv.lh, show (^func (2 : V) (mulIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^* v.[1] by rfl, G_mul ι (hv.nth (by simp)).isUTerm (hv.nth (by simp)).isUTerm]
      exact binG_semiformula ι.mul he (ih 0 (by simp)) (ih 1 (by simp))

lemma relT_semiformula (R : V) {m : V} (hm : 3 ≤ m) : IsSemiformula ℒₛₑₜ m (relT ι R) := by
  unfold relT; split
  · exact tq_semiformula' ι.eq (by simpa using hm)
  · exact tq_semiformula' ι.lt (by simpa using hm)

lemma atomJ_semiformula {ε n R t₀ t₁ : V} (he : IsSemiterm ℒₛₑₜ n ε)
    (h₀ : IsSemiterm ℒₒᵣ n t₀) (h₁ : IsSemiterm ℒₒᵣ n t₁) :
    IsSemiformula ℒₛₑₜ n (atomJ ι ε n R t₀ t₁) := by
  have hv := bv2_semitermVec n
  have e : n + 1 + 1 = n + 2 := by rw [add_assoc, one_add_one_eq_two]
  have l : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1) (^#1 ∷ bv2 n) :=
    vec_bvar_cons (lt_add_two one_lt_two) (by rw [e]; exact hv)
  have r : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1) (^#0 ∷ bv2 n) :=
    vec_bvar_cons (lt_add_two zero_lt_two') (by rw [e]; exact hv)
  have o : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1) (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨bs_semiterm (bs_semiterm he),
      vec_bvar_cons (lt_add_two one_lt_two) (vec_bvar_cons (lt_add_two zero_lt_two') (by simp))⟩
  have hR : IsSemiformula ℒₛₑₜ 3 (relT ι R) := relT_semiformula ι R le_rfl
  simp only [atomJ, IsSemiformula.exs, IsSemiformula.and]
  exact ⟨⟨(G_semiformula ι he t₀ h₀).subst l, (G_semiformula ι he t₁ h₁).subst r⟩, hR.subst o⟩

lemma rel_two_lor {k R : V} (h : (ℒₒᵣ).IsRel k R) : k = 2 := by
  have := isRel_iff_LOR.mp h
  rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem J_semiformula : ∀ n p : V, IsSemiformula ℒₒᵣ n p →
    ∀ ε, IsSemiterm ℒₛₑₜ n ε → IsSemiformula ℒₛₑₜ n (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷
    (P := fun n p => ∀ ε, IsSemiterm ℒₛₑₜ n ε → IsSemiformula ℒₛₑₜ n (J ι ε n p))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    simp only [J_rel hr hv.isUTerm]
    exact atomJ_semiformula ι he (hv.nth (by simp)) (hv.nth (by simp))
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    simp only [J_nrel hr hv.isUTerm, IsSemiformula.neg_iff]
    exact atomJ_semiformula ι he (hv.nth (by simp)) (hv.nth (by simp))
  · intro n ε _; simp
  · intro n ε _; simp
  · intro n p q hp hq ihp ihq ε he
    simp [J_and hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he]
  · intro n p q hp hq ihp ihq ε he
    simp [J_or hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he]
  · intro n p hp ih ε he
    simp only [J_all hp.isUFormula, IsSemiformula.all, IsSemiformula.or, IsSemiformula.neg_iff]
    exact ⟨un_semiformula ι.dom (bs_semiterm he) (by simp), ih _ (bs_semiterm he)⟩
  · intro n p hp ih ε he
    simp only [J_exs hp.isUFormula, IsSemiformula.exs, IsSemiformula.and]
    exact ⟨un_semiformula ι.dom (bs_semiterm he) (by simp), ih _ (bs_semiterm he)⟩

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Commute (from ProofSources/Internal/Arith/Commute.lean) -/
section
/-! # The arithmetic translation commutes with negation and shift -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-! ## Negation -/

theorem J_neg : ∀ n p : V, IsSemiformula ℒₒᵣ n p → ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    J ι ε n (neg ℒₒᵣ p) = neg ℒₛₑₜ (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    J ι ε n (neg ℒₒᵣ p) = neg ℒₛₑₜ (J ι ε n p))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv ε he
    simp [hr, hv.isUTerm]
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have ha := (atomJ_semiformula ι (R := r) he (hv.nth zero_lt_two') (hv.nth one_lt_two)).isUFormula
    simp [hr, hv.isUTerm, ha]
  · intro n ε _; simp
  · intro n ε _; simp
  · intro n p q hp hq ihp ihq ε he
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp ε he, ihq ε he,
      (J_semiformula ι n p hp ε he).isUFormula, (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p q hp hq ihp ihq ε he
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp ε he, ihq ε he,
      (J_semiformula ι n p hp ε he).isUFormula, (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p hp ih ε he
    have hd := (un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)).isUFormula
    simp [hp.isUFormula, hp.isUFormula.neg, ih _ (bs_semiterm he), hd,
      (J_semiformula ι _ p hp _ (bs_semiterm he)).isUFormula]
  · intro n p hp ih ε he
    have hd := (un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)).isUFormula
    simp [hp.isUFormula, hp.isUFormula.neg, ih _ (bs_semiterm he), hd,
      (J_semiformula ι _ p hp _ (bs_semiterm he)).isUFormula]

/-! ## Shift -/

lemma termShiftVec_of_bvars {k w : V} (hw : IsUTermVec ℒₛₑₜ k w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) : termShiftVec ℒₛₑₜ k w = w := by
  apply nth_ext' k (by simp [hw]) hw.lh.symm
  intro i hi
  obtain ⟨z, hz⟩ := h i hi
  rw [nth_termShiftVec hw hi, hz]; simp

lemma bvars_cons {k z w : V} (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    ∀ i < k + 1, ∃ z', (^#z ∷ w).[i] = ^#z' := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact ⟨z, by simp⟩
  · simpa using h i (by simpa using hi)

lemma bv3_bvars (n : V) : ∀ i < n, ∃ z, (bv3 n).[i] = ^#z := fun _ hi => ⟨_, nth_bv3 hi⟩
lemma bv2_bvars (n : V) : ∀ i < n, ∃ z, (bv2 n).[i] = ^#z := fun _ hi => ⟨_, nth_bv2 hi⟩

lemma shift_subst_bvars {k m w p : V} (hp : IsSemiformula ℒₛₑₜ k p) (hw : IsSemitermVec ℒₛₑₜ k m w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    shift ℒₛₑₜ (subst ℒₛₑₜ w p) = subst ℒₛₑₜ w (shift ℒₛₑₜ p) := by
  rw [shift_substs hp hw, termShiftVec_of_bvars hw.isUTerm h]

lemma termShiftVec_cons_bvars {k t w : V} (ht : IsUTerm ℒₛₑₜ t) (hw : IsUTermVec ℒₛₑₜ k w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    termShiftVec ℒₛₑₜ (k + 1) (t ∷ w) = termShift ℒₛₑₜ t ∷ w := by
  rw [termShiftVec_cons ht hw, termShiftVec_of_bvars hw h]

lemma shift_bs {n ε : V} (he : IsSemiterm ℒₛₑₜ n ε) :
    termShift ℒₛₑₜ (bs ε) = bs (termShift ℒₛₑₜ ε) := (termBShift_termShift he).symm

lemma bs_shift_semiterm {n ε : V} (he : IsSemiterm ℒₛₑₜ n ε) :
    IsSemiterm ℒₛₑₜ n (termShift ℒₛₑₜ ε) := he.termShift

lemma shift_binG (φ : Semisentence ℒₛₑₜ 4) {ε n a b : V} (he : IsSemiterm ℒₛₑₜ n ε)
    (ha : IsSemiformula ℒₛₑₜ (n + 1) a) (hb : IsSemiformula ℒₛₑₜ (n + 1) b) :
    shift ℒₛₑₜ (binG (tq φ) ε n a b) =
      binG (tq φ) (termShift ℒₛₑₜ ε) n (shift ℒₛₑₜ a) (shift ℒₛₑₜ b) := by
  have h4 : IsSemiformula ℒₛₑₜ 4 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hv := bv3_semitermVec n
  have e : n + 1 + 1 + 1 = n + 3 := by rw [add_assoc, add_assoc]; norm_num
  have l : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1 + 1) (^#1 ∷ bv3 n) :=
    vec_bvar_cons (lt_add_three one_lt_three') (by rw [e]; exact hv)
  have r : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1 + 1) (^#0 ∷ bv3 n) :=
    vec_bvar_cons (lt_add_three zero_lt_three') (by rw [e]; exact hv)
  have he3 := bs_semiterm (bs_semiterm (bs_semiterm he))
  have o₃ : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1 + 1) (^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact vec_bvar_cons (lt_add_three one_lt_three') (vec_bvar_cons (lt_add_three zero_lt_three')
      (vec_bvar_cons (lt_add_three two_lt_three') (by simp)))
  have o : IsSemitermVec ℒₛₑₜ 4 (n + 1 + 1 + 1) (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (4 : V) = 3 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he3, o₃⟩
  have bl := bvars_cons (z := 1) (bv3_bvars n)
  have br := bvars_cons (z := 0) (bv3_bvars n)
  have bo : ∀ i < 3, ∃ z, (^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)).[i] = ^#z := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact bvars_cons (bvars_cons (bvars_cons (fun i hi => by simp at hi)))
  have hsa := (ha.subst l).isUFormula
  have hsb := (hb.subst r).isUFormula
  have hso := (h4.subst o).isUFormula
  simp only [binG]
  rw [shift_exs (by simp [hsa, hsb, hso]), shift_exs (by simp [hsa, hsb, hso]),
    shift_and (by simp [hsa, hsb]) hso, shift_and hsa hsb, shift_subst_bvars ha l bl,
    shift_subst_bvars hb r br, shift_substs h4 o, shift_tq,
    show (4 : V) = 3 + 1 by norm_num, termShiftVec_cons_bvars he3.isUTerm o₃.isUTerm bo,
    shift_bs (bs_semiterm (bs_semiterm he)), shift_bs (bs_semiterm he), shift_bs he]

lemma shift_eqAt {m ε a b : V} (he : IsSemiterm ℒₛₑₜ m ε) (ha : IsSemiterm ℒₛₑₜ m a)
    (hb : IsSemiterm ℒₛₑₜ m b) :
    shift ℒₛₑₜ (eqAt ι ε a b) =
      eqAt ι (termShift ℒₛₑₜ ε) (termShift ℒₛₑₜ a) (termShift ℒₛₑₜ b) := by
  have h3 : IsSemiformula ℒₛₑₜ 3 (tq ι.eq : V) := by simpa using tq_semiformula (V := V) ι.eq
  have hw : IsSemitermVec ℒₛₑₜ 3 m (ε ∷ a ∷ b ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]; simp [he, ha, hb]
  have hw2 : IsUTermVec ℒₛₑₜ 2 (a ∷ b ∷ (0 : V)) := by simp [ha.isUTerm, hb.isUTerm]
  unfold eqAt
  rw [shift_substs h3 hw, shift_tq, show (3 : V) = 2 + 1 by norm_num,
    termShiftVec_cons he.isUTerm hw2, termShiftVec_cons₂ ha.isUTerm hb.isUTerm]

lemma shift_un (φ : Semisentence ℒₛₑₜ 2) {m ε a : V} (he : IsSemiterm ℒₛₑₜ m ε)
    (ha : IsSemiterm ℒₛₑₜ m a) :
    shift ℒₛₑₜ (un (tq φ) ε a) = un (tq φ) (termShift ℒₛₑₜ ε) (termShift ℒₛₑₜ a) := by
  have h2 : IsSemiformula ℒₛₑₜ 2 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hw : IsSemitermVec ℒₛₑₜ 2 m (ε ∷ a ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]; simp [he, ha]
  unfold un
  rw [shift_substs h2 hw, shift_tq, termShiftVec_cons₂ he.isUTerm ha.isUTerm]

lemma termShift_add {a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termShift ℒₒᵣ (a ^+ b) = termShift ℒₒᵣ a ^+ termShift ℒₒᵣ b := by
  unfold qqAdd
  rw [termShift_func (by simp) (by simp [ha, hb]), termShiftVec_cons₂ ha hb]

lemma termShift_mul {a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termShift ℒₒᵣ (a ^* b) = termShift ℒₒᵣ a ^* termShift ℒₒᵣ b := by
  unfold qqMul
  rw [termShift_func (by simp) (by simp [ha, hb]), termShiftVec_cons₂ ha hb]

lemma termShift_zero : termShift ℒₒᵣ (𝟎 : V) = 𝟎 := by
  rw [qqZero_eq_qqFunc, termShift_func (by simp) (by simp)]; simp

lemma termShift_one : termShift ℒₒᵣ (𝟏 : V) = 𝟏 := by
  rw [qqOne_eq_qqFunc, termShift_func (by simp) (by simp)]; simp

lemma shift_G {ε n : V} (he : IsSemiterm ℒₛₑₜ n ε) : ∀ t, IsSemiterm ℒₒᵣ n t →
    shift ℒₛₑₜ (G ι ε n t) = G ι (termShift ℒₛₑₜ ε) n (termShift ℒₒᵣ t) := by
  refine IsSemiterm.induction 𝚷
    (P := fun t => shift ℒₛₑₜ (G ι ε n t) = G ι (termShift ℒₛₑₜ ε) n (termShift ℒₒᵣ t)) ?_ ?_ ?_ ?_
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz
    simp [shift_eqAt ι (m := n + 1) (a := ^#0) (b := ^#(z + 1)) (bs_semiterm he) (by simp)
      (by simp [hz]), shift_bs he]
  · intro x
    simp [shift_eqAt ι (m := n + 1) (a := ^#0) (b := ^&x) (bs_semiterm he) (by simp) (by simp),
      shift_bs he]
  · intro k f v hf hv ih
    rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (zeroIndex : V) 0 : V) = 𝟎 by rw [qqZero_eq_qqFunc], G_zero,
        termShift_zero, G_zero, shift_un ι.zero (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0
          by simp), shift_bs he]
      simp
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (oneIndex : V) 0 : V) = 𝟏 by rw [qqOne_eq_qqFunc], G_one,
        termShift_one, G_one, shift_un ι.one (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0
          by simp), shift_bs he]
      simp
    · have h0 := hv.nth zero_lt_two'
      have h1 := hv.nth one_lt_two
      rw [← vec2_eq' hv.lh, show (^func (2 : V) (addIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^+ v.[1] by rfl, G_add ι h0.isUTerm h1.isUTerm, termShift_add h0.isUTerm h1.isUTerm,
        G_add ι h0.isUTerm.termShift h1.isUTerm.termShift,
        shift_binG ι.add he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1),
        ih 0 zero_lt_two', ih 1 one_lt_two]
    · have h0 := hv.nth zero_lt_two'
      have h1 := hv.nth one_lt_two
      rw [← vec2_eq' hv.lh, show (^func (2 : V) (mulIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^* v.[1] by rfl, G_mul ι h0.isUTerm h1.isUTerm, termShift_mul h0.isUTerm h1.isUTerm,
        G_mul ι h0.isUTerm.termShift h1.isUTerm.termShift,
        shift_binG ι.mul he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1),
        ih 0 zero_lt_two', ih 1 one_lt_two]

lemma shift_relT (R : V) : shift ℒₛₑₜ (relT ι R) = relT ι R := by
  unfold relT; split <;> simp

lemma shift_atomJ {ε n R t₀ t₁ : V} (he : IsSemiterm ℒₛₑₜ n ε) (h₀ : IsSemiterm ℒₒᵣ n t₀)
    (h₁ : IsSemiterm ℒₒᵣ n t₁) :
    shift ℒₛₑₜ (atomJ ι ε n R t₀ t₁) =
      atomJ ι (termShift ℒₛₑₜ ε) n R (termShift ℒₒᵣ t₀) (termShift ℒₒᵣ t₁) := by
  have hv := bv2_semitermVec n
  have e : n + 1 + 1 = n + 2 := by rw [add_assoc, one_add_one_eq_two]
  have l : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1) (^#1 ∷ bv2 n) :=
    vec_bvar_cons (lt_add_two one_lt_two) (by rw [e]; exact hv)
  have r : IsSemitermVec ℒₛₑₜ (n + 1) (n + 1 + 1) (^#0 ∷ bv2 n) :=
    vec_bvar_cons (lt_add_two zero_lt_two') (by rw [e]; exact hv)
  have he2 := bs_semiterm (bs_semiterm he)
  have o₂ : IsSemitermVec ℒₛₑₜ 2 (n + 1 + 1) (^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    exact vec_bvar_cons (lt_add_two one_lt_two) (vec_bvar_cons (lt_add_two zero_lt_two') (by simp))
  have o : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1) (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (3 : V) = 2 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he2, o₂⟩
  have bl := bvars_cons (z := 1) (bv2_bvars n)
  have br := bvars_cons (z := 0) (bv2_bvars n)
  have bo : ∀ i < 2, ∃ z, (^#1 ∷ ^#0 ∷ (0 : V)).[i] = ^#z := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    exact bvars_cons (bvars_cons (fun i hi => by simp at hi))
  have hR : IsSemiformula ℒₛₑₜ 3 (relT ι R) := relT_semiformula ι R le_rfl
  have g₀ := G_semiformula ι he t₀ h₀
  have g₁ := G_semiformula ι he t₁ h₁
  have hsa := (g₀.subst l).isUFormula
  have hsb := (g₁.subst r).isUFormula
  have hso := (hR.subst o).isUFormula
  simp only [atomJ]
  rw [shift_exs (by simp [hsa, hsb, hso]), shift_exs (by simp [hsa, hsb, hso]),
    shift_and (by simp [hsa, hsb]) hso, shift_and hsa hsb, shift_subst_bvars g₀ l bl,
    shift_subst_bvars g₁ r br, shift_substs hR o, shift_relT,
    show (3 : V) = 2 + 1 by norm_num, termShiftVec_cons_bvars he2.isUTerm o₂.isUTerm bo,
    shift_bs (bs_semiterm he), shift_bs he, shift_G ι he t₀ h₀, shift_G ι he t₁ h₁]

theorem J_shift : ∀ n p : V, IsSemiformula ℒₒᵣ n p → ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    J ι (termShift ℒₛₑₜ ε) n (shift ℒₒᵣ p) = shift ℒₛₑₜ (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    J ι (termShift ℒₛₑₜ ε) n (shift ℒₒᵣ p) = shift ℒₛₑₜ (J ι ε n p))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [shift_rel hr hv.isUTerm, J_rel hr hv.isUTerm.termShiftVec, J_rel hr hv.isUTerm,
      shift_atomJ ι he h0 h1, nth_termShiftVec hv.isUTerm zero_lt_two',
      nth_termShiftVec hv.isUTerm one_lt_two]
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [shift_nrel hr hv.isUTerm, J_nrel hr hv.isUTerm.termShiftVec, J_nrel hr hv.isUTerm,
      shift_neg (atomJ_semiformula ι he h0 h1), shift_atomJ ι he h0 h1,
      nth_termShiftVec hv.isUTerm zero_lt_two', nth_termShiftVec hv.isUTerm one_lt_two]
  · intro n ε _; simp
  · intro n ε _; simp
  · intro n p q hp hq ihp ihq ε he
    rw [shift_and hp.isUFormula hq.isUFormula, J_and hp.isUFormula.shift hq.isUFormula.shift,
      J_and hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he,
      shift_and (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p q hp hq ihp ihq ε he
    rw [shift_or hp.isUFormula hq.isUFormula, J_or hp.isUFormula.shift hq.isUFormula.shift,
      J_or hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he,
      shift_or (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p hp ih ε he
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    rw [shift_all hp.isUFormula, J_all hp.isUFormula.shift, J_all hp.isUFormula, ← shift_bs he,
      ih _ (bs_semiterm he), shift_all (by simp [hd.isUFormula, hj.isUFormula]),
      shift_or (by simp [hd.isUFormula]) hj.isUFormula, shift_neg hd,
      shift_un ι.dom (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0 by simp)]
    simp
  · intro n p hp ih ε he
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    rw [shift_exs hp.isUFormula, J_exs hp.isUFormula.shift, J_exs hp.isUFormula, ← shift_bs he,
      ih _ (bs_semiterm he), shift_exs (by simp [hd.isUFormula, hj.isUFormula]),
      shift_and hd.isUFormula hj.isUFormula,
      shift_un ι.dom (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0 by simp)]
    simp

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.SubstVar (from ProofSources/Internal/Arith/SubstVar.lean) -/
section
/-! # The arithmetic translation commutes with substitution of variables

For a vector `w` of variables (bound or free), `J m (subst w p) = subst w (J n p)`:
the graphs and atoms use only bound variables of their own and the template
codes, so a substitution of variables passes through them. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- `w` consists of variables. -/
def VarVec (n w : V) : Prop :=
  ∀ i < n, (∃ z < w.[i], w.[i] = ^#z) ∨ (∃ x < w.[i], w.[i] = ^&x)

lemma lt_qqBvar (z : V) : z < ^#z := lt_of_le_of_lt (le_pair_right 0 z) (by simp [qqBvar])
lemma lt_qqFvar (x : V) : x < ^&x := lt_of_le_of_lt (le_pair_right 1 x) (by simp [qqFvar])

lemma VarVec.cases {n w i : V} (h : VarVec n w) (hi : i < n) :
    (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x) := by
  rcases h i hi with ⟨z, _, hz⟩ | ⟨x, _, hx⟩
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr ⟨x, hx⟩

lemma VarVec.of_cases {n w : V} (h : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) :
    VarVec n w := by
  intro i hi
  rcases h i hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · exact Or.inl ⟨z, by rw [hz]; exact lt_qqBvar z, hz⟩
  · exact Or.inr ⟨x, by rw [hx]; exact lt_qqFvar x, hx⟩

instance varVec_definable : 𝚫ᴬ₁-Relation (VarVec : V → V → Prop) := by
  unfold VarVec; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance varVec_definable' (Γ m) : Γᴬ_[m + 1]-Relation (VarVec : V → V → Prop) :=
  varVec_definable.of_deltaOne

/-- A variable vector of ℒₒᵣ terms is also a vector of `ℒₛₑₜ` terms. -/
lemma VarVec.set {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hv : VarVec n w) :
    IsSemitermVec ℒₛₑₜ n m w := by
  refine IsSemitermVec.iff.mpr ⟨hw.lh, fun i hi => ?_⟩
  have := hw.nth hi
  rcases hv.cases hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · rw [hz] at this ⊢; simpa using this
  · rw [hx]; simp

@[simp] lemma nth_qVec_zero {w : V} : (qVec ℒₛₑₜ w).[0] = ^#0 := by simp [qVec]

lemma nth_qVec_succ {k w i : V} (hw : IsUTermVec ℒₛₑₜ k w) (hi : i < k) :
    (qVec ℒₛₑₜ w).[i + 1] = termBShift ℒₛₑₜ w.[i] := by
  simp [qVec, hw.lh.symm, nth_termBShiftVec hw hi]

/-- Substitution into a template instance. -/
lemma subst_eqAt {k m u ε a b : V} (hu : IsSemitermVec ℒₛₑₜ k m u) (he : IsSemiterm ℒₛₑₜ k ε)
    (ha : IsSemiterm ℒₛₑₜ k a) (hb : IsSemiterm ℒₛₑₜ k b) :
    subst ℒₛₑₜ u (eqAt ι ε a b) =
      eqAt ι (termSubst ℒₛₑₜ u ε) (termSubst ℒₛₑₜ u a) (termSubst ℒₛₑₜ u b) := by
  have h3 : IsSemiformula ℒₛₑₜ 3 (tq ι.eq : V) := by simpa using tq_semiformula (V := V) ι.eq
  have hw : IsSemitermVec ℒₛₑₜ 3 k (ε ∷ a ∷ b ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]; simp [he, ha, hb]
  have hw2 : IsUTermVec ℒₛₑₜ 2 (a ∷ b ∷ (0 : V)) := by simp [ha.isUTerm, hb.isUTerm]
  unfold eqAt
  rw [substs_substs h3 hu hw, show (3 : V) = 2 + 1 by norm_num,
    termSubstVec_cons he.isUTerm hw2, termSubstVec_cons₂ ha.isUTerm hb.isUTerm]

lemma subst_un (φ : Semisentence ℒₛₑₜ 2) {k m u ε a : V} (hu : IsSemitermVec ℒₛₑₜ k m u)
    (he : IsSemiterm ℒₛₑₜ k ε) (ha : IsSemiterm ℒₛₑₜ k a) :
    subst ℒₛₑₜ u (un (tq φ) ε a) = un (tq φ) (termSubst ℒₛₑₜ u ε) (termSubst ℒₛₑₜ u a) := by
  have h2 : IsSemiformula ℒₛₑₜ 2 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hw : IsSemitermVec ℒₛₑₜ 2 k (ε ∷ a ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]; simp [he, ha]
  unfold un
  rw [substs_substs h2 hu hw, termSubstVec_cons₂ he.isUTerm ha.isUTerm]

lemma subst_bs {n m w ε : V} (hw : IsSemitermVec ℒₛₑₜ n m w) (he : IsSemiterm ℒₛₑₜ n ε) :
    termSubst ℒₛₑₜ (qVec ℒₛₑₜ w) (bs ε) = bs (termSubst ℒₛₑₜ w ε) :=
  substs_qVec_bShift he hw

lemma qVec_eq {n w : V} (hw : IsUTermVec ℒₛₑₜ n w) :
    qVec ℒₛₑₜ w = ^#0 ∷ termBShiftVec ℒₛₑₜ n w := by
  simp [Bootstrapping.qVec, hw.lh]

lemma semitermVec_succ {L : Language} [L.Encodable] [L.LORDefinable] {n m X : V}
    (h : IsSemitermVec L n m X) : IsSemitermVec L n (m + 1) X := by
  refine IsSemitermVec.iff.mpr ⟨h.lh, fun i hi => ?_⟩
  have := IsSemiterm.def.mp (h.nth hi)
  exact IsSemiterm.def.mpr ⟨this.1, le_trans this.2 (by simp)⟩

lemma qVec_semitermVec {k m w : V} (hw : IsSemitermVec ℒₛₑₜ k m w) :
    IsSemitermVec ℒₛₑₜ (k + 1 + 1) (m + 1 + 1) (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)) := hw.qVec.qVec

lemma nth_qVec2_zero {w : V} : (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)).[0] = ^#0 := by simp

lemma nth_qVec2_one {k m w : V} (hw : IsSemitermVec ℒₛₑₜ k m w) :
    (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)).[1] = ^#1 := by
  rw [show (1 : V) = 0 + 1 by simp, nth_qVec_succ hw.qVec.isUTerm (by simp)]; simp

lemma nth_qVec2_succ_succ {k m w i : V} (hw : IsSemitermVec ℒₛₑₜ k m w) (hi : i < k) :
    (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)).[i + 1 + 1] = termBShift ℒₛₑₜ (termBShift ℒₛₑₜ w.[i]) := by
  rw [nth_qVec_succ hw.qVec.isUTerm (by simpa using hi), nth_qVec_succ hw.isUTerm hi]

lemma VarVec.termSubst_bv2 {n m w i : V} (hw : IsSemitermVec ℒₛₑₜ n m w) (hv : VarVec n w)
    (hi : i < n) :
    termSubst ℒₛₑₜ (bv2 m) w.[i] = termBShift ℒₛₑₜ (termBShift ℒₛₑₜ w.[i]) := by
  rcases hv.cases hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · have hzm : z < m := by have := hw.nth hi; rw [hz] at this; simpa using this
    rw [hz, termSubst_bvar, nth_bv2 hzm]; simp [add_assoc, one_add_one_eq_two]
  · rw [hx]; simp

lemma VarVec.termSubst_bv3 {n m w i : V} (hw : IsSemitermVec ℒₛₑₜ n m w) (hv : VarVec n w)
    (hi : i < n) :
    termSubst ℒₛₑₜ (bv3 m) w.[i] =
      termBShift ℒₛₑₜ (termBShift ℒₛₑₜ (termBShift ℒₛₑₜ w.[i])) := by
  rcases hv.cases hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · have hzm : z < m := by have := hw.nth hi; rw [hz] at this; simpa using this
    rw [hz, termSubst_bvar, nth_bv3 hzm]; simp [add_assoc]; norm_num
  · rw [hx]; simp

lemma nth_qVec2_lt_two {k m w c : V} (hw : IsSemitermVec ℒₛₑₜ k m w) (hc : c < 2) :
    (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)).[c] = ^#c := by
  rcases zero_or_succ c with rfl | ⟨c, rfl⟩
  · simp
  · have : c = 0 := by
      have : c + 1 < 1 + 1 := by simpa [one_add_one_eq_two] using hc
      simpa using this
    subst this; simpa using nth_qVec2_one hw

/-- The re-indexing vectors of atoms commute with a substitution of variables. -/
lemma atom_vec {n m w c : V} (hw : IsSemitermVec ℒₛₑₜ n m w) (hv : VarVec n w) (hc : c < 2) :
    termSubstVec ℒₛₑₜ (n + 1) (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)) (^#c ∷ bv2 n) =
      termSubstVec ℒₛₑₜ (n + 1) (^#c ∷ bv2 m) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) := by
  have h1 : IsUTermVec ℒₛₑₜ (n + 1) (^#c ∷ bv2 n) := (bv2_semitermVec n).isUTerm.adjoin (by simp)
  have h2 : IsUTermVec ℒₛₑₜ (n + 1) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) :=
    hw.termBShiftVec.isUTerm.adjoin (by simp)
  apply nth_ext' (n + 1) (by simp [h1]) (by simp [h2])
  intro i hi
  rw [nth_termSubstVec h1 hi, nth_termSubstVec h2 hi]
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp [nth_qVec2_lt_two hw hc]
  · have hj : j < n := by simpa using hi
    have hwj := hw.nth hj
    rw [nth_adjoin_succ, nth_adjoin_succ, nth_bv2 hj, termSubst_bvar,
      show j + 2 = j + 1 + 1 by simp [add_assoc, one_add_one_eq_two],
      nth_qVec2_succ_succ hw hj, nth_termBShiftVec hw.isUTerm hj, substs_cons_bShift hwj,
      hv.termSubst_bv2 hw hj]

/-- The re-indexing vectors of graphs commute with a substitution of variables. -/
lemma graph_vec {n m w c : V} (hw : IsSemitermVec ℒₛₑₜ n m w) (hv : VarVec n w) (hc : c < 2) :
    termSubstVec ℒₛₑₜ (n + 1) (qVec ℒₛₑₜ (qVec ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w)))
        (^#c ∷ bv3 n) =
      termSubstVec ℒₛₑₜ (n + 1) (^#c ∷ bv3 m) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) := by
  have hu : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, hw.termBShiftVec⟩
  have h1 : IsUTermVec ℒₛₑₜ (n + 1) (^#c ∷ bv3 n) := (bv3_semitermVec n).isUTerm.adjoin (by simp)
  apply nth_ext' (n + 1) (by simp [h1]) (by simp [hu.isUTerm])
  intro i hi
  rw [nth_termSubstVec h1 hi, nth_termSubstVec hu.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp [nth_qVec2_lt_two hu hc]
  · have hj : j < n := by simpa using hi
    have hwj := hw.nth hj
    rw [nth_adjoin_succ, nth_adjoin_succ, nth_bv3 hj, termSubst_bvar,
      show j + 3 = j + 1 + 1 + 1 by simp [add_assoc]; norm_num,
      nth_qVec2_succ_succ hu (by simpa using hj), nth_adjoin_succ,
      nth_termBShiftVec hw.isUTerm hj, substs_cons_bShift hwj, hv.termSubst_bv3 hw hj]

/-! ## Graphs, atoms and formulas -/

lemma subst_op (φ : Semisentence ℒₛₑₜ 4) {n m w ε : V} (hw : IsSemitermVec ℒₛₑₜ n m w)
    (he : IsSemiterm ℒₛₑₜ n ε) :
    subst ℒₛₑₜ (qVec ℒₛₑₜ (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)))
        (subst ℒₛₑₜ (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) (tq φ : V)) =
      subst ℒₛₑₜ (bs (bs (bs (termSubst ℒₛₑₜ w ε))) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) (tq φ : V) := by
  have h4 : IsSemiformula ℒₛₑₜ 4 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hu := hw.qVec
  have he3 := bs_semiterm (bs_semiterm (bs_semiterm he))
  have o₃ : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1 + 1) (^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact vec_bvar_cons (lt_add_three one_lt_three') (vec_bvar_cons (lt_add_three zero_lt_three')
      (vec_bvar_cons (lt_add_three two_lt_three') (by simp)))
  have o : IsSemitermVec ℒₛₑₜ 4 (n + 1 + 1 + 1) (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (4 : V) = 3 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he3, o₃⟩
  have hq := hu.qVec.qVec
  rw [substs_substs h4 hq o]
  congr 1
  have e2 : (qVec ℒₛₑₜ (qVec ℒₛₑₜ (qVec ℒₛₑₜ w))).[2] = ^#2 := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two], nth_qVec2_succ_succ hu (by simp)]
    simp [add_assoc, one_add_one_eq_two]
  rw [show (4 : V) = 0 + 1 + 1 + 1 + 1 by norm_num,
    termSubstVec_cons he3.isUTerm (by simpa [show (0 : V) + 1 + 1 + 1 = 3 by norm_num] using
      o₃.isUTerm),
    termSubstVec_cons (by simp) (by simp [show (0 : V) + 1 + 1 = 2 by simp [one_add_one_eq_two]]),
    termSubstVec_cons (by simp) (by simp), termSubstVec_cons (by simp) (by simp),
    subst_bs hw.qVec.qVec (bs_semiterm (bs_semiterm he)), subst_bs hw.qVec (bs_semiterm he),
    subst_bs hw he]
  simp [nth_qVec2_one hu, e2]

lemma subst_binG (φ : Semisentence ℒₛₑₜ 4) {n m w ε A B : V} (hw : IsSemitermVec ℒₛₑₜ n m w)
    (hv : VarVec n w) (he : IsSemiterm ℒₛₑₜ n ε) (hA : IsSemiformula ℒₛₑₜ (n + 1) A)
    (hB : IsSemiformula ℒₛₑₜ (n + 1) B) :
    subst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) (binG (tq φ) ε n A B) =
      binG (tq φ) (termSubst ℒₛₑₜ w ε) m (subst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) A)
        (subst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) B) := by
  have hqe := qVec_eq hw.isUTerm
  set u := ^#0 ∷ termBShiftVec ℒₛₑₜ n w
  have hu : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) u :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, hw.termBShiftVec⟩
  have h4 : IsSemiformula ℒₛₑₜ 4 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have e : ∀ k : V, k + 1 + 1 + 1 = k + 3 := fun k => by rw [add_assoc, add_assoc]; norm_num
  have l : ∀ k : V, IsSemitermVec ℒₛₑₜ (k + 1) (k + 1 + 1 + 1) (^#1 ∷ bv3 k) := fun k =>
    vec_bvar_cons (lt_add_three one_lt_three') (by rw [e]; exact bv3_semitermVec k)
  have r : ∀ k : V, IsSemitermVec ℒₛₑₜ (k + 1) (k + 1 + 1 + 1) (^#0 ∷ bv3 k) := fun k =>
    vec_bvar_cons (lt_add_three zero_lt_three') (by rw [e]; exact bv3_semitermVec k)
  have o : IsSemitermVec ℒₛₑₜ 4 (n + 1 + 1 + 1) (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (4 : V) = 0 + 1 + 1 + 1 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨bs_semiterm (bs_semiterm (bs_semiterm he)),
      vec_bvar_cons (lt_add_three one_lt_three') (vec_bvar_cons (lt_add_three zero_lt_three')
      (vec_bvar_cons (lt_add_three two_lt_three') (by simp)))⟩
  have hq := hu.qVec.qVec
  have hsA := (hA.subst (l n)).isUFormula
  have hsB := (hB.subst (r n)).isUFormula
  have hsO := (h4.subst o).isUFormula
  have hop := subst_op φ hw he
  rw [hqe] at hop
  simp only [binG]
  rw [substs_ex (by simp [hsA, hsB, hsO]), substs_ex (by simp [hsA, hsB, hsO]),
    substs_and (by simp [hsA, hsB]) hsO, substs_and hsA hsB,
    substs_substs hA hq (l n), substs_substs hB hq (r n), hop,
    graph_vec hw hv one_lt_two, graph_vec hw hv zero_lt_two',
    substs_substs hA (l m) hu, substs_substs hB (r m) hu]

lemma termBShiftVec_lang {n w : V} (hw : IsUTermVec ℒₒᵣ n w) (hv : VarVec n w) :
    termBShiftVec ℒₒᵣ n w = termBShiftVec ℒₛₑₜ n w := by
  have hw' : IsUTermVec ℒₛₑₜ n w := ⟨hw.lh, fun i hi => by
    rcases hv.cases hi with ⟨z, hz⟩ | ⟨x, hx⟩ <;> simp [*]⟩
  apply nth_ext' n (by simp [hw]) (by simp [hw'])
  intro i hi
  rw [nth_termBShiftVec hw hi, nth_termBShiftVec hw' hi]
  rcases hv.cases hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · simp [hz]
  · simp [hx]

lemma termSubst_add {w a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termSubst ℒₒᵣ w (a ^+ b) = termSubst ℒₒᵣ w a ^+ termSubst ℒₒᵣ w b := by
  unfold qqAdd
  rw [termSubst_func (by simp) (by simp [ha, hb]), termSubstVec_cons₂ ha hb]

lemma termSubst_mul {w a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termSubst ℒₒᵣ w (a ^* b) = termSubst ℒₒᵣ w a ^* termSubst ℒₒᵣ w b := by
  unfold qqMul
  rw [termSubst_func (by simp) (by simp [ha, hb]), termSubstVec_cons₂ ha hb]

lemma termSubst_zero (w : V) : termSubst ℒₒᵣ w (𝟎 : V) = 𝟎 := by
  rw [qqZero_eq_qqFunc, termSubst_func (by simp) (by simp)]; simp

lemma termSubst_one (w : V) : termSubst ℒₒᵣ w (𝟏 : V) = 𝟏 := by
  rw [qqOne_eq_qqFunc, termSubst_func (by simp) (by simp)]; simp

/-- Graphs commute with substitutions of variables. -/
lemma G_subst {ε n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hv : VarVec n w)
    (he : IsSemiterm ℒₛₑₜ n ε) : ∀ t, IsSemiterm ℒₒᵣ n t →
      G ι (termSubst ℒₛₑₜ w ε) m (termSubst ℒₒᵣ w t) =
        subst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) (G ι ε n t) := by
  have hws := hv.set hw
  have hqe := qVec_eq hws.isUTerm
  have hu : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, hws.termBShiftVec⟩
  have hbs : termSubst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) (bs ε) = bs (termSubst ℒₛₑₜ w ε) := by
    rw [← hqe]; exact subst_bs hws he
  refine IsSemiterm.induction 𝚷 (P := fun t =>
    G ι (termSubst ℒₛₑₜ w ε) m (termSubst ℒₒᵣ w t) =
      subst ℒₛₑₜ (^#0 ∷ termBShiftVec ℒₛₑₜ n w) (G ι ε n t)) ?_ ?_ ?_ ?_
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro z hz
    rw [termSubst_bvar, G_bvar, subst_eqAt ι hu (bs_semiterm he) (a := ^#0) (b := ^#(z + 1))
      (by simp) (by simp [hz]), hbs]
    rw [termSubst_bvar, termSubst_bvar, nth_adjoin_zero, nth_adjoin_succ,
      nth_termBShiftVec hws.isUTerm hz]
    rcases hv.cases hz with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [ha]; simp
    · rw [hb]; simp
  · intro x
    rw [termSubst_fvar, G_fvar, G_fvar, subst_eqAt ι hu (bs_semiterm he) (a := ^#0) (b := ^&x)
      (by simp) (by simp), hbs]
    simp
  · intro k f v hf hvv ih
    rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v = 0 := by simpa using hvv
      subst this
      rw [show (^func (0 : V) (zeroIndex : V) 0 : V) = 𝟎 by rw [qqZero_eq_qqFunc], termSubst_zero,
        G_zero, G_zero, subst_un ι.zero hu (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0
          by simp), hbs]
      simp
    · have : v = 0 := by simpa using hvv
      subst this
      rw [show (^func (0 : V) (oneIndex : V) 0 : V) = 𝟏 by rw [qqOne_eq_qqFunc], termSubst_one,
        G_one, G_one, subst_un ι.one hu (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0
          by simp), hbs]
      simp
    · have h0 := hvv.nth zero_lt_two'
      have h1 := hvv.nth one_lt_two
      rw [← vec2_eq' hvv.lh, show (^func (2 : V) (addIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^+ v.[1] by rfl, termSubst_add h0.isUTerm h1.isUTerm,
        G_add ι (hw.termSubst h0).isUTerm (hw.termSubst h1).isUTerm, G_add ι h0.isUTerm h1.isUTerm,
        ih 0 zero_lt_two', ih 1 one_lt_two,
        subst_binG ι.add hws hv he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1)]
    · have h0 := hvv.nth zero_lt_two'
      have h1 := hvv.nth one_lt_two
      rw [← vec2_eq' hvv.lh, show (^func (2 : V) (mulIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^* v.[1] by rfl, termSubst_mul h0.isUTerm h1.isUTerm,
        G_mul ι (hw.termSubst h0).isUTerm (hw.termSubst h1).isUTerm, G_mul ι h0.isUTerm h1.isUTerm,
        ih 0 zero_lt_two', ih 1 one_lt_two,
        subst_binG ι.mul hws hv he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1)]

lemma subst_relT2 (R : V) {n m w ε : V} (hw : IsSemitermVec ℒₛₑₜ n m w)
    (he : IsSemiterm ℒₛₑₜ n ε) :
    subst ℒₛₑₜ (qVec ℒₛₑₜ (qVec ℒₛₑₜ w)) (subst ℒₛₑₜ (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) (relT ι R)) =
      subst ℒₛₑₜ (bs (bs (termSubst ℒₛₑₜ w ε)) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) (relT ι R) := by
  have hR : IsSemiformula ℒₛₑₜ 3 (relT ι R) := relT_semiformula ι R le_rfl
  have he2 := bs_semiterm (bs_semiterm he)
  have o₂ : IsSemitermVec ℒₛₑₜ 2 (n + 1 + 1) (^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    exact vec_bvar_cons (lt_add_two one_lt_two) (vec_bvar_cons (lt_add_two zero_lt_two') (by simp))
  have o : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1) (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (3 : V) = 2 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he2, o₂⟩
  rw [substs_substs hR hw.qVec.qVec o]
  congr 1
  rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num,
    termSubstVec_cons he2.isUTerm (by simpa [show (0 : V) + 1 + 1 = 2 by simp [one_add_one_eq_two]]
      using o₂.isUTerm),
    termSubstVec_cons (by simp) (by simp), termSubstVec_cons (by simp) (by simp),
    subst_bs hw.qVec (bs_semiterm he), subst_bs hw he]
  simp [nth_qVec2_one hw]

lemma subst_atomJ {ε n m w R t₀ t₁ : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hv : VarVec n w)
    (he : IsSemiterm ℒₛₑₜ n ε) (h₀ : IsSemiterm ℒₒᵣ n t₀) (h₁ : IsSemiterm ℒₒᵣ n t₁) :
    subst ℒₛₑₜ w (atomJ ι ε n R t₀ t₁) =
      atomJ ι (termSubst ℒₛₑₜ w ε) m R (termSubst ℒₒᵣ w t₀) (termSubst ℒₒᵣ w t₁) := by
  have hws := hv.set hw
  have hu : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) (^#0 ∷ termBShiftVec ℒₛₑₜ n w) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, hws.termBShiftVec⟩
  have e : ∀ k : V, k + 1 + 1 = k + 2 := fun k => by rw [add_assoc, one_add_one_eq_two]
  have l : ∀ k : V, IsSemitermVec ℒₛₑₜ (k + 1) (k + 1 + 1) (^#1 ∷ bv2 k) := fun k =>
    vec_bvar_cons (lt_add_two one_lt_two) (by rw [e]; exact bv2_semitermVec k)
  have r : ∀ k : V, IsSemitermVec ℒₛₑₜ (k + 1) (k + 1 + 1) (^#0 ∷ bv2 k) := fun k =>
    vec_bvar_cons (lt_add_two zero_lt_two') (by rw [e]; exact bv2_semitermVec k)
  have o : IsSemitermVec ℒₛₑₜ 3 (n + 1 + 1) (bs (bs ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨bs_semiterm (bs_semiterm he),
      vec_bvar_cons (lt_add_two one_lt_two) (vec_bvar_cons (lt_add_two zero_lt_two') (by simp))⟩
  have hR : IsSemiformula ℒₛₑₜ 3 (relT ι R) := relT_semiformula ι R le_rfl
  have g₀ := G_semiformula ι he t₀ h₀
  have g₁ := G_semiformula ι he t₁ h₁
  have hsA := (g₀.subst (l n)).isUFormula
  have hsB := (g₁.subst (r n)).isUFormula
  have hsO := (hR.subst o).isUFormula
  have hq := hws.qVec.qVec
  simp only [atomJ]
  rw [substs_ex (by simp [hsA, hsB, hsO]), substs_ex (by simp [hsA, hsB, hsO]),
    substs_and (by simp [hsA, hsB]) hsO, substs_and hsA hsB,
    substs_substs g₀ hq (l n), substs_substs g₁ hq (r n), subst_relT2 ι R hws he,
    atom_vec hws hv one_lt_two, atom_vec hws hv zero_lt_two',
    G_subst ι hw hv he t₀ h₀, G_subst ι hw hv he t₁ h₁,
    substs_substs g₀ (l m) hu, substs_substs g₁ (r m) hu]

lemma VarVec.qVec {n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w) (hv : VarVec n w) :
    VarVec (n + 1) (qVec ℒₒᵣ w) := by
  apply VarVec.of_cases
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · left; exact ⟨0, by simp [Bootstrapping.qVec]⟩
  · have hj : j < n := by simpa using hi
    rw [show (Bootstrapping.qVec ℒₒᵣ w).[j + 1] = termBShift ℒₒᵣ w.[j] by
      simp only [Bootstrapping.qVec, nth_adjoin_succ]
      rw [hw.lh, nth_termBShiftVec hw.isUTerm hj]]
    rcases hv.cases hj with ⟨z, hz⟩ | ⟨x, hx⟩
    · left; exact ⟨z + 1, by rw [hz]; simp⟩
    · right; exact ⟨x, by rw [hx]; simp⟩

lemma qVec_lang {n w : V} (hw : IsUTermVec ℒₒᵣ n w) (hv : VarVec n w) :
    qVec ℒₒᵣ w = qVec ℒₛₑₜ w := by
  simp [qVec, ← hw.lh, termBShiftVec_lang hw hv]

/-- The translation commutes with substitutions of variables. -/
theorem J_subst : ∀ n p : V, IsSemiformula ℒₒᵣ n p → ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    ∀ m w : V, IsSemitermVec ℒₒᵣ n m w → VarVec n w →
      J ι (termSubst ℒₛₑₜ w ε) m (subst ℒₒᵣ w p) = subst ℒₛₑₜ w (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ ε, IsSemiterm ℒₛₑₜ n ε →
    ∀ m w : V, IsSemitermVec ℒₒᵣ n m w → VarVec n w →
      J ι (termSubst ℒₛₑₜ w ε) m (subst ℒₒᵣ w p) = subst ℒₛₑₜ w (J ι ε n p))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv ε he m w hw hvw
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [substs_rel hr hv.isUTerm, J_rel hr (hw.termSubstVec hv).isUTerm, J_rel hr hv.isUTerm,
      subst_atomJ ι hw hvw he h0 h1, nth_termSubstVec hv.isUTerm zero_lt_two',
      nth_termSubstVec hv.isUTerm one_lt_two]
  · intro n k r v hr hv ε he m w hw hvw
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [substs_nrel hr hv.isUTerm, J_nrel hr (hw.termSubstVec hv).isUTerm, J_nrel hr hv.isUTerm,
      substs_neg (atomJ_semiformula ι he h0 h1) (hvw.set hw), subst_atomJ ι hw hvw he h0 h1,
      nth_termSubstVec hv.isUTerm zero_lt_two', nth_termSubstVec hv.isUTerm one_lt_two]
  · intro n ε _ m w _ _; simp
  · intro n ε _ m w _ _; simp
  · intro n p q hp hq ihp ihq ε he m w hw hvw
    rw [substs_and hp.isUFormula hq.isUFormula, J_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      J_and hp.isUFormula hq.isUFormula, ihp ε he m w hw hvw, ihq ε he m w hw hvw,
      substs_and (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p q hp hq ihp ihq ε he m w hw hvw
    rw [substs_or hp.isUFormula hq.isUFormula, J_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      J_or hp.isUFormula hq.isUFormula, ihp ε he m w hw hvw, ihq ε he m w hw hvw,
      substs_or (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p hp ih ε he m w hw hvw
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    have hq := hw.qVec
    have hql := qVec_lang hw.isUTerm hvw
    have hqs : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) (qVec ℒₛₑₜ w) := hql ▸ (hvw.qVec hw).set hq
    have hbs : termSubst ℒₛₑₜ (qVec ℒₛₑₜ w) (bs ε) = bs (termSubst ℒₛₑₜ w ε) :=
      subst_bs (hvw.set hw) he
    have := ih _ (bs_semiterm he) (m + 1) (qVec ℒₒᵣ w) hq (hvw.qVec hw)
    rw [hql, hbs] at this
    rw [substs_all hp.isUFormula, J_all (hp.subst hq).isUFormula, J_all hp.isUFormula, hql,
      this, substs_all (by simp [hd.isUFormula, hj.isUFormula]),
      substs_or (by simp [hd.isUFormula]) hj.isUFormula,
      substs_neg hd hqs, subst_un ι.dom hqs (bs_semiterm he) (show IsSemiterm ℒₛₑₜ (n + 1) ^#0
        by simp), hbs]
    simp
  · intro n p hp ih ε he m w hw hvw
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    have hq := hw.qVec
    have hql := qVec_lang hw.isUTerm hvw
    have hqs : IsSemitermVec ℒₛₑₜ (n + 1) (m + 1) (qVec ℒₛₑₜ w) := hql ▸ (hvw.qVec hw).set hq
    have hbs : termSubst ℒₛₑₜ (qVec ℒₛₑₜ w) (bs ε) = bs (termSubst ℒₛₑₜ w ε) :=
      subst_bs (hvw.set hw) he
    have := ih _ (bs_semiterm he) (m + 1) (qVec ℒₒᵣ w) hq (hvw.qVec hw)
    rw [hql, hbs] at this
    rw [substs_ex hp.isUFormula, J_exs (hp.subst hq).isUFormula, J_exs hp.isUFormula, hql,
      this, substs_ex (by simp [hd.isUFormula, hj.isUFormula]),
      substs_and hd.isUFormula hj.isUFormula, subst_un ι.dom hqs (bs_semiterm he)
        (show IsSemiterm ℒₛₑₜ (n + 1) ^#0 by simp), hbs]
    simp

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Transport (from ProofSources/Internal/Arith/Transport.lean) -/
section
/-! # Transporting internal derivations along the arithmetic translation

`jset s` is the image of a sequent under `J ι 0`. Every internal derivation of a
theory `T` of arithmetic becomes a derivation of a theory `U` of set theory,
provided `U` contains the translations of `T`'s axioms and proves each
existential-introduction step `J (p[t]) → J (∃p)` (`ExStep`). -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local instance] Classical.propDecidable

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- A closed `ℒₛₑₜ` term is a free variable, so shifting past a binder fixes it. -/
lemma bs_closed {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) : bs ε = ε := by
  rcases set_term_cases.mp he with ⟨z, hz, _⟩ | ⟨x, rfl⟩
  · simp at hz
  · simp [bs]

lemma closed_semiterm {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) (n : V) : IsSemiterm ℒₛₑₜ n ε := by
  rcases set_term_cases.mp he with ⟨z, hz, _⟩ | ⟨x, rfl⟩
  · simp at hz
  · simp

lemma subst_closed {ε w : V} (he : IsSemiterm ℒₛₑₜ 0 ε) : termSubst ℒₛₑₜ w ε = ε := by
  rcases set_term_cases.mp he with ⟨z, hz, _⟩ | ⟨x, rfl⟩
  · simp at hz
  · simp

theorem J_free {ε p : V} (he : IsSemiterm ℒₛₑₜ 0 ε) (hp : IsSemiformula ℒₒᵣ 1 p) :
    J ι (termShift ℒₛₑₜ ε) 0 (free ℒₒᵣ p) = free ℒₛₑₜ (J ι ε 1 p) := by
  have hw : IsSemitermVec ℒₒᵣ 1 0 (^&0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have hv : VarVec 1 (^&0 ∷ (0 : V)) := VarVec.of_cases fun i hi => by
    have : i = 0 := by simpa using hi
    subst this; right; exact ⟨0, by simp⟩
  have he' : IsSemiterm ℒₛₑₜ 0 (termShift ℒₛₑₜ ε) := he.termShift
  have h := J_subst ι 1 _ hp.shift _ (closed_semiterm he' 1) 0 _ hw hv
  rw [subst_closed he'] at h
  rw [free, substs1, h, J_shift ι 1 p hp ε (closed_semiterm he 1), free, substs1]

/-! ## Images of sequents -/

/-- The marker template at a term. -/
noncomputable def markAt (ε : V) : V := subst ℒₛₑₜ (ε ∷ 0) (tq ι.mark : V)

lemma markAt_semiformula {m ε : V} (he : IsSemiterm ℒₛₑₜ m ε) :
    IsSemiformula ℒₛₑₜ m (markAt ι ε) := by
  have h1 : IsSemiformula ℒₛₑₜ 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  exact h1.subst (m := m) (by rw [show (1 : V) = 0 + 1 by simp]; simp [he])

lemma shift_markAt {m ε : V} (he : IsSemiterm ℒₛₑₜ m ε) :
    shift ℒₛₑₜ (markAt ι ε) = markAt ι (termShift ℒₛₑₜ ε) := by
  have h1 : IsSemiformula ℒₛₑₜ 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  have hw : IsSemitermVec ℒₛₑₜ 1 m (ε ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp [he]
  unfold markAt
  rw [shift_substs h1 hw, shift_tq, termShiftVec_cons₁ he.isUTerm]

noncomputable def markAtDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral (tq ι.mark)) :> (![])))))))

lemma markAt_defined : 𝚺ᴬ₁-Function₁ (markAt ι : V → V) via markAtDef ι := .mk fun v => by
  simp [markAtDef, markAt, subst.defined.iff, numeral_eq_natCast]

instance markAt_definable (Γ m) : Γᴬ_[m + 1]-Function₁ (markAt ι : V → V) :=
  .of_sigmaOne (markAt_defined ι).to_definable

namespace JSet

noncomputable def blueprint (ι : Interp) : PR.Blueprint 2 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  succ := .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 3)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((JDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 3)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])))

noncomputable def construction : PR.Construction V (blueprint ι) where
  zero _ := 0
  succ v n z := if n ∈ v 0 then insert (J ι (v 1) 0 n) z else z
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by
    by_cases h : v 2 ∈ v 3 <;> simp [blueprint, h, (J_defined ι).iff]

end JSet

/-- The members of `s` below `n`, translated at `ε`. -/
noncomputable def jimgUpTo (ε s n : V) : V := (JSet.construction ι).result ![s, ε] n

/-- The image of a sequent at `ε`. -/
noncomputable def jimg (ε s : V) : V := jimgUpTo ι ε s s

/-- The translated sequent: the image together with `¬ Mark ε`. -/
noncomputable def jset (ε s : V) : V := insert (neg ℒₛₑₜ (markAt ι ε)) (jimg ι ε s)

@[simp] lemma jimgUpTo_zero (ε s : V) : jimgUpTo ι ε s 0 = 0 := by
  simp [jimgUpTo, JSet.construction]

@[simp] lemma jimgUpTo_succ (ε s n : V) :
    jimgUpTo ι ε s (n + 1) =
      if n ∈ s then insert (J ι ε 0 n) (jimgUpTo ι ε s n) else jimgUpTo ι ε s n := by
  simp [jimgUpTo, JSet.construction]

noncomputable def jimgUpToDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 := (JSet.blueprint ι).resultDef

instance jimgUpTo_defined : 𝚺ᴬ₁-Function₃ (jimgUpTo ι : V → V → V → V) via
    (jimgUpToDef ι).rew (Rew.subst ![#0, #3, #2, #1]) := .mk fun v => by
  have h := (JSet.construction ι (V := V)).result_defined_iff ![v 0, v 3, v 2, v 1]
  have e : (fun i : Fin 2 => (![v 0, v 3, v 2, v 1] : Fin 4 → V) i.succ.succ) = ![v 2, v 1] := by
    funext i; match i with | 0 => rfl | 1 => rfl
  simp only [jimgUpToDef, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_rew,
    Function.comp_def]
  simpa [jimgUpTo, e, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

instance jimgUpTo_definable (Γ m) : Γᴬ_[m + 1]-Function₃ (jimgUpTo ι : V → V → V → V) :=
  .of_sigmaOne (jimgUpTo_defined ι).to_definable

lemma mem_jimgUpTo (ε s : V) : ∀ n y : V, y ∈ jimgUpTo ι ε s n ↔ ∃ p < n, p ∈ s ∧ y = J ι ε 0 p := by
  intro n
  induction n using ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · simp
  · rename_i n ih
    intro y
    rw [jimgUpTo_succ]
    constructor
    · intro hy
      split at hy
      · rcases mem_bitInsert_iff.mp hy with rfl | hy
        · exact ⟨n, by simp, by assumption, rfl⟩
        · obtain ⟨p, hp, hps, rfl⟩ := (ih y).mp hy
          exact ⟨p, lt_trans hp (by simp), hps, rfl⟩
      · obtain ⟨p, hp, hps, rfl⟩ := (ih y).mp hy
        exact ⟨p, lt_trans hp (by simp), hps, rfl⟩
    · rintro ⟨p, hp, hps, rfl⟩
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hp) with hp | rfl
      · have := (ih (J ι ε 0 p)).mpr ⟨p, hp, hps, rfl⟩
        split
        · exact mem_bitInsert_iff.mpr (Or.inr this)
        · exact this
      · simp only [hps, ite_true]; exact mem_bitInsert_iff.mpr (Or.inl rfl)

lemma mem_jimg {ε s y : V} : y ∈ jimg ι ε s ↔ ∃ p ∈ s, y = J ι ε 0 p := by
  rw [jimg, mem_jimgUpTo]
  constructor
  · rintro ⟨p, _, hps, rfl⟩; exact ⟨p, hps, rfl⟩
  · rintro ⟨p, hps, rfl⟩; exact ⟨p, lt_of_mem hps, hps, rfl⟩

lemma mem_jset {ε s y : V} :
    y ∈ jset ι ε s ↔ y = neg ℒₛₑₜ (markAt ι ε) ∨ ∃ p ∈ s, y = J ι ε 0 p := by
  rw [jset, mem_bitInsert_iff, mem_jimg]

lemma J_mem_jset {ε s p : V} (h : p ∈ s) : J ι ε 0 p ∈ jset ι ε s :=
  (mem_jset ι).mpr (Or.inr ⟨p, h, rfl⟩)

lemma mark_mem_jset (ε s : V) : neg ℒₛₑₜ (markAt ι ε) ∈ jset ι ε s :=
  (mem_jset ι).mpr (Or.inl rfl)

lemma jset_formulaSet {ε s : V} (he : IsSemiterm ℒₛₑₜ 0 ε) (hs : IsFormulaSet ℒₒᵣ s) :
    IsFormulaSet ℒₛₑₜ (jset ι ε s) := by
  intro y hy
  rcases (mem_jset ι).mp hy with rfl | ⟨p, hp, rfl⟩
  · exact IsSemiformula.neg_iff.mpr (markAt_semiformula ι he)
  · exact J_semiformula ι 0 p (hs p hp) ε he

lemma jset_insert {ε p s : V} :
    ∀ y, y ∈ jset ι ε (insert p s) ↔ y ∈ insert (J ι ε 0 p) (jset ι ε s) := by
  intro y
  rw [mem_jset, mem_bitInsert_iff, mem_jset]
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases mem_bitInsert_iff.mp hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  · rintro (rfl | rfl | ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨p, mem_bitInsert_iff.mpr (Or.inl rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, mem_bitInsert_iff.mpr (Or.inr hq), rfl⟩

lemma jset_setShift {ε s : V} (he : IsSemiterm ℒₛₑₜ 0 ε) (hs : IsFormulaSet ℒₒᵣ s) :
    ∀ y, y ∈ jset ι (termShift ℒₛₑₜ ε) (setShift ℒₒᵣ s) ↔ y ∈ setShift ℒₛₑₜ (jset ι ε s) := by
  intro y
  rw [mem_jset, mem_setShift_iff]
  have hm := markAt_semiformula ι he
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨neg ℒₛₑₜ (markAt ι ε), mark_mem_jset ι ε s, by rw [shift_neg hm, shift_markAt ι he]⟩
    · obtain ⟨p, hp, rfl⟩ := mem_setShift_iff.mp hq
      exact ⟨J ι ε 0 p, J_mem_jset ι hp, J_shift ι 0 p (hs p hp) ε he⟩
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_jset ι).mp hx with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl (by rw [shift_neg hm, shift_markAt ι he])
    · exact Or.inr ⟨shift ℒₒᵣ p, shift_mem_setShift hp, (J_shift ι 0 p (hs p hp) ε he).symm⟩

lemma jset_mono {ε s s' : V} (h : s' ⊆ s) : jset ι ε s' ⊆ jset ι ε s := by
  intro y hy
  rcases (mem_jset ι).mp hy with rfl | ⟨p, hp, rfl⟩
  · exact mark_mem_jset ι ε s
  · exact J_mem_jset ι (h hp)

lemma jset_defined : 𝚺ᴬ₁-Function₂ (jset ι : V → V → V) := by
  have : 𝚺ᴬ₁-Function₂ (fun ε s : V => jimgUpTo ι ε s s) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  unfold jset jimg; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance jset_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (jset ι : V → V → V) :=
  .of_sigmaOne (jset_defined ι)

/-! ## Induction on derivations in models of PA -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]

/-- `Derivation.induction1` for Π2 predicates. -/
theorem derivation_induction (P : V → Prop) (hP : 𝚷ᴬ_[1 + 1]-Predicate P)
    {d} (hd : Derivation T d)
    (hAxL : ∀ s, IsFormulaSet L s → ∀ p ∈ s, neg L p ∈ s → P (axL s p))
    (hVerumIntro : ∀ s, IsFormulaSet L s → ^⊤ ∈ s → P (verumIntro s))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq, p ^⋏ q ∈ s →
      DerivationOf T dp (insert p s) → DerivationOf T dq (insert q s) →
      P dp → P dq → P (andIntro s p q dp dq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d, p ^⋎ q ∈ s → DerivationOf T d (insert p (insert q s)) →
      P d → P (orIntro s p q d))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d, ^∀ p ∈ s →
      DerivationOf T d (insert (free L p) (setShift L s)) →
      P d → P (allIntro s p d))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d, ^∃ p ∈ s → IsTerm L t →
      DerivationOf T d (insert (substs1 L t p) s) →
      P d → P (exsIntro s p t d))
    (hWk : ∀ s, IsFormulaSet L s → ∀ d, fstIdx d ⊆ s → Derivation T d →
      P d → P (wkRule s d))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d, s = setShift L (fstIdx d) → Derivation T d →
      P d → P (shiftRule s d))
    (hCut : ∀ s, IsFormulaSet L s → ∀ p d₁ d₂, DerivationOf T d₁ (insert p s) →
      DerivationOf T d₂ (insert (neg L p) s) →
      P d₁ → P d₂ → P (cutRule s p d₁ d₂))
    (hRoot : ∀ s, IsFormulaSet L s → ∀ p, p ∈ s → p ∈ T.Δ₁Class → P (axm s p)) : P d := by
  have key : ∀ d : V, Derivation T d → P d := by
    refine InductionOnHierarchy.order_induction_sigma 𝚷 (1 + 1)
      (P := fun d => Derivation T d → P d)
      (.imp (Derivation.definable' (T := T) (Γ := 𝚺) (m := 1)) hP) ?_
    intro d ih hd
    rcases hd.case with ⟨hds,
      (⟨s, p, rfl, hps, hnps⟩ | ⟨s, rfl, hs⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, h₁, h₂⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h⟩ | ⟨s, p, t, d, rfl, hp, ht, h⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ |
        ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ | ⟨s, p, rfl, hs, hT⟩)⟩
    · exact hAxL s (by simpa using hds) p hps hnps
    · exact hVerumIntro s (by simpa using hds) hs
    · exact hAnd s (by simpa using hds) p q dp dq hpq h₁ h₂ (ih dp (by simp) h₁.2)
        (ih dq (by simp) h₂.2)
    · exact hOr s (by simpa using hds) p q d hpq h (ih d (by simp) h.2)
    · exact hAll s (by simpa using hds) p d hp h (ih d (by simp) h.2)
    · exact hExs s (by simpa using hds) p t d hp ht h (ih d (by simp) h.2)
    · exact hWk s (by simpa using hds) d h hC (ih d (by simp) hC)
    · exact hShift s (by simpa using hds) d h hC (ih d (by simp) hC)
    · exact hCut s (by simpa using hds) p d₁ d₂ h₁ h₂ (ih d₁ (by simp) h₁.2)
        (ih d₂ (by simp) h₂.2)
    · exact hRoot s (by simpa using hds) p hs hT
  exact key d hd

end

/-! ## The transport -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ι : Interp)

/-- `U` proves each translated existential-introduction step. -/
def ExStep (U : Theory ℒₛₑₜ) [U.Δ₁] (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ ε p t : V, IsSemiterm ℒₛₑₜ 0 ε → IsSemiformula ℒₒᵣ 1 p → IsTerm ℒₒᵣ t →
    Derivable U (insert (neg ℒₛₑₜ (J ι ε 0 (substs1 ℒₒᵣ t p))) (insert (J ι ε 0 (^∃ p)) (0 : V)))

/-- `U` derives each translated axiom of `T` from the marker hypothesis. -/
def AxStep (T : ArithmeticTheory) [T.Δ₁] (U : Theory ℒₛₑₜ) [U.Δ₁] (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ p ∈ T.Δ₁Class (V := V), ∀ ε, IsSemiterm ℒₛₑₜ 0 ε →
    Derivable U (insert (neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 p) (0 : V)))

lemma insert_sub {a b s : V} (ha : a ∈ s) (hb : b ∈ s) : insert a (insert b (0 : V)) ⊆ s := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact ha
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact hb
  · simp at hy

lemma fv_closed (x : V) : IsSemiterm ℒₛₑₜ 0 (^&x : V) := by simp

/-- Translated derivations. The marker is a free variable `&x` with `x` at least the
derivation code: the `∀`-rule moves it to `&(x+1)`, the shift rule to `&(x-1)`. -/
theorem derivation_jset (T : ArithmeticTheory) [T.Δ₁] (U : Theory ℒₛₑₜ) [U.Δ₁]
    (hT : AxStep ι T U V) (hex : ExStep ι U V) {d : V} (hd : Derivation T d) :
    ∀ x, d ≤ x → Derivable U (jset ι (^&x) (fstIdx d)) := by
  have hD : 𝚷ᴬ_[1 + 1]-Predicate (fun d : V => ∀ x, d ≤ x → Derivable U (jset ι (^&x) (fstIdx d))) := by
    have : 𝚷ᴬ_[1 + 1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    have : 𝚷ᴬ_[1 + 1]-Function₂ (jset ι : V → V → V) := inferInstance
    aesop (config := { terminal := true }) (rule_sets := [Definability])
  refine derivation_induction (T := T)
    (fun d => ∀ x, d ≤ x → Derivable U (jset ι (^&x) (fstIdx d))) hD hd
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs p hp hn x _
    simp only [fstIdx_axL]
    refine Derivable.em (jset_formulaSet ι (fv_closed x) hs) (J ι (^&x) 0 p) (J_mem_jset ι hp) ?_
    rw [← J_neg ι 0 p (hs p hp) _ (fv_closed x)]; exact J_mem_jset ι hn
  · intro s hs h x _
    simp only [fstIdx_verumIntro]
    exact Derivable.verum (jset_formulaSet ι (fv_closed x) hs)
      (by simpa using J_mem_jset ι (ε := ^&x) h)
  · intro s hs p q dp dq hpq hdp hdq ihp ihq x hx
    have hpq' := IsSemiformula.and.mp (hs _ hpq)
    simp only [fstIdx_andIntro]
    refine Derivable.and_m (p := J ι (^&x) 0 p) (q := J ι (^&x) 0 q) ?_ ?_ ?_
    · simpa [J_and hpq'.1.isUFormula hpq'.2.isUFormula] using J_mem_jset ι (ε := ^&x) hpq
    · exact Derivable.ofSetEq (jset_insert ι)
        (by simpa [hdp.1] using ihp x (le_trans (le_of_lt (by simp)) hx))
    · exact Derivable.ofSetEq (jset_insert ι)
        (by simpa [hdq.1] using ihq x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs p q d₀ hpq hd₀ ih x hx
    have hpq' := IsSemiformula.or.mp (hs _ hpq)
    simp only [fstIdx_orIntro]
    refine Derivable.or_m (p := J ι (^&x) 0 p) (q := J ι (^&x) 0 q) ?_ ?_
    · simpa [J_or hpq'.1.isUFormula hpq'.2.isUFormula] using J_mem_jset ι (ε := ^&x) hpq
    · refine Derivable.ofSetEq (fun y => ?_)
        (by simpa [hd₀.1] using ih x (le_trans (le_of_lt (by simp)) hx))
      rw [jset_insert ι, mem_bitInsert_iff, mem_bitInsert_iff, mem_bitInsert_iff, jset_insert ι,
        mem_bitInsert_iff]
  · intro s hs p d₀ hp hd₀ ih x hx
    have he := fv_closed (V := V) x
    have hp1 : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    simp only [fstIdx_allIntro]
    have he1 := closed_semiterm he 1
    have hd : IsSemiformula ℒₛₑₜ 1 (un (tq ι.dom) (^&x) ^#0) :=
      un_semiformula ι.dom he1 (by simp)
    have hj : IsSemiformula ℒₛₑₜ 1 (J ι (^&x) 1 p) := J_semiformula ι 1 p hp1 _ he1
    refine Derivable.all_m (p := neg ℒₛₑₜ (un (tq ι.dom) (^&x) ^#0) ^⋎ J ι (^&x) 1 p) ?_ ?_
    · simpa [J_all hp1.isUFormula, bs_closed he] using J_mem_jset ι (ε := ^&x) hp
    · have hih := ih (x + 1) (le_trans (le_of_lt (by simp)) (le_trans hx (by simp)))
      have hss : ∀ y, y ∈ jset ι (^&(x + 1)) (setShift ℒₒᵣ s) ↔
          y ∈ setShift ℒₛₑₜ (jset ι (^&x) s) := by simpa using jset_setShift ι he hs
      have hjf : J ι (^&(x + 1)) 0 (free ℒₒᵣ p) = free ℒₛₑₜ (J ι (^&x) 1 p) := by
        simpa using J_free ι he hp1
      have h₀ : Derivable U (insert (free ℒₛₑₜ (J ι (^&x) 1 p))
          (setShift ℒₛₑₜ (jset ι (^&x) s))) := by
        refine Derivable.ofSetEq (fun y => ?_) (by simpa [hd₀.1] using hih)
        rw [jset_insert ι, mem_bitInsert_iff, mem_bitInsert_iff, hss, hjf]
      have hfo : free ℒₛₑₜ (neg ℒₛₑₜ (un (tq ι.dom) (^&x) ^#0) ^⋎ J ι (^&x) 1 p) =
          free ℒₛₑₜ (neg ℒₛₑₜ (un (tq ι.dom) (^&x) ^#0)) ^⋎ free ℒₛₑₜ (J ι (^&x) 1 p) := by
        simp [free, substs1, hd.isUFormula, hj.isUFormula, hd.shift.isUFormula,
          hj.shift.isUFormula]
      rw [hfo]
      have hF : IsFormulaSet ℒₛₑₜ (insert (free ℒₛₑₜ (neg ℒₛₑₜ (un (tq ι.dom) (^&x) ^#0)))
          (insert (free ℒₛₑₜ (J ι (^&x) 1 p)) (setShift ℒₛₑₜ (jset ι (^&x) s)))) := by
        intro y hy
        rcases mem_bitInsert_iff.mp hy with rfl | hy
        · exact (IsSemiformula.neg_iff.mpr hd).free
        rcases mem_bitInsert_iff.mp hy with rfl | hy
        · exact hj.free
        · exact (jset_formulaSet ι he hs).setShift y hy
      refine Derivable.or (Derivable.wk hF ?_ h₀)
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
      · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr hy)))
  · intro s hs p t d₀ hp ht hd₀ ih x hx
    have he := fv_closed (V := V) x
    have hp1 : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    simp only [fstIdx_exsIntro]
    have hX : IsFormula ℒₛₑₜ (J ι (^&x) 0 (substs1 ℒₒᵣ t p)) :=
      J_semiformula ι 0 _ (IsSemiformula.substs1 ht hp1) _ he
    have h₁ : Derivable U (insert (J ι (^&x) 0 (substs1 ℒₒᵣ t p)) (jset ι (^&x) s)) :=
      Derivable.ofSetEq (jset_insert ι)
        (by simpa [hd₀.1] using ih x (le_trans (le_of_lt (by simp)) hx))
    have hF : IsFormulaSet ℒₛₑₜ
        (insert (neg ℒₛₑₜ (J ι (^&x) 0 (substs1 ℒₒᵣ t p))) (jset ι (^&x) s)) := by
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · exact IsSemiformula.neg_iff.mpr hX
      · exact jset_formulaSet ι he hs y hy
    refine Derivable.cut (J ι (^&x) 0 (substs1 ℒₒᵣ t p)) h₁
      (Derivable.wk hF ?_ (hex _ p t he hp1 ht))
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact mem_bitInsert_iff.mpr (Or.inl rfl)
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact mem_bitInsert_iff.mpr (Or.inr (J_mem_jset ι hp))
    · simp at hy
  · intro s hs d₀ hsub hd₀ ih x hx
    simp only [fstIdx_wkRule]
    exact Derivable.wk (jset_formulaSet ι (fv_closed x) hs) (jset_mono ι hsub)
      (ih x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs d₀ hsh hd₀ ih x hx
    simp only [fstIdx_shiftRule]
    rw [hsh]
    have hpos : d₀ < x := lt_of_lt_of_le (by simp) hx
    rcases zero_or_succ x with rfl | ⟨x', rfl⟩
    · simp at hpos
    have hx' : d₀ ≤ x' := le_iff_lt_succ.mpr hpos
    have := Derivable.shift (ih x' hx')
    have hss : ∀ y, y ∈ jset ι (^&(x' + 1)) (setShift ℒₒᵣ (fstIdx d₀)) ↔
        y ∈ setShift ℒₛₑₜ (jset ι (^&x') (fstIdx d₀)) := by
      simpa using jset_setShift ι (fv_closed x') hd₀.isFormulaSet
    exact Derivable.ofSetEq (fun y => (hss y).symm) this
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂ x hx
    have he := fv_closed (V := V) x
    simp only [fstIdx_cutRule]
    have hp : IsFormula ℒₒᵣ p := hd₁.isFormulaSet p (mem_bitInsert_iff.mpr (Or.inl rfl))
    refine Derivable.cut (J ι (^&x) 0 p) (Derivable.ofSetEq (jset_insert ι)
      (by simpa [hd₁.1] using ih₁ x (le_trans (le_of_lt (by simp)) hx))) ?_
    rw [← J_neg ι 0 p hp _ he]
    exact Derivable.ofSetEq (jset_insert ι)
      (by simpa [hd₂.1] using ih₂ x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs p hp hpT x _
    simp only [fstIdx_axm]
    exact Derivable.wk (jset_formulaSet ι (fv_closed x) hs)
      (insert_sub (mark_mem_jset ι _ s) (J_mem_jset ι hp)) (hT p hpT _ (fv_closed x))

/-- An internal refutation of `T` gives a `U`-derivation of `¬ Mark &x` for some `x`. -/
theorem refutation_jset (T : ArithmeticTheory) [T.Δ₁] (U : Theory ℒₛₑₜ) [U.Δ₁]
    (hT : AxStep ι T U V) (hex : ExStep ι U V) (h : Bootstrapping.Provable T (^⊥ : V)) :
    ∃ x : V, Derivable U (insert (neg ℒₛₑₜ (markAt ι (^&x))) (0 : V)) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  have h₁ := derivation_jset ι T U hT hex hd.2 d le_rfl
  rw [hd.1] at h₁
  have hm : IsFormula ℒₛₑₜ (neg ℒₛₑₜ (markAt ι (^&d))) :=
    IsSemiformula.neg_iff.mpr (markAt_semiformula ι (fv_closed d))
  have hS : IsFormulaSet ℒₛₑₜ (insert (neg ℒₛₑₜ (markAt ι (^&d))) (0 : V)) := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact hm
    · simp at hy
  have h₂ : Derivable U (insert (^⊥ : V) (insert (neg ℒₛₑₜ (markAt ι (^&d))) (0 : V))) := by
    refine Derivable.ofSetEq (fun y => ?_) h₁
    rw [mem_jset, mem_bitInsert_iff, mem_bitInsert_iff]
    simp only [mem_singleton_iff, exists_eq_left, J_falsum]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl h
      · simp at h
  have h₃ : Derivable U (insert (neg ℒₛₑₜ (^⊥ : V)) (insert (neg ℒₛₑₜ (markAt ι (^&d))) (0 : V))) :=
    Derivable.verum (by
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · simp
      · exact hS y hy) (by simp)
  exact Derivable.cut (^⊥ : V) h₂ h₃

end

end ZF209.Internal.Arith
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Typed.lean) -/


section
/-!
# Typed internal Tait-calculus
-/

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FirstOrder.Arithmetic.Bootstrapping

section typed_theory

abbrev tmem (φ : Formula V L) (T : Theory L) [T.Δ₁] : Prop := φ.val ∈ T.Δ₁Class

scoped infix:50 " ∈' " => tmem

end typed_theory

section typed_sequent

variable (V L)

structure Sequent where
  val : V
  val_formulaSet : IsFormulaSet L val

attribute [simp] Sequent.val_formulaSet

variable {V L}

instance : EmptyCollection (Sequent V L) := ⟨⟨∅, by simp⟩⟩

noncomputable instance : Singleton (Formula V L) (Sequent V L) := ⟨fun φ ↦ ⟨{φ.val}, by simp⟩⟩

noncomputable instance : Insert (Formula V L) (Sequent V L) :=
  ⟨fun φ Γ ↦ ⟨insert φ.val Γ.val, by simp⟩⟩

noncomputable instance : Union (Sequent V L) := ⟨fun Γ Δ ↦ ⟨Γ.val ∪ Δ.val, by simp⟩⟩

instance : Membership (Formula V L) (Sequent V L) := ⟨fun Γ φ ↦ (φ.val ∈ Γ.val)⟩

instance : HasSubset (Sequent V L) := ⟨(·.val ⊆ ·.val)⟩

scoped infixr:50 " ⫽ " => Insert.insert

namespace Sequent

variable {Γ Δ : Sequent V L} {φ ψ : Formula V L}

lemma mem_iff : φ ∈ Γ ↔ φ.val ∈ Γ.val := iff_of_eq rfl

lemma subset_iff : Γ ⊆ Δ ↔ Γ.val ⊆ Δ.val := iff_of_eq rfl

@[simp] lemma val_empty : (∅ : (Sequent V L)).val = ∅ := rfl

@[simp] lemma val_singleton (φ : Formula V L) : ({φ} : (Sequent V L)).val = {φ.val} := rfl

@[simp] lemma val_insert (φ : Formula V L) (Γ : (Sequent V L)) :
    (insert φ Γ).val = insert φ.val Γ.val := rfl

@[simp] lemma val_union (Γ Δ : (Sequent V L)) : (Γ ∪ Δ).val = Γ.val ∪ Δ.val := rfl

@[simp] lemma not_mem_empty (φ : Formula V L) : φ ∉ (∅ : (Sequent V L)) := by simp [mem_iff]

@[simp] lemma mem_singleton_iff : φ ∈ ({ψ} : (Sequent V L)) ↔ φ = ψ := by
  simp [mem_iff, Semiformula.val_inj]

@[simp] lemma mem_insert_iff : φ ∈ insert ψ Γ ↔ φ = ψ ∨ φ ∈ Γ := by
  simp [mem_iff, Semiformula.val_inj]

@[simp] lemma mem_union_iff : φ ∈ Γ ∪ Δ ↔ φ ∈ Γ ∨ φ ∈ Δ := by simp [mem_iff]

@[ext] lemma ext (h : ∀ x, x ∈ Γ ↔ x ∈ Δ) : Γ = Δ := by
  rcases Γ with ⟨Γ, hΓ⟩; rcases Δ with ⟨Δ, hΔ⟩
  suffices ∀ x, x ∈ Γ ↔ x ∈ Δ by simpa using mem_ext this
  intro x
  constructor
  · intro hx; simpa using mem_iff.mp <| h ⟨x, hΓ x hx⟩ |>.1 (by simp [mem_iff, hx])
  · intro hx; simpa using mem_iff.mp <| h ⟨x, hΔ x hx⟩ |>.2 (by simp [mem_iff, hx])

lemma ext' (h : Γ.val = Δ.val) : Γ = Δ := by rcases Γ; rcases Δ; simpa using h

lemma insert_empty_eq_singleton : insert φ (∅ : Sequent V L) = {φ} := by ext; simp

noncomputable def shift (s : (Sequent V L)) : (Sequent V L) := ⟨setShift L s.val, by simp⟩

@[simp] lemma shift_empty : (∅ : (Sequent V L)).shift = ∅ := ext' <| by simp [shift]

@[simp] lemma shift_insert : (insert φ Γ).shift = insert φ.shift Γ.shift := ext' <| by simp [shift]

lemma insert_eq_of_mem (h : φ ∈ Γ) : insert φ Γ = Γ := by
  ext; simp only [mem_insert_iff, or_iff_right_iff_imp]; rintro rfl; simpa

end Sequent

end typed_sequent

section typed_derivation

/-- Auxiliary theories for the typed internal proof. -/
structure InternalTheory (V : Type*) (L : Language) [L.Encodable] [L.LORDefinable] where
  theory : Theory L
  Δ₁ : theory.Δ₁

instance : CoeOut (InternalTheory V L) (Theory L) := ⟨InternalTheory.theory⟩

instance (T : InternalTheory V L) : T.theory.Δ₁ := T.Δ₁

variable (V)

def _root_.FFL.FirstOrder.Theory.internalize (T : Theory L) [T.Δ₁] : InternalTheory V L :=
  ⟨T, inferInstance⟩

variable {V}

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp] lemma internalize_theory (T : Theory L) [T.Δ₁] : (T.internalize V).theory = T := rfl

structure TDerivation (T : InternalTheory V L) (Γ : Sequent V L) where
  val : V
  derivationOf : DerivationOf T.theory val Γ.val

attribute [simp] TDerivation.derivationOf

scoped infix:45 " ⊢!ᵈᵉʳ " => TDerivation

def TProof (T : InternalTheory V L) (φ : Formula V L) := T ⊢!ᵈᵉʳ insert φ ∅

scoped infix:45 " ⊢! " => TProof

instance : Entailment (InternalTheory V L) (Formula V L) := ⟨fun T φ ↦ Nonempty (T ⊢! φ)⟩

instance : HasSubset (InternalTheory V L) :=
  ⟨fun T U ↦ T.theory.Δ₁Class (V := V) ⊆ U.theory.Δ₁Class⟩

variable {T U : InternalTheory V L}

noncomputable def _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivable.toTDerivation
    (Γ : Sequent V L) (h : Derivable T.theory Γ.val) : T ⊢!ᵈᵉʳ Γ := by
  choose a ha using h; choose d hd using ha.2
  exact ⟨a, ha.1, d, hd⟩

lemma TDerivation.toDerivable {Γ : (Sequent V L)} (d : T ⊢!ᵈᵉʳ Γ) : Derivable T.theory Γ.val :=
  ⟨d.val, d.derivationOf⟩

lemma TProvable.iff_provable {σ : Formula V L} :
    T ⊢ σ ↔ Provable T.theory σ.val := by
  constructor
  · rintro ⟨b⟩
    simpa [←singleton_eq_insert] using! TDerivation.toDerivable b
  · intro h
    exact ⟨Derivable.toTDerivation _ <| by simpa [←singleton_eq_insert] using! h⟩

alias ⟨toProvable, _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Provable.toTProvable⟩ :=
  TProvable.iff_provable

def proof_to_tDerivation {σ : Formula V L} : T ⊢! σ → T ⊢!ᵈᵉʳ insert σ ∅ := fun x ↦ x

lemma tprovable_iff_provable {T : Theory L} [T.Δ₁] {σ : Formula V L} :
    T.internalize V ⊢ σ ↔ Provable T σ.val := TProvable.iff_provable

lemma tprovable_tquote_iff_provable_quote {T : Theory L} [T.Δ₁] {φ : Proposition L} :
    T.internalize V ⊢ ⌜φ⌝ ↔ Provable T (⌜φ⌝ : V) := TProvable.iff_provable

lemma tprovable_tquote_iff_provable_quote_sentence {T : Theory L} [T.Δ₁] {σ : Sentence L} :
    T.internalize V ⊢ ⌜σ⌝ ↔ Provable T (⌜σ⌝ : V) := TProvable.iff_provable

def TDerivation.toTProof {φ} (d : T ⊢!ᵈᵉʳ insert φ ∅) : T ⊢! φ := d

def TDerivation.of_eq {Γ Δ : Sequent V L} (d : T ⊢!ᵈᵉʳ Γ) (e : Γ = Δ) : T ⊢!ᵈᵉʳ Δ := by
  rcases e; exact d

def TProof.toTDerivation {φ} (d : T ⊢! φ) : T ⊢!ᵈᵉʳ insert φ ∅ := d

namespace TDerivation

variable {Γ Δ : (Sequent V L)} {φ ψ p₀ p₁ p₂ p₃ p₄ : Formula V L}

protected noncomputable def cast {Γ Δ : Bootstrapping.Sequent V L} (e : Γ = Δ) :
    T ⊢!ᵈᵉʳ Γ → T ⊢!ᵈᵉʳ Δ := fun d ↦ by rcases e; exact d

@[simp] lemma cast_val {Γ Δ : Bootstrapping.Sequent V L} (e : Γ = Δ) (d : T ⊢!ᵈᵉʳ Γ) :
    (TDerivation.cast e d).val = d.val := by rcases e; simp [TDerivation.cast]

noncomputable def byAxm (φ) (h : φ ∈' T.theory) (hΓ : φ ∈ Γ) : T ⊢!ᵈᵉʳ Γ :=
  ⟨Bootstrapping.axm Γ.val φ.val, by simp, Derivation.axm (by simp) (by simpa) h⟩

@[simp] lemma byAxm_val (φ) (h : φ ∈' T.theory) (hΓ : φ ∈ Γ) :
    (byAxm φ h hΓ).val = Bootstrapping.axm Γ.val φ.val := rfl

noncomputable def em (φ) (h : φ ∈ Γ := by simp) (hn : ∼φ ∈ Γ := by simp) : T ⊢!ᵈᵉʳ Γ :=
  ⟨axL Γ.val φ.val, by simp, Derivation.axL (by simp) h hn⟩

@[simp] lemma em_val (φ) (h : φ ∈ Γ) (hn : ∼φ ∈ Γ) :
    (em φ h hn : T ⊢!ᵈᵉʳ Γ).val = Bootstrapping.axL Γ.val φ.val := rfl

noncomputable def verum (h : ⊤ ∈ Γ := by simp) : T ⊢!ᵈᵉʳ Γ :=
  ⟨verumIntro Γ.val, by simp, Derivation.verumIntro (by simp) h⟩

@[simp] lemma verum_val (h : ⊤ ∈ Γ) :
    (verum h : T ⊢!ᵈᵉʳ Γ).val = Bootstrapping.verumIntro Γ.val := rfl

noncomputable def and' (H : φ ⋏ ψ ∈ Γ) (dp : T ⊢!ᵈᵉʳ insert φ Γ) (dq : T ⊢!ᵈᵉʳ insert ψ Γ) :
    T ⊢!ᵈᵉʳ Γ :=
  ⟨andIntro Γ.val φ.val ψ.val dp.val dq.val, by simp,
    Derivation.andIntro (by simpa) (by simpa using dp.derivationOf)
      (by simpa using dq.derivationOf)⟩

@[simp] lemma and'_val (H : φ ⋏ ψ ∈ Γ) (dp : T ⊢!ᵈᵉʳ insert φ Γ) (dq : T ⊢!ᵈᵉʳ insert ψ Γ) :
    (and' H dp dq : T ⊢!ᵈᵉʳ Γ).val = andIntro Γ.val φ.val ψ.val dp.val dq.val := rfl

noncomputable def or' (H : φ ⋎ ψ ∈ Γ) (dpq : T ⊢!ᵈᵉʳ insert φ (insert ψ Γ)) : T ⊢!ᵈᵉʳ Γ :=
  ⟨orIntro Γ.val φ.val ψ.val dpq.val, by simp,
    Derivation.orIntro (by simpa) (by simpa using dpq.derivationOf)⟩

@[simp] lemma or'_val (H : φ ⋎ ψ ∈ Γ) (dpq : T ⊢!ᵈᵉʳ insert φ (insert ψ Γ)) :
    (or' H dpq : T ⊢!ᵈᵉʳ Γ).val = orIntro Γ.val φ.val ψ.val dpq.val := rfl

noncomputable def all' {φ : Semiformula V L 1} (H : ∀¹ φ ∈ Γ)
    (dp : T ⊢!ᵈᵉʳ insert φ.free Γ.shift) : T ⊢!ᵈᵉʳ Γ :=
  ⟨allIntro Γ.val φ.val dp.val, by simp,
    Derivation.allIntro (by simpa) (by simpa using! dp.derivationOf)⟩

@[simp] lemma all'_val {φ : Semiformula V L 1} (H : ∀¹ φ ∈ Γ)
    (dp : T ⊢!ᵈᵉʳ insert φ.free Γ.shift) :
    (all' H dp : T ⊢!ᵈᵉʳ Γ).val = allIntro Γ.val φ.val dp.val := rfl

noncomputable def exs' {φ : Semiformula V L 1} (H : ∃¹ φ ∈ Γ) (t : Term V L)
    (dp : T ⊢!ᵈᵉʳ insert (φ.subst ![t]) Γ) : T ⊢!ᵈᵉʳ Γ :=
  ⟨exsIntro Γ.val φ.val t.val dp.val, by simp,
    Derivation.exsIntro (by simpa) (by simp) (by simpa using! dp.derivationOf)⟩

@[simp] lemma exs'_val {φ : Semiformula V L 1} (H : ∃¹ φ ∈ Γ) (t : Term V L)
    (dp : T ⊢!ᵈᵉʳ insert (φ.subst ![t]) Γ) :
    (exs' H t dp : T ⊢!ᵈᵉʳ Γ).val = exsIntro Γ.val φ.val t.val dp.val := rfl

noncomputable def wk (d : T ⊢!ᵈᵉʳ Δ) (h : Δ ⊆ Γ) : T ⊢!ᵈᵉʳ Γ :=
  ⟨wkRule Γ.val d.val, by simp, Derivation.wkRule (s' := Δ.val) (by simp) (by simpa) (by simp)⟩

@[simp] lemma wk_val (d : T ⊢!ᵈᵉʳ Δ) (h : Δ ⊆ Γ) : (wk d h).val = wkRule Γ.val d.val := rfl

noncomputable def shift (d : T ⊢!ᵈᵉʳ Γ) : T ⊢!ᵈᵉʳ Γ.shift :=
  ⟨shiftRule Γ.shift.val d.val, by simp, Derivation.shiftRule (by simp)⟩

@[simp] lemma shift_val (d : T ⊢!ᵈᵉʳ Γ) : (shift d).val = shiftRule Γ.shift.val d.val := rfl

noncomputable def cut (d₁ : T ⊢!ᵈᵉʳ insert φ Γ) (d₂ : T ⊢!ᵈᵉʳ insert (∼φ) Γ) : T ⊢!ᵈᵉʳ Γ :=
  ⟨cutRule Γ.val φ.val d₁.val d₂.val, by simp,
    Derivation.cutRule (by simpa using d₁.derivationOf) (by simpa using d₂.derivationOf)⟩

@[simp] lemma cut_val (d₁ : T ⊢!ᵈᵉʳ insert φ Γ) (d₂ : T ⊢!ᵈᵉʳ insert (∼φ) Γ) :
    (cut d₁ d₂).val = cutRule Γ.val φ.val d₁.val d₂.val := rfl

noncomputable def and (dp : T ⊢!ᵈᵉʳ insert φ Γ) (dq : T ⊢!ᵈᵉʳ insert ψ Γ) :
    T ⊢!ᵈᵉʳ insert (φ ⋏ ψ) Γ :=
  Derivable.toTDerivation _
    <| by simpa using Derivable.and (by simpa using dp.toDerivable) (by simpa using dq.toDerivable)

noncomputable def or (dpq : T ⊢!ᵈᵉʳ insert φ (insert ψ Γ)) : T ⊢!ᵈᵉʳ insert (φ ⋎ ψ) Γ :=
  Derivable.toTDerivation _ <| by simpa using Derivable.or (by simpa using dpq.toDerivable)

noncomputable def all {φ : Semiformula V L 1} (dp : T ⊢!ᵈᵉʳ insert φ.free Γ.shift) :
    T ⊢!ᵈᵉʳ insert (∀¹ φ) Γ :=
  Derivable.toTDerivation _ <| by
    simpa using! Derivable.all (by simp) (by simpa using! dp.toDerivable)

noncomputable def exs {φ : Semiformula V L 1} (t : Term V L)
    (dp : T ⊢!ᵈᵉʳ insert (φ.subst ![t]) Γ) : T ⊢!ᵈᵉʳ insert (∃¹ φ) Γ :=
  Derivable.toTDerivation _ <| by
    simpa using! Derivable.exs (by simp) t.isSemiterm (by simpa using! dp.toDerivable)

def ofSubset (h : T ⊆ U) (d : T ⊢!ᵈᵉʳ Γ) : U ⊢!ᵈᵉʳ Γ where
  val := d.val
  derivationOf := ⟨d.derivationOf.1, d.derivationOf.2.of_ss h⟩

noncomputable def cut' (d₁ : T ⊢!ᵈᵉʳ insert φ Γ) (d₂ : T ⊢!ᵈᵉʳ insert (∼φ) Δ) : T ⊢!ᵈᵉʳ Γ ∪ Δ :=
  cut (φ := φ) (d₁.wk (by intro x; simp; tauto)) (d₂.wk (by intro x; simp; tauto))

noncomputable def modusPonens (dpq : T ⊢!ᵈᵉʳ insert (φ 🡒 ψ) Γ) (dp : T ⊢!ᵈᵉʳ insert φ Γ) :
    T ⊢!ᵈᵉʳ insert ψ Γ := by
  let d : T ⊢!ᵈᵉʳ insert (φ 🡒 ψ) (insert ψ Γ) :=
    dpq.wk (insert_subset_insert_of_subset _ <| by simp)
  let b : T ⊢!ᵈᵉʳ insert (∼(φ 🡒 ψ)) (insert ψ Γ) := by
    simp only [Semiformula.imp_def, LogicalConnective.DeMorgan.or, LogicalNeutral.DeMorgan.neg]
    exact and (dp.wk (insert_subset_insert_of_subset _ <| by simp))
      (em ψ (by simp) (by simp))
  exact cut d b

def ofEq (d : T ⊢!ᵈᵉʳ Γ) (h : Γ = Δ) : T ⊢!ᵈᵉʳ Δ := h ▸ d

noncomputable def rotate₁ (d : T ⊢!ᵈᵉʳ p₀ ⫽ p₁ ⫽ Γ) : T ⊢!ᵈᵉʳ p₁ ⫽ p₀ ⫽ Γ :=
  ofEq d (by ext x; simp; tauto)

noncomputable def rotate₂ (d : T ⊢!ᵈᵉʳ p₀ ⫽ p₁ ⫽ p₂ ⫽ Γ) : T ⊢!ᵈᵉʳ p₂ ⫽ p₁ ⫽ p₀ ⫽ Γ :=
  ofEq d (by ext x; simp; tauto)

noncomputable def rotate₃ (d : T ⊢!ᵈᵉʳ p₀ ⫽ p₁ ⫽ p₂ ⫽ p₃ ⫽ Γ) : T ⊢!ᵈᵉʳ p₃ ⫽ p₁ ⫽ p₂ ⫽ p₀ ⫽ Γ :=
  ofEq d (by ext x; simp; tauto)

noncomputable def orInv (d : T ⊢!ᵈᵉʳ φ ⋎ ψ ⫽ Γ) : T ⊢!ᵈᵉʳ φ ⫽ ψ ⫽ Γ := by
  have b : T ⊢!ᵈᵉʳ φ ⋎ ψ ⫽ φ ⫽ ψ ⫽ Γ := wk d (by intro x; simp; tauto)
  have : T ⊢!ᵈᵉʳ ∼(φ ⋎ ψ) ⫽ φ ⫽ ψ ⫽ Γ := by
    simp only [LogicalConnective.DeMorgan.or]
    apply and (em φ) (em ψ)
  exact cut b this

noncomputable def specialize {φ : Semiformula V L 1} (b : T ⊢!ᵈᵉʳ (∀¹ φ) ⫽ Γ) (t : Term V L) :
    T ⊢!ᵈᵉʳ φ.subst ![t] ⫽ Γ := by
  apply TDerivation.cut (φ := (∀¹ φ))
  · exact (TDerivation.wk b <| by intro x; simp; tauto)
  · rw [Semiformula.neg_all]
    apply TDerivation.exs t
    apply TDerivation.em (φ.subst ![t])

end TDerivation

namespace TProof

variable {T U : InternalTheory V L} {φ ψ : Formula V L}

/-- Condition D2 -/
noncomputable def modusPonens (d : T ⊢! φ 🡒 ψ) (b : T ⊢! φ) : T ⊢! ψ := TDerivation.modusPonens d b

noncomputable def byAxm {φ : Formula V L} (h : φ ∈' T.theory) : T ⊢! φ :=
  TDerivation.byAxm φ h (by simp)

noncomputable def ofSubset (h : T ⊆ U) {φ : Formula V L} : T ⊢! φ → U ⊢! φ := TDerivation.ofSubset h

lemma of_subset (h : T ⊆ U) {φ : Formula V L} : T ⊢ φ → U ⊢ φ := Nonempty.map (ofSubset h)

instance : Entailment.ModusPonens T := ⟨fun ⟨d⟩ ⟨b⟩ ↦ ⟨modusPonens d b⟩⟩

instance : Entailment.NegationEquiv T where
  neg_equiv {φ} := by
    suffices T ⊢! (φ ⋎ ∼φ ⋎ ⊥) ⋏ (φ ⋏ ⊤ ⋎ ∼φ) from
      ⟨by simpa [Axioms.NegEquiv, FFL.LogicalConnective.iff, Semiformula.imp_def]⟩
    apply TDerivation.and
    · apply TDerivation.or
      apply TDerivation.rotate₁
      apply TDerivation.or
      exact TDerivation.em φ
    · apply TDerivation.or
      apply TDerivation.and
      · exact TDerivation.em φ
      · exact TDerivation.verum

instance : Entailment.Minimal T where
  verum := ⟨TDerivation.toTProof <| TDerivation.verum⟩
  implyK {φ ψ} := ⟨by
    simp only [Axioms.ImplyK, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    exact TDerivation.em φ⟩
  implyS {φ ψ r} := ⟨by
    simp only [Axioms.ImplyS, Semiformula.imp_def, LogicalConnective.DeMorgan.or,
      LogicalNeutral.DeMorgan.neg]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₂
    apply TDerivation.and
    · exact TDerivation.em φ
    · apply TDerivation.rotate₃
      apply TDerivation.and
      · exact TDerivation.em φ
      · apply TDerivation.and
        · exact TDerivation.em ψ
        · exact TDerivation.em r⟩
  and₁ {φ ψ} := ⟨by
    simp only [Axioms.AndElim₁, Semiformula.imp_def, LogicalConnective.DeMorgan.and]
    apply TDerivation.or
    apply TDerivation.or
    exact TDerivation.em φ⟩
  and₂ {φ ψ} := ⟨by
    simp only [Axioms.AndElim₂, Semiformula.imp_def, LogicalConnective.DeMorgan.and]
    apply TDerivation.or
    apply TDerivation.or
    exact TDerivation.em ψ⟩
  and₃ {φ ψ} := ⟨by
    simp only [Axioms.AndInst, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.and
    · exact TDerivation.em φ
    · exact TDerivation.em ψ⟩
  or₁ {φ ψ} := ⟨by
    simp only [Axioms.OrInst₁, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    exact TDerivation.em φ⟩
  or₂ {φ ψ} := ⟨by
    suffices T ⊢! ∼ψ ⋎ φ ⋎ ψ by
      simpa [Axioms.OrInst₂, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    exact TDerivation.em ψ⟩
  or₃ {φ ψ r} := ⟨by
    suffices T ⊢! φ ⋏ ∼r ⋎ ψ ⋏ ∼r ⋎ ∼φ ⋏ ∼ψ ⋎ r by
      simpa [Axioms.OrElim, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.and
    · apply TDerivation.rotate₃
      apply TDerivation.and
      · exact TDerivation.em φ
      · exact TDerivation.em r
    · apply TDerivation.rotate₂
      apply TDerivation.and
      · exact TDerivation.em ψ
      · exact TDerivation.em r⟩

instance : Entailment.Cl T where
  dne {φ} := ⟨by simpa [Axioms.DNE, Semiformula.imp_def] using! TDerivation.or (TDerivation.em φ)⟩

noncomputable def exsIntro (φ : Semiformula V L 1) (t : Term V L) (b : T ⊢! φ.subst ![t]) :
    T ⊢! (∃¹ φ) :=
  TDerivation.exs t b

lemma ex_intro! (φ : Semiformula V L 1) (t : Term V L) (b : T ⊢ φ.subst ![t]) : T ⊢ (∃¹ φ) :=
  Nonempty.map (exsIntro _ t) b

noncomputable def specialize {φ : Semiformula V L 1} (b : T ⊢! ∀¹ φ) (t : Term V L) :
    T ⊢! φ.subst ![t] :=
  TDerivation.specialize b t

noncomputable def specialize₂ {φ : Semiformula V L 2} (b : T ⊢! ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢! φ.subst ![t, u] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![u]) φ := by simpa using specialize b u
  simpa [Semiformula.substs_substs] using specialize this t

noncomputable def specialize₃ {φ : Semiformula V L 3} (b : T ⊢! ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ : Term V L) :
    T ⊢! φ.subst ![t₁, t₂, t₃] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![t₂, t₃]) φ := by
    simpa using specialize₂ b t₂ t₃;
  simpa [Semiformula.substs_substs] using specialize this t₁;

noncomputable def specialize₄ {φ : Semiformula V L 4} (b : T ⊢! ∀¹ ∀¹ ∀¹ ∀¹ φ)
    (t₁ t₂ t₃ t₄ : Term V L) : T ⊢! φ.subst ![t₁, t₂, t₃, t₄] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![t₂, t₃, t₄]) φ := by
    simpa using specialize₃ b t₂ t₃ t₄;
  simpa [Semiformula.substs_substs] using specialize this t₁;

lemma specialize! {φ : Semiformula V L 1} (b : T ⊢ (∀¹ φ)) (t : Term V L) : T ⊢ φ.subst ![t] :=
  Nonempty.map (specialize · t) b

lemma specialize₂! {φ : Semiformula V L 2} (b : T ⊢ ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢ φ.subst ![t, u] := Nonempty.map (specialize₂ · t u) b

lemma specialize₃! {φ : Semiformula V L 3} (b : T ⊢ ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ : Term V L) :
    T ⊢ φ.subst ![t₁, t₂, t₃] := Nonempty.map (specialize₃ · t₁ t₂ t₃) b

lemma specialize₄! {φ : Semiformula V L 4} (b : T ⊢ ∀¹ ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ t₄ : Term V L) :
    T ⊢ φ.subst ![t₁, t₂, t₃, t₄] := Nonempty.map (specialize₄ · t₁ t₂ t₃ t₄) b

noncomputable def shift {φ : Formula V L} (d : T ⊢! φ) : T ⊢! φ.shift := by
  simpa using! TDerivation.shift d

lemma shift! {φ : Formula V L} (d : T ⊢ φ) : T ⊢ φ.shift := Nonempty.map shift d

noncomputable def all {φ : Semiformula V L 1} (dp : T ⊢! φ.free) : T ⊢! ∀¹ φ :=
  TDerivation.all (by simpa using! dp)

noncomputable def all₂ {φ : Semiformula V L 2}
    (d : T ⊢! φ.shift.shift.subst ![Semiterm.fvar 0, Semiterm.fvar 1]) : T ⊢! ∀¹ ∀¹ φ := by
  apply all
  suffices
      T ⊢! ∀¹ Semiformula.subst ![Semiterm.bvar 0, Semiterm.fvar 0] φ.shift by
    simpa [Semiformula.free, SemitermVec.q, Semiformula.shift_substs, Semiformula.substs_substs]
  apply all
  simpa [Semiformula.free, SemitermVec.q, Semiformula.shift_substs, Semiformula.substs_substs]

lemma all₂! {φ : Semiformula V L 2}
    (d : T ⊢ φ.shift.shift.subst ![Semiterm.fvar 0, Semiterm.fvar 1]) : T ⊢ ∀¹ ∀¹ φ :=
  Nonempty.map all₂ d

lemma all! {φ : Semiformula V L 1} (dp : T ⊢ φ.free) : T ⊢ ∀¹ φ := Nonempty.map all dp

noncomputable def specialize_shift {φ : Semiformula V L 1} (b : T ⊢! ∀¹ φ) (t : Term V L) :
    T ⊢! φ.shift.subst ![t] := by
  have : T ⊢! ∀¹ φ.shift := by simpa using shift b
  exact specialize this t

noncomputable def specialize₂_shift {φ : Semiformula V L 2} (b : T ⊢! ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢! φ.shift.shift.subst ![t, u] := by
  have : T ⊢! ∀¹ ∀¹ φ.shift.shift := by simpa using shift (shift b)
  exact specialize₂ this t u

lemma specialize₂_shift! {φ : Semiformula V L 2} (b : T ⊢ ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢ φ.shift.shift.subst ![t, u] := Nonempty.map (specialize₂_shift · t u) b

noncomputable def generalizeAux {C : Formula V L} {φ : Semiformula V L 1}
    (dp : T ⊢! C.shift 🡒 φ.free) : T ⊢! C 🡒 ∀¹ φ := by
  rw [Semiformula.imp_def] at dp ⊢
  apply TDerivation.or
  apply TDerivation.rotate₁
  apply TDerivation.all
  exact TDerivation.wk (TDerivation.orInv dp) (by intro x; simp; tauto)

lemma conj_shift (Γ : List (Formula V L)) : (⋀Γ).shift = ⋀(Γ.map .shift) := by
    induction Γ using List.induction_with_singleton
    case hnil => simp
    case hsingle => simp [List.conj₂]
    case hcons φ ps hps ih =>
      simp [hps, ih]

lemma generalize! {Γ} {φ : Semiformula V L 1} (d : Γ.map .shift ⊢[T] φ.free) : Γ ⊢[T] ∀¹ φ := by
  obtain ⟨b⟩ := Entailment.FiniteContext.provable_iff.mp d
  exact Entailment.FiniteContext.provable_iff.mpr ⟨generalizeAux (by simpa [conj_shift] using b)⟩

noncomputable def specializeWithCtxAux {C : Formula V L} {φ : Semiformula V L 1}
    (d : T ⊢! C 🡒 ∀¹ φ) (t : Term V L) : T ⊢! C 🡒 φ.subst ![t] := by
  rw [Semiformula.imp_def] at d ⊢
  apply TDerivation.or
  apply TDerivation.rotate₁
  apply TDerivation.specialize
  exact TDerivation.wk (TDerivation.orInv d) (by intro x; simp; tauto)

lemma specialize_with_ctx! {Γ} {φ : Semiformula V L 1} (d : Γ ⊢[T] (∀¹ φ)) (t) :
    Γ ⊢[T] φ.subst ![t] :=
  Nonempty.map (specializeWithCtxAux · t) d

open Entailment.FiniteContext

open Classical in
theorem all_imp_all! {Γ} {φ ψ : Semiformula V L 1} (d : Γ.map .shift ⊢[T] φ.free 🡒 ψ.free) :
    Γ ⊢[T] ∀¹ φ 🡒 ∀¹ ψ := by
  apply deduct
  apply generalize!
  suffices ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] ψ.free by simpa
  have hφ : ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] φ.free := by
    apply specialize_with_ctx!
    apply by_axm₀
  have h : ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] φ.free 🡒 ψ.free :=
    Entailment.FiniteContext.weakening (by simp) d
  exact h ⨀ hφ

open Classical in
theorem exs_imp_exs! {Γ} {φ ψ : Semiformula V L 1} (d : Γ.map .shift ⊢[T] φ.free 🡒 ψ.free) :
    Γ ⊢[T] ∃¹ φ 🡒 ∃¹ ψ := by
  apply Entailment.C_of_CNN
  suffices Γ ⊢[T] ∀¹ ∼ψ 🡒 ∀¹ ∼φ by simpa
  apply all_imp_all!
  apply Entailment.C_of_CNN
  simpa [Semiformula.free] using d

open Classical in
noncomputable def exs {φ : Semiformula V L 1} (t) (dp : T ⊢! φ.subst ![t]) : T ⊢! ∃¹ φ :=
  TDerivation.exs t (by simpa using! dp)

open Classical in
lemma exs! {φ : Semiformula V L 1} (t) (dp : T ⊢ φ.subst ![t]) : T ⊢ ∃¹ φ := Nonempty.map (exs t) dp

variable (A : InternalTheory V ℒₒᵣ) {m : ℕ}

open Bootstrapping.Arithmetic

open _root_.FFL.FirstOrder.Entailment

open Classical in
lemma substItrDisj_right {i z : V}
    (w : TermVec V ℒₒᵣ m) (φ : Semiformula V ℒₒᵣ (m + 1)) (hi : i < z) :
    A ⊢ φ.subst (𝕹 i :> w) 🡒 φ.substItrDisj w z :=
  Provable.toTProvable <| Derivable.toProvable <| by
    apply Derivable.or
    apply Derivable.exchange
    apply Derivable.disj (L := ℒₒᵣ) (i := z - (i + 1)) _
    · intro i hi
      have hi : i < z := by simpa using hi
      rw [substItr_nth _ _ _ hi]
      exact φ.isSemiformula.subst (w.isSemitermVec.adjoin (by simp))
    · simpa using pos_of_gt hi
    · have : z - (i + 1) < z := by simpa using pos_of_gt hi
      rw [substItr_nth _ _ _ this]
      have : z - (z - (i + 1) + 1) = i := sub_succ_lt_selfs hi
      simp only [this, Nat.succ_eq_add_one, Semiformula.val_substs, SemitermVec.val_succ,
        Matrix.head_cons, Matrix.tail_cons]
      apply Derivable.em (L := ℒₒᵣ) (p := subst ℒₒᵣ (numeral i ∷ SemitermVec.val w) φ.val)
      · simpa using φ.isSemiformula_succ.subst (w.isSemitermVec.adjoin (numeral_semiterm 0 i))
      · simp
      · simp

open Classical in
lemma substItrDisj_right_intro {ψ} {i z : V} {w : TermVec V ℒₒᵣ m} {φ : Semiformula V ℒₒᵣ (m + 1)}
    (hi : i < z) (h : A ⊢ ψ 🡒 φ.subst (𝕹 i :> w)) :
    A ⊢ ψ 🡒 φ.substItrDisj w z :=
  Entailment.C_trans h (substItrDisj_right A w φ hi)

open Classical in
lemma substItrConj_right_intro {ψ} {w : TermVec V ℒₒᵣ m} {φ : Semiformula V ℒₒᵣ (m + 1)} {z : V}
    (h : ∀ i < z, A ⊢ ψ 🡒 φ.subst (𝕹 i :> w)) :
    A ⊢ ψ 🡒 φ.substItrConj w z := Provable.toTProvable <| Derivable.toProvable <| by
  apply Derivable.or
  apply Derivable.exchange
  apply Derivable.conj
  · simp
  · intro i hi
    have hi : i < z := by simpa using hi
    rw [substItr_nth _ _ _ hi]
    apply Derivable.exchange
    obtain ⟨b⟩ : A ⊢ ∼ψ ⋎ Semiformula.subst (typedNumeral (z - (i + 1)) :> w) φ :=
      h (z - (i + 1)) (by simp [pos_of_gt hi])
    simpa using (TDerivation.orInv (proof_to_tDerivation b)).toDerivable

open Classical in
lemma substItrDisj_left_intro {ψ} {w : TermVec V ℒₒᵣ m} {φ : Semiformula V ℒₒᵣ (m + 1)} {z : V}
    (h : ∀ i < z, A ⊢ φ.subst (𝕹 i :> w) 🡒 ψ) :
    A ⊢ φ.substItrDisj w z 🡒 ψ := by
  apply Entailment.C_of_CNN
  simp only [Semiformula.substItrDisj_neg]
  apply substItrConj_right_intro
  intro i hi
  apply Entailment.C_of_CNN
  simpa using h i hi

end TProof

end typed_derivation

end FirstOrder.Arithmetic.Bootstrapping

end FFL
end

section
/-! unit: Foundation.FirstOrder.LK.Simplified (from Vendor/Foundation/FirstOrder/LK/Simplified.lean) -/
section

/-! # Alternative definition of proof -/

namespace FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

section derivation2

inductive LK2.Derivation (T : Theory L) : Finset (Proposition L) → Type _
| closed (Γ) (φ : Proposition L) : φ ∈ Γ → ∼φ ∈ Γ → LK2.Derivation T Γ
| axm {Γ} (φ : Sentence L) : φ ∈ T → (φ : Proposition L) ∈ Γ → LK2.Derivation T Γ
| verum {Γ} : ⊤ ∈ Γ → LK2.Derivation T Γ
| and {Γ} {φ ψ : Proposition L} : φ ⋏ ψ ∈ Γ → LK2.Derivation T (insert φ Γ) →
    LK2.Derivation T (insert ψ Γ) → LK2.Derivation T Γ
| or {Γ} {φ ψ : Proposition L} : φ ⋎ ψ ∈ Γ → LK2.Derivation T (insert φ (insert ψ Γ)) →
    LK2.Derivation T Γ
| all {Γ} {φ : Semiproposition L 1} : ∀¹ φ ∈ Γ →
    LK2.Derivation T (insert (Rewriting.free φ) (Γ.image Rewriting.shift)) → LK2.Derivation T Γ
| exs {Γ} {φ : Semiproposition L 1} : ∃¹ φ ∈ Γ → (t : SyntacticTerm L) →
    LK2.Derivation T (insert ((φ ⇜ ![t])) Γ) → LK2.Derivation T Γ
| wk {Δ Γ} : LK2.Derivation T Δ → Δ ⊆ Γ → LK2.Derivation T Γ
| shift {Γ} : LK2.Derivation T Γ → LK2.Derivation T (Γ.image Rewriting.shift)
| cut {Γ φ} : LK2.Derivation T (insert φ Γ) → LK2.Derivation T (insert (∼φ) Γ) → LK2.Derivation T Γ

scoped infix:45 " ⟹₂ " => LK2.Derivation

abbrev LK2.Derivable (T : Theory L) (Γ : Finset (Proposition L)) := Nonempty (T ⟹₂ Γ)

scoped infix:45 " ⟹₂! " => LK2.Derivable

abbrev _root_.FFL.FirstOrder.Theory.Proof2 (T : Theory L) (φ : Proposition L) := T ⟹₂ {φ}

scoped infix: 45 " ⊢₂! " => Theory.Proof2

variable {T : Theory L} {Γ : LK.Sequent L} {φ : Proposition L}

lemma shifts_toFinset_eq_image_shift (Γ : LK.Sequent L) :
    Γ⁺.toFinset = Γ.toFinset.image Rewriting.shift := by ext φ; simp [Rewriting.shifts]

def LK.Derivation.toDerivation2 (T) {Γ : LK.Sequent L} : (LK.Derivation (Γ))→ T ⟹₂ Γ.toFinset
  | LK.Derivation.identity R v => LK2.Derivation.closed _ (Semiformula.rel R v) (by simp) (by simp)
  | LK.Derivation.verum => LK2.Derivation.verum (by simp)
  | LK.Derivation.and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq =>
    LK2.Derivation.and (φ := φ) (ψ := ψ) (by simp)
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T dp) (by intro x hx; simp_all; tauto))
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T dq) (by intro x hx; simp_all; tauto))
  | LK.Derivation.or (Γ := Γ) (φ := φ) (ψ := ψ) dpq =>
    LK2.Derivation.or (φ := φ) (ψ := ψ) (by simp)
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T dpq)
      (by intro x hx; simp_all; tauto))
  | LK.Derivation.all (Γ := Γ) (φ := φ) dp =>
    LK2.Derivation.all (φ := φ) (by simp)
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T dp)
        (by
          intro x hx
          simp [shifts_toFinset_eq_image_shift] at hx ⊢
          aesop))
  | LK.Derivation.exs (Γ := Γ) (φ := φ) (t := t) dp =>
    LK2.Derivation.exs (φ := φ) (by simp) t
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T dp) (by intro x hx; simp_all; tauto))
  | LK.Derivation.contraction d =>
    LK2.Derivation.wk (LK.Derivation.toDerivation2 T d) (by intro x hx; simpa using hx)
  | LK.Derivation.weakening d =>
    LK2.Derivation.wk (LK.Derivation.toDerivation2 T d) (by intro x hx; simp_all)
  | LK.Derivation.cut (Γ := Γ) (Δ := Δ) (φ := φ) d₁ d₂ =>
    LK2.Derivation.cut (φ := φ)
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T d₁) (by intro x hx; simp_all; tauto))
      (LK2.Derivation.wk (LK.Derivation.toDerivation2 T d₂) (by intro x hx; simp_all; tauto))

namespace LK2.Derivation

structure ProofData (T : Theory L) (Γ : Finset (Proposition L)) where
  axioms : Multiset (Sentence L)
  axioms_mem : ∀ ψ ∈ axioms, ψ ∈ T
  derivation : (LK.Derivation (Γ.1 + ∼LK.Sequent.embed axioms))

noncomputable def cast {Γ Δ : Finset (Proposition L)} (d : T ⟹₂ Γ)
    (h : Γ = Δ := by simp) : T ⟹₂ Δ := h ▸ d

omit [L.DecidableEq] in
@[simp] lemma shifts_tilde_embed (A : Multiset (Sentence L)) :
    (∼LK.Sequent.embed A)⁺ = ∼LK.Sequent.embed A := by
  simp [Rewriting.shifts, LK.Sequent.embed, Multiset.tilde_def]

@[reducible] noncomputable def cutManyProof (A : Multiset (Sentence L))
    (hA : ∀ ψ ∈ A, ψ ∈ T)
    (d : T ⟹₂ (insert (φ : Proposition L) (∼LK.Sequent.embed A).toFinset)) : T ⟹₂ {φ} :=
  -- Multiset induction cannot eliminate into the Type-valued derivation family.
  let rec go : (l : List (Sentence L)) → (∀ ψ ∈ l, ψ ∈ T) →
      T ⟹₂ (insert (φ : Proposition L) (∼LK.Sequent.embed (l : Multiset _)).toFinset) →
      T ⟹₂ {φ}
    | [], _, d => LK2.Derivation.cast d (by simp)
    | ψ :: l, hl, d =>
        have ax : T ⟹₂ insert (ψ : Proposition L)
            (insert φ (∼LK.Sequent.embed (l : Multiset _)).toFinset) :=
          LK2.Derivation.axm ψ (hl ψ (by simp)) (by simp)
        have dn : T ⟹₂ insert (∼(ψ : Proposition L))
            (insert φ (∼LK.Sequent.embed (l : Multiset _)).toFinset) := by
          refine LK2.Derivation.cast d ?_
          ext x
          have hneg : ∼x = Rewriting.emb ψ ↔ x = ∼Rewriting.emb ψ := by grind
          simp [LK.Sequent.embed, hneg, or_left_comm]
        have c : T ⟹₂ insert φ (∼LK.Sequent.embed (l : Multiset _)).toFinset := by
          exact LK2.Derivation.cast (LK2.Derivation.cut ax dn) (by ext x; simp)
        go l (by simp_all) c
  go A.toList (by simpa using hA) <| LK2.Derivation.cast d (by ext x; simp)

noncomputable def toProofData {Γ : Finset (Proposition L)} : T ⟹₂ Γ →
    ProofData T Γ
  | closed _ φ hp hn =>
      ⟨0, by simp, (LK.Derivation.eta φ).contra default (by
        intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx <;> simp_all)⟩
  | axm φ hT hΓ =>
      ⟨(Multiset.atom (φ)), by simp [hT],
        (LK.Derivation.eta (φ : Proposition L)).contra default (by
          intro x hx
          rcases Multiset.mem_add.mp hx with hx | hx <;> simp_all)⟩
  | verum h =>
      ⟨0, by simp, LK.Derivation.verum.contra default (by intro x hx; simp_all)⟩
  | and (φ := φ) (ψ := ψ) h dφ dψ => by
      rcases toProofData dφ with ⟨A, hA, bφ⟩
      rcases toProofData dψ with ⟨B, hB, bψ⟩
      refine ⟨A + B, by simp; grind, ?_⟩
      have bφ' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed (A + B)) + (Multiset.atom (φ)))):=
        bφ.contra default (by intro x hx; simp_all [LK.Sequent.embed]; aesop)
      have bψ' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed (A + B)) + (Multiset.atom (ψ)))):=
        bψ.contra default (by intro x hx; simp_all [LK.Sequent.embed]; aesop)
      exact Structural.absorb (LK.Derivation.and bφ' bψ') (Multiset.mem_add.mpr <| Or.inl h)
  | or (φ := φ) (ψ := ψ) h d => by
      rcases toProofData d with ⟨A, hA, b⟩
      refine ⟨A, hA, ?_⟩
      have b' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed A) + (Multiset.atom (φ) + Multiset.atom (ψ)))):=
        b.contra default (by intro x hx; simp_all; aesop)
      exact Structural.absorb (LK.Derivation.or b') (Multiset.mem_add.mpr <| Or.inl h)
  | all (φ := φ) h d => by
      rcases toProofData d with ⟨A, hA, b⟩
      refine ⟨A, hA, ?_⟩
      have b' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed A)⁺ + (Multiset.atom (Rewriting.free φ)))):=
        b.contra default (by
          rw [Rewriting.shifts_add, shifts_tilde_embed]
          intro x hx
          simp [Rewriting.shifts] at hx ⊢
          aesop)
      exact Structural.absorb (LK.Derivation.all b') (Multiset.mem_add.mpr <| Or.inl h)
  | exs (φ := φ) h t d => by
      rcases toProofData d with ⟨A, hA, b⟩
      refine ⟨A, hA, ?_⟩
      have b' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed A) + (Multiset.atom ((φ ⇜ ![t]))))):=
        b.contra default (by intro x hx; simp_all; aesop)
      exact Structural.absorb (LK.Derivation.exs (t := t) b') (Multiset.mem_add.mpr <| Or.inl h)
  | wk d h => by
      rcases toProofData d with ⟨A, hA, b⟩
      exact ⟨A, hA, b.contra default (by intro x hx; simp_all; aesop)⟩
  | shift (Γ := Γ) d => by
      rcases toProofData d with ⟨A, hA, b⟩
      refine ⟨A, hA, b.shift.contra default ?_⟩
      rw [Rewriting.shifts_add, shifts_tilde_embed]
      intro x hx
      simpa [Rewriting.shifts] using hx
  | cut (φ := φ) d dn => by
      rcases toProofData d with ⟨A, hA, b⟩
      rcases toProofData dn with ⟨B, hB, bn⟩
      refine ⟨A + B, by simp; grind, ?_⟩
      have b' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed (A + B)) + (Multiset.atom (φ)))):=
        b.contra default (by intro x hx; simp_all [LK.Sequent.embed]; aesop)
      have bn' : (LK.Derivation ((Γ.1 + ∼LK.Sequent.embed (A + B)) + (Multiset.atom (∼φ)))):=
        bn.contra default (by intro x hx; simp_all [LK.Sequent.embed]; aesop)
      exact (LK.Derivation.cut (Γ := Γ.1 + ∼LK.Sequent.embed (A + B))
        (Δ := Γ.1 + ∼LK.Sequent.embed (A + B)) (φ := φ) b' bn').contra default
        (by intro x hx; simp_all)

end LK2.Derivation

namespace Theory

noncomputable def Proof.toProof2 {φ : Sentence L} (b : T.Proof φ) : T ⊢₂! (φ : Proposition L) :=
  LK2.Derivation.cutManyProof b.axioms b.axioms_mem <|
    LK2.Derivation.cast (LK.Derivation.toDerivation2 T b.derivation) (by
      ext x
      simp [LK.Sequent.embed, Multiset.map_tilde_comm])

noncomputable def Proof2.toProof {φ : Sentence L} (d : T ⊢₂! (φ : Proposition L)) : T.Proof φ := by
  rcases LK2.Derivation.toProofData d with ⟨A, hA, b⟩
  exact ⟨A, hA, LK.Derivation.cast b (by
    simp [LK.Sequent.embed, Multiset.atom_eq_singleton, Multiset.map_tilde_comm])⟩

end Theory

lemma provable_iff_derivable2 {φ : Sentence L} : T ⊢ φ ↔ Nonempty (T ⊢₂! (φ : Proposition L)) := by
  exact ⟨fun ⟨b⟩ ↦ ⟨b.toProof2⟩, fun ⟨d⟩ ↦ ⟨d.toProof⟩⟩

end derivation2

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Coding (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Coding.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]

variable {T : Theory L} [T.Δ₁]

namespace LK2.Derivation

variable (V)

noncomputable def Sequent.quote (Γ : Finset (Proposition L)) : V := ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V)

noncomputable instance : GödelQuote (Finset (Proposition L)) V := ⟨Sequent.quote V⟩

omit [L.DecidableEq] in
lemma Sequent.quote_def (Γ : Finset (Proposition L)) : ⌜Γ⌝ = ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V) := rfl

variable {V}

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_empty : (⌜(∅ : Finset (Proposition L))⌝ : V) = ∅ := by
  simp [Sequent.quote_def, emptyset_def]

@[simp] lemma Sequent.mem_quote_iff {Γ : Finset (Proposition L)} {φ} :
    ⌜φ⌝ ∈ (⌜Γ⌝ : V) ↔ φ ∈ Γ := by
  induction Γ using Finset.induction generalizing φ
  case empty => simp [Sequent.quote_def]
  case insert a Γ ha ih =>
    have : Exp.exp ⌜a⌝ + ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V) = insert (⌜a⌝ : V) (⌜Γ⌝ : V) := by
      suffices ∑ φ ∈ Γ, Exp.exp ⌜φ⌝ = ⌜Γ⌝ by
        simpa [insert, bitInsert, (not_iff_not.mpr ih.symm).mp ha, add_comm]
      rw [Sequent.quote_def]
    simp only [quote_def, ha, not_false_eq_true, Finset.sum_insert, Finset.mem_insert]
    rw [this]
    simp [←ih]

lemma Sequent.quote_inj {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : V) = ⌜Δ⌝ → Γ = Δ := fun h ↦ by
  ext φ; rw [←Sequent.mem_quote_iff (V := V), h]; simp

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_singleton [L.DecidableEq] (φ : Proposition L) :
    (⌜({φ} : Finset (Proposition L))⌝ : V) = {⌜φ⌝} := by simp [Sequent.quote_def]; rfl

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_insert [L.DecidableEq] (Γ : Finset (Proposition L)) (φ) :
    (⌜(insert φ Γ)⌝ : V) = insert ⌜φ⌝ ⌜Γ⌝ := by
  by_cases hp : φ ∈ Γ
  · simp [Sequent.mem_quote_iff, hp, insert_eq_self_of_mem]
  · have : (⌜insert φ Γ⌝ : V) = Exp.exp ⌜φ⌝ + ⌜Γ⌝ := by simp [Sequent.quote_def, hp]
    simp [Sequent.mem_quote_iff, this, insert_eq, bitInsert, hp, add_comm]

omit [L.DecidableEq] in
lemma Sequent.mem_quote [L.DecidableEq] {x : V} {Γ : Finset (Proposition L)}
    (hx : x ∈ (⌜Γ⌝ : V)) : ∃ φ ∈ Γ, x = ⌜φ⌝ := by
  induction Γ using Finset.induction
  case empty => simp at hx
  case insert a Γ _ ih =>
    have : x = ⌜a⌝ ∨ x ∈ (⌜Γ⌝ : V) := by simpa using hx
    rcases this with (rfl | hx)
    · exact ⟨a, by simp⟩
    · rcases ih hx with ⟨p, hx, rfl⟩
      exact ⟨p, by simp [*]⟩

lemma Sequent.mem_quote_iff' {x : V} {Γ : Finset (Proposition L)} :
    x ∈ (⌜Γ⌝ : V) ↔ (∃ φ ∈ Γ, x = ⌜φ⌝) := by
  constructor
  · intro h; exact Sequent.mem_quote h
  · rintro ⟨p, hp, rfl⟩; simp [Sequent.mem_quote_iff, hp]

@[simp] lemma Sequent.quote_subset_quote {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : V) ⊆ ⌜Δ⌝ ↔ Γ ⊆ Δ :=
  ⟨fun h _ hp ↦
    Sequent.mem_quote_iff.mp <| h <| Sequent.mem_quote_iff.mpr hp,
    fun h x hx ↦ by rcases Sequent.mem_quote hx with ⟨φ, hφ, rfl⟩; simp [h hφ]⟩

lemma setShift_quote (Γ : Finset (Proposition L)) :
    setShift L (⌜Γ⌝ : V) = ⌜Finset.image Rewriting.shift Γ⌝ := by
  apply mem_ext
  intro x; simp only [mem_setShift_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Sequent.mem_quote hx with ⟨p, _, rfl⟩
    rw [←Semiformula.quote_shift, Sequent.mem_quote_iff]
    simpa using ⟨p, by simpa [Sequent.mem_quote_iff] using hx, rfl⟩
  · intro hx
    rcases Sequent.mem_quote hx with ⟨p', hp', rfl⟩
    rcases by simpa using hp' with ⟨p, hp, rfl⟩
    exact ⟨⌜p⌝, by simpa [Sequent.mem_quote_iff] using hp, by simp [Semiformula.quote_def]⟩

@[simp] lemma formulaSet_quote_finset (Γ : Finset (Proposition L)) :
    IsFormulaSet L (⌜Γ⌝ : V) := by
  intro x hx
  rcases LK2.Derivation.Sequent.mem_quote hx with ⟨p, _, rfl⟩;
  simp [Semiformula.quote_def]

noncomputable instance : GödelQuote (Finset (Proposition L)) (Bootstrapping.Sequent V L) :=
  ⟨fun Γ ↦ ⟨⌜Γ⌝, by simp⟩⟩

@[simp] lemma Sequent.typed_quote_val (Γ : Finset (Proposition L)) :
    (⌜Γ⌝ : Bootstrapping.Sequent V L).val = ⌜Γ⌝ := rfl

@[simp] lemma Sequent.quote_mem_quote {φ : Proposition L} {Γ : Finset (Proposition L)} :
    ⌜φ⌝ ∈ (⌜Γ⌝ : Bootstrapping.Sequent V L) ↔ φ ∈ Γ := by
  simp [Bootstrapping.Sequent.mem_iff, ←Semiformula.quote_def]

@[simp] lemma Sequent.typed_quote_insert (Γ : Finset (Proposition L)) (φ) :
    (⌜insert φ Γ⌝ : Bootstrapping.Sequent V L) = insert ⌜φ⌝ ⌜Γ⌝ := by
  ext; simp [Bootstrapping.Sequent.mem_iff, Semiformula.quote_def]

@[simp] lemma Sequent.typed_quote_empty :
    (⌜(∅ : Finset (Proposition L))⌝ : Bootstrapping.Sequent V L) = ∅ := rfl

@[simp] lemma Sequent.typed_quote_singleton (φ : Proposition L) :
    (⌜({φ} : Finset (Proposition L))⌝ : Bootstrapping.Sequent V L) = {⌜φ⌝} := by
  rw [show ({φ} : Finset (Proposition L)) = insert φ ∅ by simp]
  rw [Sequent.typed_quote_insert];
  simp [Sequent.insert_empty_eq_singleton]

@[simp] lemma setShift_typed_quote (Γ : Finset (Proposition L)) :
    (⌜Finset.image Rewriting.shift Γ⌝ : Bootstrapping.Sequent V L) =
      (⌜Γ⌝ : Bootstrapping.Sequent V L).shift := by
  apply Sequent.ext'
  simp [←setShift_quote]; rfl

lemma Sequent.typed_quote_inj {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : Bootstrapping.Sequent V L) = ⌜Δ⌝ → Γ = Δ := fun h ↦ by
  have : (⌜Γ⌝ : V) = ⌜Δ⌝ := by simpa using congr_arg Sequent.val h
  exact quote_inj this

lemma Sequent.coe_eq (Γ : Finset (Proposition L)) : (↑(⌜Γ⌝ : ℕ) : V) = ⌜Γ⌝ := by
  induction Γ using Finset.induction
  · simp
  case insert φ s h ih =>
    simp [insert_absolute, ih, Semiformula.coe_quote_eq_quote]

@[simp] lemma Sequent.typed_quote_subset_typed_quote {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : Bootstrapping.Sequent V L) ⊆ ⌜Δ⌝ ↔ Γ ⊆ Δ := Sequent.quote_subset_quote

lemma isFormulaSet_sound {s : ℕ} : IsFormulaSet L s → ∃ S : Finset (Proposition L), ⌜S⌝ = s := by
  intro h
  have : ∀ x, ∃ φ : Proposition L, x ∈ s → ⌜φ⌝ = x := by
    intro x;
    by_cases hx : x ∈ s
    · simpa [hx] using (h x hx).sound
    · simp [hx]
  choose ps hps using this
  exact ⟨(s.bitIndices.map ps).toFinset, by
    apply mem_ext
    intro x
    constructor
    · intro h
      rcases LK2.Derivation.Sequent.mem_quote h with ⟨p, hp, rfl⟩
      rcases by simpa using hp with ⟨x, hx, rfl⟩
      have hxs : x ∈ s := mem_iff_mem_bitIndices.mpr (Nat.mem_bitIndices.mpr hx)
      simpa [hps x hxs] using hxs
    · intro h
      rw [←hps x h]
      simpa [LK2.Derivation.Sequent.mem_quote_iff] using
        ⟨x, Nat.mem_bitIndices.mp (mem_iff_mem_bitIndices.mp h), rfl⟩⟩

variable (V)

noncomputable def typedQuote {Γ : Finset (Proposition L)} : T ⟹₂ Γ → T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝
  |   closed Δ φ h hn =>
    TDerivation.em ⌜φ⌝ (by simpa) (by simpa using! Sequent.quote_mem_quote.mpr hn)
  |       axm φ hT hΓ => TDerivation.byAxm ⌜φ⌝ (by
    simp only [tmem, internalize_theory]
    exact (Δ₁Class.mem_iff'' (T := T) (φ := φ)).mpr hT) (by
      simpa using! Sequent.quote_mem_quote.mpr hΓ)
  |           verum h => TDerivation.verum (by simpa using! Sequent.quote_mem_quote.mpr h)
  |       and (φ := φ) (ψ := ψ) h bp bq =>
    TDerivation.and' (show ⌜φ⌝ ⋏ ⌜ψ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h)
      (bp.typedQuote.cast (by simp)) (bq.typedQuote.cast (by simp))
  |            or (φ := φ) (ψ := ψ) h b =>
    TDerivation.or' (show ⌜φ⌝ ⋎ ⌜ψ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) <|
      b.typedQuote.cast (by simp)
  |           all (φ := φ) h d =>
    TDerivation.all' (show ∀¹ ⌜φ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) <|
      d.typedQuote.cast (by simp)
  |          exs (φ := φ) h t d =>
    TDerivation.exs' (show ∃¹ ⌜φ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) ⌜t⌝ <|
      d.typedQuote.cast (by simp [Matrix.constant_eq_singleton])
  |           wk d ss => TDerivation.wk d.typedQuote (by simpa)
  |           shift d => (TDerivation.shift d.typedQuote).cast (by simp)
  | cut (φ := φ) d dn =>
    TDerivation.cut (φ := ⌜φ⌝) (d.typedQuote.cast (by simp)) (dn.typedQuote.cast (by simp))

noncomputable instance (Γ : Finset (Proposition L)) :
    GödelQuote (T ⟹₂ Γ) (T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝) := ⟨typedQuote V⟩

noncomputable instance (Γ : Finset (Proposition L)) : GödelQuote (T ⟹₂ Γ) V :=
  ⟨fun d ↦ (⌜d⌝ : T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝).val⟩

lemma quote_cast {Γ Δ : Finset (Proposition L)} (d : T ⟹₂ Γ) (h : Γ = Δ) :
    (⌜LK2.Derivation.cast d h⌝ : V) = ⌜d⌝ := by subst h; rfl

lemma quote_def {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) :
    (⌜d⌝ : V) = (typedQuote V d).val := rfl

section

attribute [local simp] Semiformula.quote_def Semiterm.quote_def Sentence.quote_eq

variable {Γ Δ : Finset (Proposition L)} {φ ψ : Proposition L}

lemma quote_closed (h : φ ∈ Γ) (hn : ∼φ ∈ Γ) :
    (⌜closed (T := T) Γ φ h hn⌝ : V) = axL ⌜Γ⌝ ⌜φ⌝ := by
  simp [quote_def, typedQuote]

lemma quote_axm (σ : Sentence L) (hT : σ ∈ T) (hΓ : (σ : Proposition L) ∈ Γ) :
    (⌜axm (Γ := Γ) σ hT hΓ⌝ : V) = Bootstrapping.axm ⌜Γ⌝ ⌜σ⌝ := by
  simp [quote_def, typedQuote]

lemma quote_verum (h : ⊤ ∈ Γ) : (⌜verum (T := T) h⌝ : V) = verumIntro ⌜Γ⌝ := by
  simp [quote_def, typedQuote]

lemma quote_and (h : φ ⋏ ψ ∈ Γ) (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert ψ Γ) :
    (⌜and h d₁ d₂⌝ : V) = andIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

lemma quote_or (h : φ ⋎ ψ ∈ Γ) (d : T ⟹₂ insert φ (insert ψ Γ)) :
    (⌜or h d⌝ : V) = orIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_all {φ : Semiproposition L 1} (h : ∀¹ φ ∈ Γ)
    (d : T ⟹₂ insert (Rewriting.free φ) (Γ.image Rewriting.shift)) :
    (⌜all h d⌝ : V) = allIntro ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_exs {φ : Semiproposition L 1} (h : ∃¹ φ ∈ Γ) (t : SyntacticTerm L)
    (d : T ⟹₂ insert ((φ ⇜ ![t])) Γ) :
    (⌜exs h t d⌝ : V) = exsIntro ⌜Γ⌝ ⌜φ⌝ ⌜t⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_wk (d : T ⟹₂ Δ) (ss : Δ ⊆ Γ) : (⌜wk d ss⌝ : V) = wkRule ⌜Γ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_shift (d : T ⟹₂ Γ) :
    (⌜shift d⌝ : V) = shiftRule ⌜Γ.image Rewriting.shift⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote, ←setShift_typed_quote]

lemma quote_cut (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert (∼φ) Γ) :
    (⌜cut d₁ d₂⌝ : V) = cutRule ⌜Γ⌝ ⌜φ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

end

set_option backward.isDefEq.respectTransparency false in
lemma coe_typedQuote_val_eq {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) :
    ↑(d.typedQuote ℕ).val = (d.typedQuote V).val :=
  match d with
  |   closed Δ φ h hn => by
    simp [typedQuote, axL, nat_cast_pair, Sequent.coe_eq, Semiformula.coe_quote_eq_quote']
  |       axm φ hT _ => by
    simpa [typedQuote, Bootstrapping.axm, nat_cast_pair, Sequent.coe_eq] using!
      Sentence.coe_quote_eq_quote (V := V) φ
  |           verum h => by
    simp [typedQuote, Bootstrapping.verumIntro, nat_cast_pair, Sequent.coe_eq]
  |       and h b₁ b₂ => by
    simp [typedQuote, Bootstrapping.andIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b₁.coe_typedQuote_val_eq, b₂.coe_typedQuote_val_eq]
  |            or h b => by
    simp [typedQuote, Bootstrapping.orIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b.coe_typedQuote_val_eq]
  |           all h b => by
    simp [typedQuote, Bootstrapping.allIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b.coe_typedQuote_val_eq]
  |          exs h t b => by
    simp [typedQuote, Bootstrapping.exsIntro, nat_cast_pair, Sequent.coe_eq,
      Semiterm.coe_quote_eq_quote', Semiformula.coe_quote_eq_quote',
      b.coe_typedQuote_val_eq]
  |           wk b ss => by
    simp [typedQuote, Bootstrapping.wkRule, nat_cast_pair, Sequent.coe_eq, b.coe_typedQuote_val_eq]
  |           shift b => by
    simp [typedQuote, Bootstrapping.shiftRule, nat_cast_pair, Sequent.coe_eq,
      b.coe_typedQuote_val_eq, ←setShift_typed_quote]
  |       cut b₁ b₂ => by
    simp [typedQuote, Bootstrapping.cutRule, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b₁.coe_typedQuote_val_eq, b₂.coe_typedQuote_val_eq]

lemma coe_quote_eq {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ :=
  coe_typedQuote_val_eq V d

end LK2.Derivation

noncomputable instance (Γ : LK.Sequent L) : GödelQuote ((LK.Derivation (Γ))) V :=
  ⟨fun b ↦ ⌜LK.Derivation.toDerivation2 (∅ : Theory L) b⌝⟩

noncomputable instance (φ : Sentence L) : GödelQuote (T.Proof φ) V := ⟨fun b ↦
  ⌜b.toProof2⌝⟩

lemma quote_derivation_def {Γ : LK.Sequent L} (b : (LK.Derivation (Γ))) :
    (⌜b⌝ : V) = ⌜LK.Derivation.toDerivation2 (∅ : Theory L) b⌝ := rfl

lemma quote_proof_def {φ : Sentence L} (b : T.Proof φ) : (⌜b⌝ : V) = ⌜b.toProof2⌝ := rfl

@[simp] lemma derivation_of_quote_derivation {Γ : LK.Sequent L} (b : (LK.Derivation (Γ))) :
    DerivationOf T (⌜b⌝ : V) ⌜Γ.toFinset⌝ := by
  let x := LK2.Derivation.typedQuote V (LK.Derivation.toDerivation2 (∅ : Theory L) b)
  suffices DerivationOf T x.val ⌜Γ.toFinset⌝ from this
  exact ⟨x.derivationOf.1, x.derivationOf.2.of_ss (by
    intro p hp
    change V ⊧/![p] (⊥ : 𝚫ᴬ₁.Semisentence 1).val at hp
    simp at hp)⟩

@[simp] lemma proof_of_quote_proof2 {φ : Sentence L} (d : T ⊢₂! (φ : Proposition L)) :
    Proof T (⌜d⌝ : V) ⌜φ⌝ := by
  let x := LK2.Derivation.typedQuote V d
  suffices Proof T x.val ⌜φ⌝ from this
  simpa using! x.derivationOf

@[simp] lemma proof_of_quote_proof {φ : Sentence L} (b : T.Proof φ) : Proof T (⌜b⌝ : V) ⌜φ⌝ :=
  proof_of_quote_proof2 b.toProof2

lemma coe_quote_proof_eq {φ : Sentence L} (d : T.Proof φ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ := by
  simp [quote_proof_def, LK2.Derivation.coe_quote_eq]

namespace Arithmetic.Bootstrapping

open LK2.Derivation

lemma Derivation.sound {d : ℕ} (h : Derivation T d) : ∃ Γ, ⌜Γ⌝ = fstIdx d ∧ T ⟹₂! Γ := by
  induction d using Nat.strongRec
  case ind d ih =>
  rcases h.case with ⟨hs, H⟩
  rcases isFormulaSet_sound hs with ⟨Γ, hΓ⟩
  refine ⟨Γ, hΓ, ?_⟩
  rcases H with (⟨s, φ, rfl, hφ, hnp⟩ | ⟨s, rfl, hv⟩ |
    ⟨s, φ, ψ, dp, dq, rfl, hpq, ⟨hφ, hdφ⟩, ⟨hψ, hdq⟩⟩ | ⟨s, φ, ψ, d, rfl, hpq, ⟨h, hd⟩⟩ |
    ⟨s, φ, d, rfl, hps, hd, dd⟩ | ⟨s, φ, t, d, rfl, hps, ht, hd, dd⟩ |
    ⟨s, d, rfl, hs, dd⟩ | ⟨s, d, rfl, rfl, dd⟩ |
    ⟨s, φ, d₁, d₂, rfl, ⟨h₁, dd₁⟩, ⟨h₂, dd₂⟩⟩ | ⟨s, φ, rfl, hs, hT⟩)
  · rcases (hs φ (by simp [hφ])).sound with ⟨φ, rfl⟩
    refine ⟨LK2.Derivation.closed Γ φ
      (by simp [←Sequent.mem_quote_iff (V := ℕ), hΓ, hφ])
      (by simpa [←Sequent.mem_quote_iff (V := ℕ), hΓ, Semiformula.quote_def] using hnp)⟩
  · refine ⟨LK2.Derivation.verum (by simp [←Sequent.mem_quote_iff (V := ℕ), hΓ, hv])⟩
  · have fpq : IsFormula L φ ∧ IsFormula L ψ := by simpa using hs (φ ^⋏ ψ) (by simp [hpq])
    rcases by simpa using hΓ
    rcases fpq.1.sound with ⟨φ, rfl⟩
    rcases fpq.2.sound with ⟨ψ, rfl⟩
    rcases ih dp (by simp) hdφ with ⟨Γφ, hΓφ, ⟨bφ⟩⟩
    rcases ih dq (by simp) hdq with ⟨Γψ, hΓψ, ⟨bψ⟩⟩
    refine ⟨LK2.Derivation.and (φ := φ) (ψ := ψ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), hpq])
      (bφ.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΓφ, hφ]))
      (bψ.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΓψ, hψ]))⟩
  · have fpq : IsFormula L φ ∧ IsFormula L ψ := by simpa using hs (φ ^⋎ ψ) (by simp [hpq])
    rcases by simpa using hΓ
    rcases fpq.1.sound with ⟨φ, rfl⟩
    rcases fpq.2.sound with ⟨ψ, rfl⟩
    rcases ih d (by simp) hd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.or (φ := φ) (ψ := ψ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_or, hpq])
      (b.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΔ, h]))⟩
  · rcases by simpa using hΓ
    have : IsSemiformula L 1 φ := by simpa using hs (^∀ φ) (by simp [hps])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.all (φ := φ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_all, hps])
      (b.cast <| Sequent.quote_inj (V := ℕ) <| by
        simp [hΔ, hd, setShift_quote, Semiformula.quote_def])⟩
  · rcases by simpa using hΓ
    have : IsSemiformula L 1 φ := by simpa using hs (^∃ φ) (by simp [hps])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ht.sound with ⟨t, rfl⟩
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.exs (φ := φ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_ex, hps]) t
      (b.cast <| Sequent.quote_inj (V := ℕ) <| by
        simp [hΔ, hd, substs1, Matrix.constant_eq_singleton, Semiformula.quote_def,
          Semiterm.quote_def])⟩
  · rcases by simpa using hΓ
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.wk (Δ := Δ) b
      ((Sequent.quote_subset_quote (V := ℕ)).mp <| by simp [hΔ, hs])⟩
  · rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    have : Γ = Finset.image Rewriting.shift Δ :=
      Sequent.quote_inj <| by simpa [←hΔ, setShift_quote] using hΓ
    rcases this
    refine ⟨LK2.Derivation.shift b⟩
  · rcases by simpa using hΓ
    have : IsFormula L φ := dd₁.isFormulaSet φ (by simp [h₁])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ih d₁ (by simp) dd₁ with ⟨Δ₁, hΔ₁, ⟨b₁⟩⟩
    have : Δ₁ = (φ ⫽ Γ) := Sequent.quote_inj (V := ℕ) <| by simp [hΔ₁, h₁]
    rcases this
    rcases ih d₂ (by simp) dd₂ with ⟨Δ₂, hΔ₂, ⟨b₂⟩⟩
    have : Δ₂ = (∼φ ⫽ Γ) := Sequent.quote_inj (V := ℕ) <| by simp [hΔ₂, h₂, Semiformula.quote_def]
    rcases this
    refine ⟨LK2.Derivation.cut b₁ b₂⟩
  · rcases by simpa using hΓ
    rcases Sequent.mem_quote hs with ⟨φ, hφ, rfl⟩
    have : ∃ σ ∈ T, φ = ↑σ := by simpa using hT
    rcases this with ⟨σ, hσ, rfl⟩
    refine ⟨LK2.Derivation.axm σ (by simp [hσ]) hφ⟩

noncomputable def Provable.sound2 {φ : Proposition L} (h : Provable T (⌜φ⌝ : ℕ)) : T ⊢₂! φ := by
  let d := Classical.choose h
  have hd : Proof T d (⌜φ⌝ : ℕ) := Classical.choose_spec h
  let Γ := Classical.choose hd.2.sound
  have hΓ := Classical.choose_spec hd.2.sound
  rcases hΓ with ⟨e, b⟩
  have hΓ : Γ = {φ} := Sequent.quote_inj (V := ℕ) <| by
    rw [e, hd.1]
    simp
  exact LK2.Derivation.cast (Classical.choice b) hΓ

lemma Provable.sound {φ : Sentence L} (h : Provable T (⌜φ⌝ : ℕ)) : T ⊢ φ :=
  provable_iff_derivable2.mpr ⟨Provable.sound2 (by simpa using! h)⟩

end Arithmetic.Bootstrapping

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax.lean) -/

end


