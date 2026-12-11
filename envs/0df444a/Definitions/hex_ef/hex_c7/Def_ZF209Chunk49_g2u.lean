-- Prove2me | Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
-- name    : ZF209Chunk49_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:33:51.235808+00:00
-- url     : https://prove2.me/theorems/efc7275e-6e73-58d2-9081-08b2f9d394c5
-- title:
--   ZF209Chunk49_g2u
-- statement:
--   ZF209Chunk49_g2u is the next chunk in the ZF209 development, importing the published AesopInit, Def_ZF209Chunk47r2_g2u and Def_ZF209Chunk48_g2u modules. It contains the model push formula, operational history, coded command step, command parse and residual tail units, continuing the section-boundary decomposition for server-feasible verification.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Std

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
/-! unit: ModelPushFormula (from ProofSources/ModelPushFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Successful SHIFT step; missing successor is the halt case, not an arbitrary transition. -/
def shiftFormula : 𝚺ᴬ₁.Semisentence 8 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]), (FFL.FirstOrder.Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.bvar 3)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.bvar 2)]) (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))))))
lemma shiftFormula_eval (t w d h u v e f:M) : shiftFormula.val.Evalb ![t,w,d,h,u,v,e,f] ↔
 modelCommandEval (.shift : Command M) ⟨t,w,d,h⟩ = some ⟨u,v,e,f⟩ := by
 have hl (z n:M) : unpairLeftGraph.val.Evalb ![z,n] ↔ z=modelUnpairLeft n := graphValue_spec unpairLeftGraph unpairLeftGraph_total z ![n]
 have hr (z n:M) : unpairRightGraph.val.Evalb ![z,n] ↔ z=modelUnpairRight n := graphValue_spec unpairRightGraph unpairRightGraph_total z ![n]
 simp [shiftFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,numeral_eq_natCast]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,hl,hr]
 by_cases hh:t+h=1
 · simp [modelCommandEval,hh]
 · simp [modelCommandEval,hh,eq_comm]
end ZF209.ModelCommands
end

section
/-! unit: ModelAXFormula (from ProofSources/ModelAXFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Actual first-order AX formula. Constructor certificates are explicit;
no Sigma1 classification of the assembled formula is asserted here. -/
noncomputable def axFormula (ρ:Nat → M) : ArithmeticSemiformula Nat 11 :=
 let c322:=literalC209Constructor322_certificate ρ
 let c323:=literalC209Constructor323_certificate ρ
 let c324:=literalC209Constructor324_certificate ρ
 let c325:=literalC209Constructor325_certificate ρ
 let c326:=literalC209Constructor326_certificate ρ
 let c327:=literalC209Constructor327_certificate ρ
 let c328:=literalC209Constructor328_certificate ρ
 let c329:=literalC209Constructor329_certificate ρ
 let c330:=literalC209Constructor330_certificate ρ
(∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 7), (FFL.FirstOrder.Semiterm.bvar 3)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 8), (FFL.FirstOrder.Semiterm.bvar 4)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 11), (FFL.FirstOrder.Semiterm.numeral 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 12), (FFL.FirstOrder.Semiterm.numeral 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)])) (c330.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 0)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 9), (FFL.FirstOrder.Semiterm.numeral 0)]))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c323.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c324.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c325.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c326.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c327.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c328.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c329.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> ((FFL.FirstOrder.Semiterm.bvar 16) :> (![]))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 21) :> ((FFL.FirstOrder.Semiterm.bvar 22) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 13) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 14) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (literalPairGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 26) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))))))))))))))))))
lemma axFormula_eval (ρ:Nat → M) (a x y t w d h u v dd hh:M) :
 (axFormula ρ).Eval ![a,x,y,t,w,d,h,u,v,dd,hh] ρ ↔
 modelCommandEval (.ax a x y) ⟨t,w,d,h⟩ = some ⟨u,v,dd,hh⟩ := by
 have h322 (z a b:M) : (literalC209Constructor322_certificate ρ).formula.Eval ![z,a,b] ρ ↔ z=t322 a b := (literalC209Constructor322_certificate ρ).correct ![a,b] z
 have h323 (z a b c:M) : (literalC209Constructor323_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t323 a b c := (literalC209Constructor323_certificate ρ).correct ![a,b,c] z
 have h324 (z a b c:M) : (literalC209Constructor324_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t324 a b c := (literalC209Constructor324_certificate ρ).correct ![a,b,c] z
 have h325 (z a b c:M) : (literalC209Constructor325_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t325 a b c := (literalC209Constructor325_certificate ρ).correct ![a,b,c] z
 have h326 (z a b c:M) : (literalC209Constructor326_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t326 a b c := (literalC209Constructor326_certificate ρ).correct ![a,b,c] z
 have h327 (z a b c:M) : (literalC209Constructor327_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t327 a b c := (literalC209Constructor327_certificate ρ).correct ![a,b,c] z
 have h328 (z a b c:M) : (literalC209Constructor328_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t328 a b c := (literalC209Constructor328_certificate ρ).correct ![a,b,c] z
 have h329 (z a b c d:M) : (literalC209Constructor329_certificate ρ).formula.Eval ![z,a,b,c,d] ρ ↔ z=t329 a b c d := (literalC209Constructor329_certificate ρ).correct ![a,b,c,d] z
 have h330 (z a b c:M) : (literalC209Constructor330_certificate ρ).formula.Eval ![z,a,b,c] ρ ↔ z=t330 a b c := (literalC209Constructor330_certificate ρ).correct ![a,b,c] z
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [axFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,
h322,h323,h324,h325,h326,h327,h328,h329,h330,literalPairGraph_eval,literalPair_modelCantor,exists_eq_left]
 by_cases hg:a≠d+x ∧ a≠h+y
 · simp [modelCommandEval,gate,heads,hg,eq_comm,and_assoc,and_comm,and_left_comm]
 · have hn : a=d+x ∨ a=h+y := by tauto
   rcases hn with hn|hn <;> simp [modelCommandEval,gate,heads,hg,hn,eq_comm,and_assoc,and_comm,and_left_comm]
/-- Freeze the constructor expression once; its formalism is independent of the model. -/
noncomputable def fixedAXFormula : ArithmeticSemiformula Nat 11 := axFormula (M:=Nat) (fun _=>0)
lemma axFormula_fixed (ρ:Nat → M) : axFormula ρ=fixedAXFormula := by rfl
lemma fixedAXFormula_eval (ρ:Nat → M) (a x y t w d h u v dd hh:M) :
 fixedAXFormula.Eval ![a,x,y,t,w,d,h,u,v,dd,hh] ρ ↔
 modelCommandEval (.ax a x y) ⟨t,w,d,h⟩ = some ⟨u,v,dd,hh⟩ := by
 rw [←axFormula_fixed ρ]
 exact axFormula_eval ρ a x y t w d h u v dd hh
end ZF209.ModelCommands
end

section
/-! unit: ModelCommandCode (from ProofSources/ModelCommandCode.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Same field order as M6.Source.Enumeration.encodeCommand, over model elements. -/
noncomputable def commandCode : Command M → M → M
 | .shift,tail => modelCantor 0 tail
 | .mp x,tail => modelCantor 1 (modelCantor x tail)
 | .ax a x y,tail => modelCantor (a+2) (modelCantor y (modelCantor x tail))
lemma command_exists (P:Command M→Prop) : (∃c,P c) ↔ P .shift ∨ (∃x,P (.mp x)) ∨ (∃a x y,P (.ax a x y)) := by
 constructor
 · rintro ⟨c,h⟩; cases c with
   | shift => exact Or.inl h
   | mp x => exact Or.inr (Or.inl ⟨x,h⟩)
   | ax a x y => exact Or.inr (Or.inr ⟨a,x,y,h⟩)
 · rintro (h|⟨x,h⟩|⟨a,x,y,h⟩)
   · exact ⟨.shift,h⟩
   · exact ⟨.mp x,h⟩
   · exact ⟨.ax a x y,h⟩
/-- A fixed first-order formula, not classified Sigma1 because AX has only a general certificate. -/
noncomputable def commandFieldsFormula : ArithmeticSemiformula Nat 10 :=
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (shiftFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> (![]))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (mpFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> (![]))))))))))))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 2)]) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (fixedAXFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 13) :> ((FFL.FirstOrder.Semiterm.bvar 14) :> (![])))))))))))))))))))))))
lemma commandFieldsFormula_eval (ρ:Nat→M) (pc tail t w d h u v e f:M) :
 commandFieldsFormula.Eval ![pc,tail,t,w,d,h,u,v,e,f] ρ ↔
 ∃c, pc=commandCode c tail ∧ modelCommandEval c ⟨t,w,d,h⟩=some ⟨u,v,e,f⟩ := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [command_exists]
 simp [commandFieldsFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',
 Matrix.empty_eq,hv,Empty.eq_elim,hc,shiftFormula_eval,mpFormula_eval,fixedAXFormula_eval,commandCode]
end ZF209.ModelCommands
end

section
/-! unit: ModelOperationalHistory (from ProofSources/ModelOperationalHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalHistory
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Histories are internal reverse lists of coded stores: newest store first.
A singleton has no transition obligation; every later store extends its predecessor.
The relation must be an actual arithmetic transition, not an assumed execution oracle. -/
def edge (R : M → M → Prop) (next tail : M) : Prop :=
 tail=0 ∨ R (modelListHead tail) next

def history (R : M → M → Prop) (code : M) : Prop := modelTrace (edge R) code

end ZF209.ModelOperationalHistory
end

section
/-! unit: ModelGeneralHistory (from ProofSources/ModelGeneralHistory.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelOperationalHistory
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
end ZF209.ModelOperationalHistory
end

section
/-! unit: ModelCodedCommandStep (from ProofSources/ModelCodedCommandStep.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def commandCfgCode (pointer:M) (s:Store M) : M := modelCantor pointer (storeCode s)
/-- Successful residual command step. Positive residual pointer is commandCode+1.
Pointer zero is exhaustion, not an execution halt; SHIFT halting is separate. -/
def codedCommandStep (before after:M) : Prop := ∃ (c:Command M) (tail:M) (s s':Store M),
 before=commandCfgCode (commandCode c tail+1) s ∧ after=commandCfgCode tail s' ∧
 modelCommandEval c s=some s'
noncomputable def commandStepFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (storeGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (storeGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (commandFieldsFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))
lemma commandStepFormula_eval (ρ:Nat→M) (before after:M) :
 commandStepFormula.Eval ![before,after] ρ ↔ codedCommandStep before after := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [commandStepFormula]
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,
 Empty.eq_elim,hc,storeGraph_eval,commandFieldsFormula_eval]
 constructor
 · rintro ⟨tail,t,w,d,h,u,v,e,f,c,hb,ha,he⟩
   exact ⟨c,tail,⟨t,w,d,h⟩,⟨u,v,e,f⟩,hb,ha,he⟩
 · rintro ⟨c,tail,⟨t,w,d,h⟩,⟨u,v,e,f⟩,hb,ha,he⟩
   exact ⟨tail,t,w,d,h,u,v,e,f,c,hb,ha,he⟩
lemma codedCommandStep_of_eval (c:Command M) (tail:M) (s s':Store M)
 (h:modelCommandEval c s=some s') :
 codedCommandStep (commandCfgCode (commandCode c tail+1) s) (commandCfgCode tail s') :=
 ⟨c,tail,s,s',rfl,rfl,h⟩
end ZF209.ModelCommands
end

section
/-! unit: ModelCommandParse (from ProofSources/ModelCommandParse.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def parseCommand (n:M) : Command M × M :=
 let a:=modelUnpairLeft n
 let b:=modelUnpairRight n
 if a=0 then (.shift,b) else if a=1 then (.mp (modelUnpairLeft b),modelUnpairRight b)
 else (.ax (modelPredecessor (modelPredecessor a))
  (modelUnpairLeft (modelUnpairRight b)) (modelUnpairLeft b),
  modelUnpairRight (modelUnpairRight b))
lemma parseCommand_code (c:Command M) (tail:M) : parseCommand (commandCode c tail)=(c,tail) := by
 cases c with
 | shift => simp [commandCode,parseCommand,modelUnpairLeft_pair,modelUnpairRight_pair]
 | mp x => simp [commandCode,parseCommand,modelUnpairLeft_pair,modelUnpairRight_pair]
 | ax a x y =>
   have h0 : a+2≠(0:M) := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:M)<2) (le_add_self))
   have h1 : a+2≠(1:M) := by
    have hh : (1:M)<a+2 := lt_of_lt_of_le (by norm_num : (1:M)<2) (le_add_self)
    exact ne_of_gt hh
   have ha : a+2=(a+1)+1 := by rw [add_assoc]; norm_num
   simp [commandCode,parseCommand,modelUnpairLeft_pair,modelUnpairRight_pair,h0,h1,ha,modelPredecessor_succ]
lemma commandCode_parse (n:M) : commandCode (parseCommand n).1 (parseCommand n).2=n := by
 have hn:=modelUnpair_reconstruct n
 unfold parseCommand
 dsimp only
 split
 · rename_i h0
   simpa only [commandCode,h0] using hn
 · rename_i h0
   split
   · rename_i h1
     simpa only [commandCode,modelUnpair_reconstruct,h1] using hn
   · rename_i h1
     have hp : 0<modelUnpairLeft n := pos_iff_ne_zero.mpr h0
     have he:=modelPredecessor_of_pos (modelUnpairLeft n) hp
     have hp' : 0<modelPredecessor (modelUnpairLeft n) := by
       apply pos_iff_ne_zero.mpr
       intro hz
       rw [hz,zero_add] at he
       exact h1 he.symm
     have he':=modelPredecessor_of_pos (modelPredecessor (modelUnpairLeft n)) hp'
     have hx : modelPredecessor (modelPredecessor (modelUnpairLeft n))+2=modelUnpairLeft n := by
       calc
        _ = (modelPredecessor (modelPredecessor (modelUnpairLeft n))+1)+1 := by rw [add_assoc]; norm_num
        _ = _ := by rw [he',he]
     simpa only [commandCode,hx,modelUnpair_reconstruct] using hn
lemma commandCode_tail_le (c:Command M) (tail:M) : tail≤commandCode c tail := by
 cases c with
 | shift => exact modelCantor_right_le _ _
 | mp x => exact le_trans (modelCantor_right_le _ _) (modelCantor_right_le _ _)
 | ax a x y => exact le_trans (modelCantor_right_le _ _) (le_trans (modelCantor_right_le _ _) (modelCantor_right_le _ _))
lemma parseCommand_next_le (n:M) : (parseCommand n).2≤n := by
 have h:=commandCode_tail_le (parseCommand n).1 (parseCommand n).2
 simpa only [commandCode_parse] using h
lemma command_residual_descends (c:Command M) (tail:M) : tail<commandCode c tail+1 :=
 lt_of_le_of_lt (commandCode_tail_le c tail) (by simp)
end ZF209.ModelCommands
end

section
/-! unit: ModelResidualTail (from ProofSources/ModelResidualTail.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def residualTail (n:M) : M := if n=0 then 0 else (parseCommand (modelPredecessor n)).2
lemma residualTail_zero : residualTail (0:M)=0 := by simp [residualTail]
lemma residualTail_code (c:Command M) (tail:M) : residualTail (commandCode c tail+1)=tail := by
 simp [residualTail,modelPredecessor_succ,parseCommand_code]
lemma residualTail_lt (n:M) (hn:0<n) : residualTail n<n := by
 rw [residualTail,if_neg (ne_of_gt hn)]
 exact lt_of_le_of_lt (parseCommand_next_le _) (by
  have h:=modelPredecessor_of_pos n hn
  simpa only [h] using (show modelPredecessor n<modelPredecessor n+1 by simp))
def residualTailGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (predecessorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 0)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)]) (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))
lemma residualTailGraph_eval (z n:M) : residualTailGraph.val.Evalb ![z,n] ↔ z=residualTail n := by
 have hp (z n:M) : predecessorGraph.val.Evalb ![z,n] ↔ z=modelPredecessor n := predecessorGraph_value z n
 have hl (z n:M) : unpairLeftGraph.val.Evalb ![z,n] ↔ z=modelUnpairLeft n := graphValue_spec unpairLeftGraph unpairLeftGraph_total z ![n]
 have hr (z n:M) : unpairRightGraph.val.Evalb ![z,n] ↔ z=modelUnpairRight n := graphValue_spec unpairRightGraph unpairRightGraph_total z ![n]
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [residualTailGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,hp,hl,hr]
 by_cases hn:n=0
 · simp [residualTail,hn]
 · by_cases h0:modelUnpairLeft (modelPredecessor n)=0
   · simp [residualTail,hn,parseCommand,h0]
   · by_cases h1:modelUnpairLeft (modelPredecessor n)=1
     · simp [residualTail,hn,parseCommand,h0,h1]
     · simp [residualTail,hn,parseCommand,h0,h1]
lemma residualTail_defined : 𝚺ᴬ₁.DefinedFunction₁ (residualTail (M:=M)) residualTailGraph := .mk (by
 intro v
 have hv:v=![v 0,v 1] := by funext i; refine Fin.cases rfl (fun j=>?_) i; exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact residualTailGraph_eval _ _)
instance residualTail_definable : 𝚺ᴬ₁-Function₁ (residualTail (M:=M)) := residualTail_defined.to_definable
end ZF209.ModelCommands
end

section
/-! unit: M6.Zip (from ProofSources/M6/Zip.lean) -/
/-!
List-zipper machines for the K-family runtime (port of K230's `TM230`/`Zip`).

Layer B of the 225/224 Lean endpoints ports the TM side of Elliot Glazer's k230-rocq
(`coq/tm`, commit `3142e4d`). Rocq's busycoq tapes are streams, so a tape padded with blanks is
literally the same tape; here a tape side is a list of bits with **no trailing blanks** (`trim`),
renormalized after every step, so padding is again an equality (`zc_padl`, `zc_padr`).

A machine is a numeric transition function `tmn q b = some (w, right?, q')`; `none` is the
terminal (halting) row. `zc q l r` has the head on the first cell of `r`, `zl q l r` on the
first cell of `l` (both sides read away from the head).
-/

section

namespace M6.Zip

/-- A transition function: `some (write, moveRight, next)`, or `none` to halt. -/
abbrev TMN := Nat → Bool → Option (Bool × Bool × Nat)

/-- Drop trailing blanks. -/
def trim : List Bool → List Bool
  | [] => []
  | b :: l => if b = false ∧ trim l = [] then [] else b :: trim l

/-- A configuration: state, left side (read leftwards), right side starting at the head. -/
structure Conf where
  q : Nat
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def zc (q : Nat) (l r : List Bool) : Conf := ⟨q, trim l, trim r⟩

def zl (q : Nat) (l r : List Bool) : Conf := zc q l.tail (l.headD false :: r)

def step (M : TMN) (c : Conf) : Option Conf :=
  match M c.q (c.r.headD false) with
  | none => none
  | some (w, true, q') => some (zc q' (w :: c.l) c.r.tail)
  | some (w, false, q') => some (zl q' c.l (w :: c.r.tail))

def run (M : TMN) : Nat → Conf → Option Conf
  | 0, c => some c
  | k + 1, c => match step M c with
    | none => none
    | some c' => run M k c'

/-- `c` reaches `c'` in some number of steps. -/
def Reach (M : TMN) (c c' : Conf) : Prop := ∃ k, run M k c = some c'

/-- `c` reaches `c'` in at least one step. -/
def Reach1 (M : TMN) (c c' : Conf) : Prop := ∃ k, run M (k + 1) c = some c'

/-- `c` halts: it reaches a configuration with no row. -/
def Halts (M : TMN) (c : Conf) : Prop := ∃ c', Reach M c c' ∧ step M c' = none

/-! ## Trimming -/

@[simp] theorem trim_nil : trim [] = [] := rfl

theorem trim_cons (b : Bool) (l : List Bool) :
    trim (b :: l) = if b = false ∧ trim l = [] then [] else b :: trim l := rfl

theorem trim_trim : ∀ l : List Bool, trim (trim l) = trim l
  | [] => rfl
  | b :: l => by
      rw [trim_cons]
      split
      · rfl
      · rename_i h; rw [trim_cons, trim_trim l]; simp only [h, ite_false]

/-- `trim (a :: t)` depends only on `trim t`. -/
theorem trim_cons_congr (a : Bool) {t t' : List Bool} (h : trim t = trim t') :
    trim (a :: t) = trim (a :: t') := by
  rw [trim_cons, trim_cons, h]

theorem trim_cons_trim (b : Bool) (l : List Bool) : trim (b :: trim l) = trim (b :: l) :=
  trim_cons_congr b (trim_trim l)

theorem trim_append_false : ∀ l : List Bool, trim (l ++ [false]) = trim l
  | [] => rfl
  | b :: l => by
      rw [List.cons_append]; exact trim_cons_congr b (trim_append_false l)

theorem trim_append_zeros (l : List Bool) (n : Nat) :
    trim (l ++ List.replicate n false) = trim l := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, trim_append_false, ih]

theorem headD_trim : ∀ l : List Bool, (trim l).headD false = l.headD false
  | [] => rfl
  | b :: l => by
      rw [trim_cons]; split
      · rename_i h; simp [h.1]
      · rfl

theorem tail_trim : ∀ l : List Bool, trim (trim l).tail = trim l.tail
  | [] => rfl
  | b :: l => by
      rw [trim_cons]; split
      · rename_i h; simp [h.2]
      · simp [trim_trim]

theorem zc_padl (q : Nat) (l r : List Bool) (n : Nat) :
    zc q (l ++ List.replicate n false) r = zc q l r := by
  simp [zc, trim_append_zeros]

theorem zl_padl (q : Nat) (l r : List Bool) (n : Nat) :
    zl q (l ++ List.replicate n false) r = zl q l r := by
  cases l with
  | nil =>
      cases n with
      | zero => rfl
      | succ n =>
          have hz : trim (List.replicate n false) = [] := by
            simpa [trim_nil] using trim_append_zeros [] n
          simp only [List.nil_append, List.replicate_succ, zl, List.tail_cons, List.headD_cons,
            List.tail_nil, List.headD_nil, zc, hz, trim_nil]
  | cons b l => simp [zl, zc, trim_append_zeros]

/-! ## Single steps on the zipper views -/

theorem step_zc (M : TMN) (q : Nat) (l r : List Bool) :
    step M (zc q l r) =
      match M q (r.headD false) with
      | none => none
      | some (w, true, q') => some (zc q' (w :: l) r.tail)
      | some (w, false, q') => some (zl q' l (w :: r.tail)) := by
  simp only [step, zc, headD_trim]
  split
  · rfl
  · simp only [trim_cons_trim, tail_trim]
  · simp only [zl, zc, tail_trim, headD_trim]
    congr 2
    exact trim_cons_congr _ (trim_cons_congr _ (tail_trim r))

theorem zR {M : TMN} {q q' : Nat} {l r : List Bool} {b w : Bool}
    (h : M q b = some (w, true, q')) :
    step M (zc q l (b :: r)) = some (zc q' (w :: l) r) := by
  rw [step_zc]; simp [h]

theorem zL {M : TMN} {q q' : Nat} {l r : List Bool} {b w : Bool}
    (h : M q b = some (w, false, q')) :
    step M (zc q l (b :: r)) = some (zl q' l (w :: r)) := by
  rw [step_zc]; simp [h]

theorem zl_cons (q : Nat) (x : Bool) (l r : List Bool) : zl q (x :: l) r = zc q l (x :: r) := rfl

/-! ## Runs -/

theorem run_add (M : TMN) (a b : Nat) (c : Conf) :
    run M (a + b) c = match run M a c with | none => none | some c' => run M b c' := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [run]
      cases step M c with
      | none => rfl
      | some c1 => exact ih c1

theorem Reach.refl (M : TMN) (c : Conf) : Reach M c c := ⟨0, rfl⟩

theorem Reach.trans {M : TMN} {a b c : Conf} (h1 : Reach M a b) (h2 : Reach M b c) :
    Reach M a c := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [run_add, hi]; exact hj⟩

theorem Reach.of_eq {M : TMN} {a b : Conf} (h : a = b) : Reach M a b := h ▸ Reach.refl M a

theorem Reach.of_step {M : TMN} {a b : Conf} (h : step M a = some b) : Reach M a b :=
  ⟨1, by simp [run, h]⟩

theorem Reach1.of_step {M : TMN} {a b : Conf} (h : step M a = some b) : Reach1 M a b :=
  ⟨0, by simp [run, h]⟩

theorem Reach1.reach {M : TMN} {a b : Conf} (h : Reach1 M a b) : Reach M a b :=
  let ⟨k, hk⟩ := h; ⟨k + 1, hk⟩

theorem Reach1.trans_reach {M : TMN} {a b c : Conf} (h1 : Reach1 M a b) (h2 : Reach M b c) :
    Reach1 M a c := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [show i + j + 1 = (i + 1) + j by omega, run_add, hi]; exact hj⟩

theorem Reach.trans_reach1 {M : TMN} {a b c : Conf} (h1 : Reach M a b) (h2 : Reach1 M b c) :
    Reach1 M a c := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [show i + j + 1 = i + (j + 1) by omega, run_add, hi]; exact hj⟩

theorem Halts.of_reach {M : TMN} {a b : Conf} (h : Reach M a b) (hb : Halts M b) : Halts M a := by
  obtain ⟨c, hc, hs⟩ := hb; exact ⟨c, h.trans hc, hs⟩

/-! ## Self-loop scans -/

theorem scanR {M : TMN} {q : Nat} {b w : Bool} (h : M q b = some (w, true, q)) :
    ∀ (n : Nat) (l r : List Bool),
      Reach M (zc q l (List.replicate n b ++ r)) (zc q (List.replicate n w ++ l) r)
  | 0, l, r => Reach.refl M _
  | n + 1, l, r => by
      have h1 : step M (zc q l (b :: (List.replicate n b ++ r))) = some (zc q (w :: l) (List.replicate n b ++ r)) :=
        zR h
      refine (Reach.of_step (by simpa [List.replicate_succ] using h1)).trans ?_
      have := scanR h n (w :: l) r
      have e : List.replicate n w ++ w :: l = List.replicate (n + 1) w ++ l := by
        rw [List.replicate_succ']; simp
      rwa [e] at this

theorem scanL {M : TMN} {q : Nat} {b w : Bool} (h : M q b = some (w, false, q)) :
    ∀ (n : Nat) (l r : List Bool),
      Reach M (zl q (List.replicate n b ++ l) r) (zl q l (List.replicate n w ++ r))
  | 0, l, r => Reach.refl M _
  | n + 1, l, r => by
      rw [List.replicate_succ, List.cons_append, zl_cons]
      have h1 := zL (l := List.replicate n b ++ l) (r := r) h
      refine (Reach.of_step h1).trans ?_
      have := scanL h n l (w :: r)
      have e : List.replicate n w ++ w :: r = List.replicate (n + 1) w ++ r := by
        rw [List.replicate_succ']; simp
      rwa [e] at this

end M6.Zip
end

section
/-! unit: M6.Runtime (from ProofSources/M6/Runtime.lean) -/
/-!
Append-one adaptation for the reviewed M6: increment appends a one-valued spare.
A certified symbolic run-length executor for the K-family engine (port of K230's
`Runtime230Core.v`, itself adapted from Jeff Ketchersid's m254 `SymExec.v`).

A symbolic configuration `(q, onl, L, R)` describes, for every gap parameter `n` and every register
file `vs`, the zipper configuration `conc n vs s`: state `q`, head on the first cell of `R`
(`onl = false`) or of `L` (`onl = true`). Both sides are lists of segments: one cell `b`, a run
`run b a c` of `a * n + c` cells `b`, or the register file `box x` (only as the last segment of `R`).
`sstep` does one abstract step: a concrete transition, a whole self-loop over a run, peeling a cell
off a run, or a register-file excursion justified by the four register lemmas, which are hypotheses
here (`BoxLemmas`). `exec_sound`: whatever `exec` reaches, the machine reaches, for every `n` and
every valid `vs`. The box oracle uses K230's state labels; K-family tables keep K230's engine
labels (deleted states are disabled), so this module serves all of them.
-/

section

namespace M6.Runtime

open Zip

/-! ## Register files: a register of value `v` is `0 1^(v+1)`. -/

def sepsR (vs : List Nat) : List Bool := vs.flatMap fun v => false :: List.replicate (v + 1) true

/-- The same file with the first `1` of register `r` erased (the "mark"). -/
def sepsM : Nat → List Nat → List Bool
  | _, [] => []
  | 0, v :: vs => false :: false :: List.replicate v true ++ sepsR vs
  | r + 1, v :: vs => false :: List.replicate (v + 1) true ++ sepsM r vs

def incr : Nat → List Nat → List Nat
  | _, [] => []
  | 0, v :: vs => (v + 1) :: vs
  | r + 1, v :: vs => v :: incr r vs

def decr : Nat → List Nat → List Nat
  | _, [] => []
  | 0, v :: vs => (v - 1) :: vs
  | r + 1, v :: vs => v :: decr r vs

inductive Eff where
  | none
  | inc (r : Nat)
  | dec (r : Nat)
  deriving DecidableEq, Repr

inductive BoxSt where
  | plain (e : Eff)
  | mark (r : Nat)
  deriving DecidableEq, Repr

def boxList : BoxSt → List Nat → List Bool
  | .plain .none, vs => sepsR vs
  | .plain (.inc r), vs => sepsR (incr r vs ++ [1])
  | .plain (.dec r), vs => sepsR (decr r vs)
  | .mark r, vs => sepsM r vs

/-- A decnz branch assumption: `some (r, true)` means register `r` is zero. -/
abbrev Branch := Option (Nat × Bool)

def Valid (br : Branch) (vs : List Nat) : Prop :=
  10 ≤ vs.length ∧
    match br with
    | none => True
    | some (r, z) => if z then vs.getD r 0 = 0 else vs.getD r 0 ≠ 0

/-! ## The box oracle, numbered as in the frozen K230 table. -/

/-- The skip chain: state `sk j` crosses register `j`'s block on its way to the start of the file. -/
def skList : List Nat := [51, 36, 25, 48, 32, 33, 22, 55, 60]

def sk (j : Nat) : Nat := skList.getD j 0

/-- Which register a skip-chain state is about to mark (51 → 0, 36 → 1, …, 60 → 8). -/
def skipTarget (q : Nat) : Option Nat := (List.range 9).find? fun j => sk j == q

theorem skipTarget_sk {q r : Nat} (h : skipTarget q = some r) : q = sk r ∧ r < 9 := by
  have h' : (List.range 9).find? (fun j => sk j == q) = some r := h
  have e : (sk r == q) = true := List.find?_some (p := fun j => sk j == q) h'
  exact ⟨(beq_iff_eq.mp e).symm, List.mem_range.mp (List.mem_of_find?_eq_some h')⟩

def markExit (r : Nat) : Nat := if r = 0 then 1 else 3

/-- A positive decrement moves the file boundary one cell right (`extra = true`). -/
def oracle (q : Nat) (br : Branch) : BoxSt → Option (Nat × BoxSt × Bool)
  | .plain .none => (skipTarget q).map fun r => (markExit r, .mark r, false)
  | .mark r =>
      if r < 9 then
        if q = 64 then some (40, .plain (.inc r), false)
        else if q = 0 then
          match br with
          | some (r', z) =>
              if r = r' then (if z then some (97, .plain .none, false) else some (40, .plain (.dec r), true))
              else none
          | none => none
        else none
      else none
  | _ => none

/-! ## Segments and symbolic configurations -/

inductive Seg where
  | bit (b : Bool)
  | run (b : Bool) (a c : Nat)
  | box (x : BoxSt)
  deriving DecidableEq, Repr

def segList (n : Nat) (vs : List Nat) : Seg → List Bool
  | .bit b => [b]
  | .run b a c => List.replicate (a * n + c) b
  | .box x => boxList x vs

def flat (n : Nat) (vs : List Nat) (s : List Seg) : List Bool := s.flatMap (segList n vs)

/-- `(state, head on the left list?, left, right)`. -/
abbrev SConf := Nat × Bool × List Seg × List Seg

def conc (n : Nat) (vs : List Nat) : SConf → Conf
  | (q, true, l, r) => zl q (flat n vs l) (flat n vs r)
  | (q, false, l, r) => zc q (flat n vs l) (flat n vs r)

def peelLeft (q : Nat) (b : Bool) (a c : Nat) (l r : List Seg) : Option (SConf × Bool) :=
  match c, a with
  | c + 1, _ => some ((q, true, .bit b :: .run b a c :: l, r), false)
  | 0, 0 => some ((q, true, l, r), false)
  | 0, _ + 1 => none

def peelRight (q : Nat) (b : Bool) (a c : Nat) (l r : List Seg) : Option (SConf × Bool) :=
  match c, a with
  | c + 1, _ => some ((q, false, l, .bit b :: .run b a c :: r), false)
  | 0, 0 => some ((q, false, l, r), false)
  | 0, _ + 1 => none

/-- One abstract step; the boolean says that at least one machine step was taken. -/
def sstep (M : TMN) (br : Branch) : SConf → Option (SConf × Bool)
  | (q, true, [], r) => some ((q, false, [], .bit false :: r), false)
  | (q, true, .bit x :: l, r) => some ((q, false, l, .bit x :: r), false)
  | (q, true, .run b a c :: l, r) =>
      match M q b with
      | some (w, false, q2) => if q2 = q then some ((q, true, l, .run w a c :: r), false)
                               else peelLeft q b a c l r
      | _ => peelLeft q b a c l r
  | (_, true, .box _ :: _, _) => none
  | (_, false, _, []) => none
  | (q, false, l, .bit x :: r) =>
      match M q x with
      | some (w, true, q2) => some ((q2, false, .bit w :: l, r), true)
      | some (w, false, q2) => some ((q2, true, l, .bit w :: r), true)
      | none => none
  | (q, false, l, .run b a c :: r) =>
      match M q b with
      | some (w, true, q2) => if q2 = q then some ((q, false, .run w a c :: l, r), false)
                              else peelRight q b a c l r
      | _ => peelRight q b a c l r
  | (q, false, l, [.box x]) =>
      match oracle q br x with
      | some (q2, x2, extra) => some ((q2, true, (if extra then .bit true :: l else l), [.box x2]), false)
      | none =>
          match M q false with
          | some (false, false, q2) => some ((q2, true, l, [.box x]), true)
          | _ => none
  | (_, false, _, .box _ :: _ :: _) => none

def exec (M : TMN) (br : Branch) (tgt : SConf → Bool) : Nat → SConf → Bool → Option SConf
  | 0, _, _ => none
  | f + 1, s, moved =>
      if moved && tgt s then some s
      else match sstep M br s with
        | none => none
        | some (s', m) => exec M br tgt f s' (moved || m)

/-! ## Basic facts -/

theorem flat_cons (n : Nat) (vs : List Nat) (x : Seg) (s : List Seg) :
    flat n vs (x :: s) = segList n vs x ++ flat n vs s := by simp [flat]

theorem flat_nil (n : Nat) (vs : List Nat) : flat n vs [] = [] := rfl

theorem rep_succ (x : Bool) (a n c : Nat) :
    List.replicate (a * n + (c + 1)) x = x :: List.replicate (a * n + c) x := by
  rw [← Nat.add_assoc, List.replicate_succ]

theorem sepsR_head {vs : List Nat} (h : vs ≠ []) : ∃ t, sepsR vs = false :: t := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => exact ⟨_, by rw [sepsR, List.flatMap_cons, List.cons_append]⟩

theorem decr_ne_nil {r : Nat} {vs : List Nat} (h : vs ≠ []) : decr r vs ≠ [] := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => cases r <;> simp [decr]

theorem box_head (x : BoxSt) {vs : List Nat} (h : vs ≠ []) : ∃ t, boxList x vs = false :: t := by
  cases x with
  | plain e =>
      cases e with
      | none => exact sepsR_head h
      | inc r => exact sepsR_head (by simp)
      | dec r => exact sepsR_head (decr_ne_nil h)
  | mark r =>
      cases vs with
      | nil => exact absurd rfl h
      | cons v vs => cases r <;> exact ⟨_, rfl⟩

/-! ## Soundness, relative to the four register lemmas -/

/-- The generic register-file lemmas of the engine (proved separately, by induction on the file). -/
structure BoxLemmas (M : TMN) : Prop where
  mark : ∀ q r l vs, skipTarget q = some r → 10 ≤ vs.length →
    Reach M (zc q l (sepsR vs)) (zl (markExit r) l (sepsM r vs))
  inc : ∀ r l vs, r < 9 → 10 ≤ vs.length →
    Reach M (zc 64 l (sepsM r vs)) (zl 40 l (sepsR (incr r vs ++ [1])))
  dec0 : ∀ r l vs, r < 9 → 10 ≤ vs.length → vs.getD r 0 = 0 →
    Reach M (zc 0 l (sepsM r vs)) (zl 97 l (sepsR vs))
  decp : ∀ r l vs, r < 9 → 10 ≤ vs.length → vs.getD r 0 ≠ 0 →
    Reach M (zc 0 l (sepsM r vs)) (zl 40 (true :: l) (sepsR (decr r vs)))

section Sound

variable {M : TMN} (B : BoxLemmas M)
include B

theorem oracle_sound {q : Nat} {br : Branch} {x x' : BoxSt} {q' : Nat} {extra : Bool}
    {vs : List Nat} (l : List Bool) (ho : oracle q br x = some (q', x', extra)) (hv : Valid br vs) :
    Reach M (zc q l (boxList x vs)) (zl q' (if extra then true :: l else l) (boxList x' vs)) := by
  obtain ⟨hlen, hbr⟩ := hv
  cases x with
  | plain e =>
      cases e with
      | none =>
          simp only [oracle, Option.map_eq_some_iff] at ho
          obtain ⟨r, hr, he⟩ := ho
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact B.mark q r l vs hr hlen
      | inc r => simp [oracle] at ho
      | dec r => simp [oracle] at ho
  | mark r =>
      simp only [oracle] at ho
      by_cases h9 : r < 9
      · simp only [h9, ite_true] at ho
        by_cases h64 : q = 64
        · subst h64
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨rfl, rfl, rfl⟩ := ho
          exact B.inc r l vs h9 hlen
        · simp only [h64, ite_false] at ho
          by_cases h0 : q = 0
          · subst h0
            simp only [ite_true] at ho
            cases br with
            | none => simp at ho
            | some p =>
                obtain ⟨r', z⟩ := p
                by_cases hrr : r = r'
                · subst hrr
                  simp only [ite_true] at ho
                  cases z with
                  | true =>
                      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at ho
                      obtain ⟨rfl, rfl, rfl⟩ := ho
                      exact B.dec0 r l vs h9 hlen (by simpa using hbr)
                  | false =>
                      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at ho
                      obtain ⟨rfl, rfl, rfl⟩ := ho
                      exact B.decp r l vs h9 hlen (by simpa using hbr)
                · simp [hrr] at ho
          · simp [h0] at ho
      · simp [h9] at ho

omit B in
theorem peelLeft_sound {q : Nat} {b : Bool} {a c : Nat} {l r : List Seg} {s' : SConf} {m : Bool}
    (n : Nat) (vs : List Nat) (h : peelLeft q b a c l r = some (s', m)) :
    m = false ∧ conc n vs (q, true, .run b a c :: l, r) = conc n vs s' := by
  unfold peelLeft at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [conc, flat_cons, segList, rep_succ, List.cons_append, List.nil_append]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp [conc, flat_cons, segList]
  · simp at h

omit B in
theorem peelRight_sound {q : Nat} {b : Bool} {a c : Nat} {l r : List Seg} {s' : SConf} {m : Bool}
    (n : Nat) (vs : List Nat) (h : peelRight q b a c l r = some (s', m)) :
    m = false ∧ conc n vs (q, false, l, .run b a c :: r) = conc n vs s' := by
  unfold peelRight at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [conc, flat_cons, segList, rep_succ, List.cons_append, List.nil_append]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp [conc, flat_cons, segList]
  · simp at h

/-- What one abstract step guarantees. -/
def StepOk (M : TMN) (n : Nat) (vs : List Nat) (s s' : SConf) (m : Bool) : Prop :=
  Reach M (conc n vs s) (conc n vs s') ∧ (m = true → Reach1 M (conc n vs s) (conc n vs s'))

omit B in
theorem stepOk_eq {n : Nat} {vs : List Nat} {s s' : SConf} (h : conc n vs s = conc n vs s') :
    StepOk M n vs s s' false :=
  ⟨Reach.of_eq h, fun h => by cases h⟩

omit B in
theorem stepOk_one {n : Nat} {vs : List Nat} {s s' : SConf}
    (h : step M (conc n vs s) = some (conc n vs s')) : StepOk M n vs s s' true :=
  ⟨Reach.of_step h, fun _ => Reach1.of_step h⟩

theorem sstep_sound {br : Branch} {s s' : SConf} {m : Bool} (n : Nat) {vs : List Nat}
    (h : sstep M br s = some (s', m)) (hv : Valid br vs) : StepOk M n vs s s' m := by
  obtain ⟨q, onl, l, r⟩ := s
  cases onl with
  | true =>
      cases l with
      | nil =>
          simp only [sstep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact stepOk_eq (by simp [conc, flat_cons, flat_nil, segList, zl])
      | cons x l =>
          cases x with
          | bit x =>
              simp only [sstep, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact stepOk_eq (by simp [conc, flat_cons, segList, zl])
          | box x => simp [sstep] at h
          | run b a c =>
              have hp : ∀ {s'' : SConf} {m' : Bool}, peelLeft q b a c l r = some (s'', m') →
                  StepOk M n vs (q, true, .run b a c :: l, r) s'' m' := fun hp => by
                obtain ⟨rfl, e⟩ := peelLeft_sound n vs hp
                exact stepOk_eq e
              simp only [sstep] at h
              split at h
              · rename_i w q2 hm
                split at h
                · rename_i hq
                  subst hq
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨?_, fun h => by cases h⟩
                  simp only [conc, flat_cons, segList]
                  exact scanL hm _ _ _
                · exact hp h
              · exact hp h
  | false =>
      cases r with
      | nil => simp [sstep] at h
      | cons x r =>
          cases x with
          | bit x =>
              simp only [sstep] at h
              split at h
              · rename_i w q2 hm
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                apply stepOk_one
                simp only [conc, flat_cons, segList, List.singleton_append]
                exact zR hm
              · rename_i w q2 hm
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                apply stepOk_one
                simp only [conc, flat_cons, segList, List.singleton_append]
                exact zL hm
              · simp at h
          | run b a c =>
              have hp : ∀ {s'' : SConf} {m' : Bool}, peelRight q b a c l r = some (s'', m') →
                  StepOk M n vs (q, false, l, .run b a c :: r) s'' m' := fun hp => by
                obtain ⟨rfl, e⟩ := peelRight_sound n vs hp
                exact stepOk_eq e
              simp only [sstep] at h
              split at h
              · rename_i w q2 hm
                split at h
                · rename_i hq
                  subst hq
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨?_, fun h => by cases h⟩
                  simp only [conc, flat_cons, segList]
                  exact scanR hm _ _ _
                · exact hp h
              · exact hp h
          | box x =>
              cases r with
              | cons y r => simp [sstep] at h
              | nil =>
                  simp only [sstep] at h
                  split at h
                  · rename_i q2 x2 extra ho
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    refine ⟨?_, fun h => by cases h⟩
                    have := oracle_sound B (flat n vs l) ho hv
                    cases extra <;>
                      simpa [conc, flat_cons, flat_nil, segList] using this
                  · split at h
                    · rename_i q2 hm
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      apply stepOk_one
                      obtain ⟨t, ht⟩ := box_head x (vs := vs) (by
                        intro e; have := hv.1; rw [e] at this; simp at this)
                      simp only [conc, flat_cons, flat_nil, segList, List.append_nil, ht]
                      exact zL hm
                    · simp at h

theorem exec_sound {br : Branch} {tgt : SConf → Bool} (n : Nat) {vs : List Nat} (hv : Valid br vs) :
    ∀ (f : Nat) (s : SConf) (m0 : Bool) (s' : SConf), exec M br tgt f s m0 = some s' →
      tgt s' = true ∧ Reach M (conc n vs s) (conc n vs s') ∧
        (m0 = false → Reach1 M (conc n vs s) (conc n vs s'))
  | 0, _, _, _, h => by simp [exec] at h
  | f + 1, s, m0, s', h => by
      simp only [exec] at h
      split at h
      · rename_i ht
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at ht
        refine ⟨ht.2, Reach.refl M _, fun hm => by rw [hm] at ht; simp at ht⟩
      · split at h
        · simp at h
        · rename_i s1 m hs
          obtain ⟨hg, e1, p1⟩ := exec_sound n hv f s1 (m0 || m) s' h
          obtain ⟨e0, p0⟩ := sstep_sound B n hs hv
          refine ⟨hg, e0.trans e1, fun hm0 => ?_⟩
          subst hm0
          cases m with
          | true => exact (p0 rfl).trans_reach e1
          | false => exact e0.trans_reach1 (p1 rfl)

end Sound

/-! ## Normal forms of segment lists, for comparing final configurations -/

inductive Tok where
  | run (b : Bool) (a c : Nat)
  | box (x : BoxSt)
  deriving DecidableEq, Repr

def tokList (n : Nat) (vs : List Nat) : Tok → List Bool
  | .run b a c => List.replicate (a * n + c) b
  | .box x => boxList x vs

def flatT (n : Nat) (vs : List Nat) (ts : List Tok) : List Bool := ts.flatMap (tokList n vs)

def tokOf : Seg → Tok
  | .bit b => .run b 0 1
  | .run b a c => .run b a c
  | .box x => .box x

def push (t : Tok) (ts : List Tok) : List Tok :=
  match t with
  | .run _ 0 0 => ts
  | .run b a c =>
      match ts with
      | .run b' a' c' :: ts' => if b = b' then .run b (a + a') (c + c') :: ts' else t :: ts
      | _ => t :: ts
  | .box _ => t :: ts

def norm (s : List Seg) : List Tok := s.foldr (fun x ts => push (tokOf x) ts) []

/-- The left side may end in blanks, which `trim` discards. -/
def normL (s : List Seg) : List Tok :=
  match (norm s).reverse with
  | .run false _ _ :: t => t.reverse
  | t => t.reverse

def sMatches (s e : SConf) : Bool :=
  let (q, onl, l, r) := s
  let (q', onl', l', r') := e
  q == q' && onl == onl' && norm r == norm r' && normL l == normL l'

theorem flatT_push (n : Nat) (vs : List Nat) (t : Tok) (ts : List Tok) :
    flatT n vs (push t ts) = tokList n vs t ++ flatT n vs ts := by
  cases t with
  | box x => simp [push, flatT]
  | run b a c =>
      have g : flatT n vs (match ts with
          | .run b' a' c' :: ts' => if b = b' then .run b (a + a') (c + c') :: ts' else .run b a c :: ts
          | _ => .run b a c :: ts) = tokList n vs (.run b a c) ++ flatT n vs ts := by
        match ts with
        | [] => simp [flatT]
        | .box x :: ts => simp [flatT]
        | .run b' a' c' :: ts' =>
            by_cases hb : b = b'
            · subst hb
              simp only [ite_true, flatT, List.flatMap_cons, tokList, ← List.append_assoc,
                List.replicate_append_replicate]
              congr 2; simp only [Nat.add_mul]
              generalize a * n = x; generalize a' * n = y; omega
            · simp [hb, flatT]
      match a, c with
      | 0, 0 => simp [push, tokList]
      | 0, c + 1 => exact g
      | a + 1, c => exact g

theorem flatT_norm (n : Nat) (vs : List Nat) (s : List Seg) : flatT n vs (norm s) = flat n vs s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
      simp only [norm, List.foldr_cons] at ih ⊢
      rw [flatT_push, ih, flat_cons]
      cases x <;> simp [tokOf, tokList, segList]

theorem normL_spec (n : Nat) (vs : List Nat) (s : List Seg) :
    ∃ m, flat n vs s = flatT n vs (normL s) ++ List.replicate m false := by
  rw [← flatT_norm]
  unfold normL
  generalize hR : (norm s).reverse = R
  have hs : norm s = R.reverse := by rw [← hR, List.reverse_reverse]
  rw [hs]
  match R with
  | [] => exact ⟨0, by simp⟩
  | .run false a c :: t => exact ⟨a * n + c, by simp [flatT, tokList]⟩
  | .run true a c :: t => exact ⟨0, by simp⟩
  | .box x :: t => exact ⟨0, by simp⟩

theorem sMatches_conc {s e : SConf} (n : Nat) (vs : List Nat) (h : sMatches s e = true) :
    conc n vs s = conc n vs e := by
  obtain ⟨q, onl, l, r⟩ := s
  obtain ⟨q', onl', l', r'⟩ := e
  simp only [sMatches, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hl⟩ := h
  have er : flat n vs r = flat n vs r' := by rw [← flatT_norm, hr, flatT_norm]
  obtain ⟨m1, h1⟩ := normL_spec n vs l
  obtain ⟨m2, h2⟩ := normL_spec n vs l'
  cases onl
  · simp only [conc, er, h1, h2, hl, zc_padl]
  · simp only [conc, er, h1, h2, hl, zl_padl]

end M6.Runtime
end


