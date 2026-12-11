-- Prove2me | Definitions.hex_13.hex_73.Def_ZF209Chunk39_g2u
-- name    : ZF209Chunk39_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:23:19.262324+00:00
-- url     : https://prove2.me/theorems/1373c0db-3e78-5712-aea4-27a7a59e502e
-- title:
--   ZF209Chunk39_g2u
-- statement:
--   ZF209Chunk39_g2u is a chunk in the ZF209 exact-theory development, the 39 successor importing only the published Def_ZF209Chunk38_g2u module. It develops the concrete model literals and replay certificates required for the 209-stage construction.

module

public import Definitions.hex_9d.hex_e6.Def_ZF209Chunk38_g2u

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
/-! unit: ModelLiteralC209Graph325 (from ProofSources/ModelLiteralC209Graph325.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor325_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t325 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c300 := literalC209Constructor300_certificate (M:=M) e
 let c302 := literalC209Constructor302_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c302.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h300 (z x0 x1:M) : c300.formula.Eval ![z,x0,x1] e ↔ z=t300 x0 x1 := c300.correct ![x0,x1] z
 have h302 (z x0 x1:M) : c302.formula.Eval ![z,x0,x1] e ↔ z=t302 x0 x1 := c302.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t325,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h300,h302] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph326 (from ProofSources/ModelLiteralC209Graph326.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor326_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t326 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c300 := literalC209Constructor300_certificate (M:=M) e
 let c302 := literalC209Constructor302_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c302.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h300 (z x0 x1:M) : c300.formula.Eval ![z,x0,x1] e ↔ z=t300 x0 x1 := c300.correct ![x0,x1] z
 have h302 (z x0 x1:M) : c302.formula.Eval ![z,x0,x1] e ↔ z=t302 x0 x1 := c302.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t326,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h300,h302] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph327 (from ProofSources/ModelLiteralC209Graph327.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor327_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t327 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c322 := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h322 (z x0 x1:M) : c322.formula.Eval ![z,x0,x1] e ↔ z=t322 x0 x1 := c322.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t327,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h322] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph328 (from ProofSources/ModelLiteralC209Graph328.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor328_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t328 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c322 := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 8) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h322 (z x0 x1:M) : c322.formula.Eval ![z,x0,x1] e ↔ z=t322 x0 x1 := c322.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t328,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h322] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph329 (from ProofSources/ModelLiteralC209Graph329.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor329_certificate (e : Nat → M) :
 FunctionGraphCertificate e 4 (fun v=>t329 (v 0) (v 1) (v 2) (v 3)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 10) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 6), (Semiterm.bvar 0)]))))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t329,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209Graph330 (from ProofSources/ModelLiteralC209Graph330.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209Constructor330_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t330 (v 0) (v 1) (v 2)) := by
 let c299 := literalC209Constructor299_certificate (M:=M) e
 let c300 := literalC209Constructor300_certificate (M:=M) e
 let c302 := literalC209Constructor302_certificate (M:=M) e
 let c322 := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (c302.formula ⇜ ((Semiterm.bvar 35) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 38) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c302.formula ⇜ ((Semiterm.bvar 34) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 38) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 33) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 34) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 32) :> ((Semiterm.bvar 35) :> ((Semiterm.bvar 33) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 31) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 38) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 30) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 38) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 29) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 30) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 28) :> ((Semiterm.bvar 31) :> ((Semiterm.bvar 29) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 27) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 37) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 26) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 38) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 25) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 39) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 24) :> ((Semiterm.bvar 26) :> ((Semiterm.bvar 25) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 23) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 24) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 22) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 37) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 21) :> ((Semiterm.bvar 22) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 20) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 21) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 19) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 20) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 18) :> ((Semiterm.bvar 19) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 17) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 18) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 16) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 17) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 15) :> ((Semiterm.bvar 23) :> ((Semiterm.bvar 16) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 14) :> ((Semiterm.bvar 38) :> ((Semiterm.bvar 15) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 13) :> ((Semiterm.bvar 14) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 12) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 13) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 11) :> ((Semiterm.bvar 38) :> ((Semiterm.bvar 12) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 10) :> ((Semiterm.bvar 11) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 9) :> ((Semiterm.bvar 27) :> ((Semiterm.bvar 10) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 8) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c300.formula ⇜ ((Semiterm.bvar 7) :> ((Semiterm.bvar 39) :> ((Semiterm.bvar 37) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 6) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> ((Semiterm.numeral 1) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c322.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 37) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 28) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 32) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (c299.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 36), (Semiterm.bvar 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),?_⟩
 intro v y
 have h299 (z x0 x1:M) : c299.formula.Eval ![z,x0,x1] e ↔ z=t299 x0 x1 := c299.correct ![x0,x1] z
 have h300 (z x0 x1:M) : c300.formula.Eval ![z,x0,x1] e ↔ z=t300 x0 x1 := c300.correct ![x0,x1] z
 have h302 (z x0 x1:M) : c302.formula.Eval ![z,x0,x1] e ↔ z=t302 x0 x1 := c302.correct ![x0,x1] z
 have h322 (z x0 x1:M) : c322.formula.Eval ![z,x0,x1] e ↔ z=t322 x0 x1 := c322.correct ![x0,x1] z
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,literalPairGraph_eval,t330,t44,t45,t33,t32,t31,t30,t29,t28,t303,h299,h300,h302,h322] <;> norm_num
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralC209RulesCertificate (from ProofSources/ModelLiteralC209RulesCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalC209AxiomInstance_certificate (e : Nat → M) :
 FormulaCertificate e 5 (fun v=>t331 (v 0) (v 1) (v 2) (v 3) (v 4)) := by
 let c323 := literalC209Constructor323_certificate (M:=M) e
 let c324 := literalC209Constructor324_certificate (M:=M) e
 let c325 := literalC209Constructor325_certificate (M:=M) e
 let c326 := literalC209Constructor326_certificate (M:=M) e
 let c327 := literalC209Constructor327_certificate (M:=M) e
 let c328 := literalC209Constructor328_certificate (M:=M) e
 let c329 := literalC209Constructor329_certificate (M:=M) e
 let c330 := literalC209Constructor330_certificate (M:=M) e
 refine ⟨(@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (c323.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (c324.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (c325.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (c326.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (c327.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (c328.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 4), (Semiterm.bvar 2)]) (c329.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 2)])) (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 3)]))) (c330.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))))))))))))),?_⟩
 intro v
 have h323 (x a b c:M) : c323.formula.Eval ![x,a,b,c] e ↔ x=t323 a b c := c323.correct ![a,b,c] x
 have h324 (x a b c:M) : c324.formula.Eval ![x,a,b,c] e ↔ x=t324 a b c := c324.correct ![a,b,c] x
 have h325 (x a b c:M) : c325.formula.Eval ![x,a,b,c] e ↔ x=t325 a b c := c325.correct ![a,b,c] x
 have h326 (x a b c:M) : c326.formula.Eval ![x,a,b,c] e ↔ x=t326 a b c := c326.correct ![a,b,c] x
 have h327 (x a b c:M) : c327.formula.Eval ![x,a,b,c] e ↔ x=t327 a b c := c327.correct ![a,b,c] x
 have h328 (x a b c:M) : c328.formula.Eval ![x,a,b,c] e ↔ x=t328 a b c := c328.correct ![a,b,c] x
 have h329 (x a b c d:M) : c329.formula.Eval ![x,a,b,c,d] e ↔ x=t329 a b c d := c329.correct ![a,b,c,d] x
 have h330 (x a b c:M) : c330.formula.Eval ![x,a,b,c] e ↔ x=t330 a b c := c330.correct ![a,b,c] x
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,t331,
 literalOr_iff,literalAnd_iff,literalLe_order,t13,t1,t10,t28,or_assoc,h323,h324,h325,h326,h327,h328,h329,h330]
noncomputable def literalC209Axioms_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t332 (v 0)) := by
 let ax := literalC209AxiomInstance_certificate e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (ax.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))),?_⟩
 intro v
 have ha (x a b c d:M) : ax.formula.Eval ![x,a,b,c,d] e ↔ t331 x a b c d := (ax.correct ![x,a,b,c,d]).symm
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,ha,t332,t15,literalExists_iff]
noncomputable def literalC209MpRules_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t333 (v 0)) := by
 let fst := literalFst_certificate e
 let snd := literalSnd_certificate e
 let mem := literalContextMembership_certificate e
 let ax := literalC209Axioms_certificate e
 let imp := literalC209Constructor299_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (ax.formula ⇜ ((Semiterm.bvar 1) :> (![]))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (imp.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (mem.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (mem.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![]))))))))))))),?_⟩
 intro v
 have hf (x k:M) := fst.correct ![k] x
 have hs (l k:M) := snd.correct ![k] l
 have hm (p l:M) : mem.formula.Eval ![p,l] e ↔ t144 p l := (mem.correct ![p,l]).symm
 have ha (x:M) : ax.formula.Eval ![x] e ↔ t332 x := (ax.correct ![x]).symm
 have hi (q p x:M) : imp.formula.Eval ![q,p,x] e ↔ q=t299 p x := imp.correct ![p,x] q
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,hf,hs,hm,ha,hi]
 simp [t333,t73,t15,t25,t14,t16,t8,t0,t10,literalOr_iff,literalAnd_iff,literalExists_iff]
noncomputable def literalC209GenRules_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t334 (v 0)) := by
 let fst := literalFst_certificate e
 let snd := literalSnd_certificate e
 let mem := literalContextMembership_certificate e
 let gen := literalC209Constructor322_certificate (M:=M) e
 refine ⟨(∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mem.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (gen.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))),?_⟩
 intro v
 have hf (x k:M) := fst.correct ![k] x
 have hs (l k:M) := snd.correct ![k] l
 have hm (p l:M) : mem.formula.Eval ![p,l] e ↔ t144 p l := (mem.correct ![p,l]).symm
 have hg (x a p:M) : gen.formula.Eval ![x,a,p] e ↔ x=t322 a p := gen.correct ![a,p] x
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,hf,hs,hm,hg]
 simp [t334,t73,t15,t25,t14,t16,t8,t0,t10,literalAnd_iff,literalExists_iff]
noncomputable def literalC209Rules_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t335 (v 0)) := by
 let mp := literalC209MpRules_certificate e
 let gen := literalC209GenRules_certificate e
 refine ⟨(@HVee.hVee _ _ _ Vee.instHVee (mp.formula ⇜ ((Semiterm.bvar 0) :> (![]))) (gen.formula ⇜ ((Semiterm.bvar 0) :> (![])))),?_⟩
 intro v
 simp [t335,t20,t15,t16,literalOr_iff]
 rw [←mp.correct v,←gen.correct v]
noncomputable def literalC209Derives_certificate (e : Nat → M) :
 FormulaCertificate e 2 (fun v=>t336 (v 0) (v 1)) := by
 let valid := literalTraceValid_certificate (literalC209Rules_certificate e)
 let mem := literalContextMembership_certificate e
 refine ⟨(@HWedge.hWedge _ _ _ Wedge.instHWedge (valid.formula ⇜ ((Semiterm.bvar 0) :> (![]))) (mem.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))),?_⟩
 intro v
 have ht (p:M) : valid.formula.Eval ![p] e ↔ t172 t335 p := (valid.correct ![p]).symm
 have hm (r p:M) : mem.formula.Eval ![r,p] e ↔ t144 r p := (mem.correct ![r,p]).symm
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',hv,ht,hm,t336,t173,literalAnd_iff]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay4732 (from ProofSources/ModelReplay4732.lean) -/
set_option autoImplicit false
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t338   : Prop := (t337 (M := M) (t303 (M := M)))
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralCRuleModelAlignment (from ProofSources/LiteralCRuleModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Exact finite C axiom templates, with all parameters ranging over the PA model. -/
noncomputable def modelCAxiom (n : M) : Prop := ∃ a d h u : M,
 n = 0 ∨ n = t323 a d h ∨ n = t324 a d h ∨ n = t325 a d h ∨
 n = t326 a d h ∨ n = t327 a d h ∨ n = t328 a d h ∨
 (u ≤ d ∧ n = t329 a d h u) ∨ (a ≠ d ∧ a ≠ h ∧ n = t330 a d h)
noncomputable def modelCRule (r xs : M) : Prop :=
 modelCAxiom r ∨ (∃ b, modelMember b xs ∧ modelMember (t299 b r) xs) ∨
 (∃ i b, modelMember b xs ∧ r = t322 i b)
attribute [local irreducible] t299 t322 t323 t324 t325 t326 t327 t328 t329 t330
lemma literalCAxiom_modelCAxiom (n : M) : t332 n ↔ modelCAxiom n := by
 simp only [t332,t15,literalExists_iff,t331,literalOr_iff,literalAnd_iff,t10,t28,t13,t1,literalLe_order,modelCAxiom]
 simp only [or_assoc,and_assoc]
lemma literalCRule_pair (r xs : M) : t335 (modelCantor r xs) ↔ modelCRule r xs := by
 simp only [t335,t20,t15,t16,literalOr_iff,t333,t334,t73,t25,t14,t8,t0,t10,
 literalFst_modelUnpairLeft,literalSnd_modelUnpairRight,modelUnpairLeft_pair,modelUnpairRight_pair,
 literalExists_iff,literalAnd_iff,literalMember_modelMember,literalCAxiom_modelCAxiom,modelCRule]
 simp only [forall_eq,or_assoc]
end ZF209.MM0ModelReplay
end

section
/-! unit: ConcreteModelListAppend (from ProofSources/ConcreteModelListAppend.lean) -/
section
namespace ZFR.ArithmeticRepresentation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
/-- Course-of-values append on internal Cantor-list codes, not host lists. -/
def appendStepGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 3)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 0)])) (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (listConsGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))))))))
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma appendStepGraph_eval (z h n b : M) : appendStepGraph.val.Evalb ![z,h,n,b] ↔
 (n=0 ∧ z=b) ∨ (n≠0 ∧ z=modelListCons (modelListHead n) (znth h (modelListTail n))) := by
 simp [appendStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
  Matrix.comp_vecCons',Matrix.empty_eq,znth_defined.iff,listConsGraph_eval]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
  funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [listHeadGraph_eval,listTailGraph_eval,listConsGraph_eval]
lemma appendStepGraph_total : GraphTotalIn (M := M) appendStepGraph := by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 simp only [appendStepGraph_eval]
 by_cases hn : v 1=0 <;> simp [hn]
noncomputable def appendHistory : PR.Construction M (historyBlueprint appendStepGraph) :=
 historyConstruction appendStepGraph appendStepGraph_total
noncomputable def modelListAppend (n b : M) : M := znth (appendHistory.result ![b] (n+1)) n
lemma modelListAppend_step (n b : M) : appendStepGraph.val.Evalb
 ![modelListAppend n b,appendHistory.result ![b] n,n,b] := by
 unfold modelListAppend appendHistory
 rw [history_last]
 exact (graphValue_spec appendStepGraph appendStepGraph_total _ _).mpr rfl
lemma modelListAppend_lookup (b n w : M) (hn : n<w) :
 znth (appendHistory.result ![b] w) n=modelListAppend n b :=
 history_stable appendStepGraph appendStepGraph_total ![b] n (n+1) w
   (lt_add_one _) (succ_le_iff_lt.mpr hn)
@[simp] theorem modelListAppend_zero (b : M) : modelListAppend 0 b=b := by
 have h := (appendStepGraph_eval _ _ _ _).mp (modelListAppend_step 0 b)
 simpa using h
@[simp] theorem modelListAppend_cons (a t b : M) :
 modelListAppend (modelListCons a t) b=modelListCons a (modelListAppend t b) := by
 have h := (appendStepGraph_eval _ _ _ _).mp (modelListAppend_step (modelListCons a t) b)
 have hn : 0<modelListCons a t := by simp [modelListCons]
 have ht : t<modelListCons a t := by simpa only [modelListTail_cons] using modelListTail_lt _ hn
 rw [modelListHead_cons,modelListTail_cons,modelListAppend_lookup b t _ ht] at h
 simpa [ne_of_gt hn] using h
def appendGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint appendStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 3) :> (![]))))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))
lemma appendGraph_eval (z n b : M) : appendGraph.val.Evalb ![z,n,b] ↔ z=modelListAppend n b := by
 let c := appendHistory (M := M)
 simp [appendGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
  Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
  funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [modelListAppend]
 rfl
lemma appendGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelListAppend (M := M)) appendGraph := by
 refine .mk ?_
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact appendGraph_eval _ _ _
end ZFR.ArithmeticRepresentation
end


