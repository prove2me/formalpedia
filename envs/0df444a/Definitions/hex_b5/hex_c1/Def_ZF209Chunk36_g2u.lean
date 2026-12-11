-- Prove2me | Definitions.hex_b5.hex_c1.Def_ZF209Chunk36_g2u
-- name    : ZF209Chunk36_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:12:25.587015+00:00
-- url     : https://prove2.me/theorems/b5c1c51a-725f-56cf-afac-fc90ba42469b
-- title:
--   ZF209Chunk36_g2u
-- statement:
--   ZF209Chunk36_g2u is a chunk in the ZF209 development, the 36 successor importing only the published Def_ZF209Chunk35_g2u module. It develops model replay and literal/trace certificates for the ZF209 model.

module

public import Definitions.hex_27.hex_e9.Def_ZF209Chunk35_g2u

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
/-! unit: ModelReplay2361 (from ProofSources/ModelReplay2361.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2360 lrec0
theorem p2360 (e : Nat → M) (a0 : M) (a1 : (M → Prop)) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a1 (v 0))) : (t10 (M := M) (t142 (a0) (a1) (t28 (M := M))) (a0)) := by
  let e0  : M := (t28 (M := M))
  let e2  : Prop := (t10 (M := M) (e0) (e0))
  let e4  : M := (t46 (M := M) (e0) ((show M from (t30 (M := M)))))
  let e6  : M := (t65 (M := M) (e4))
  let e10  : M := (t84 (M := M) (a1) ((show M from (t63 (M := M) ((show M from (t64 (M := M) (e4)))) ((show M from (t63 (M := M) (e6) ((show M from (t142 (a0) (a1) (e6)))))))))))
  have v0 := p342 (M := M) ((show M from (t142 (a0) (a1) (e0)))) ((show M from (t50 (M := M) (e2) (a0) (e10)))) (a0)
  have v1 := p2359 (M := M) e (a1) (e0) (a0) predicate
  have v2 := ((v0) (v1))
  have v3 := p986 (M := M) (e2) (a0) (e10)
  have v4 := p340 (M := M) (e0)
  have v5 := ((v3) (v4))
  have v6 := ((v2) (v5))
  exact v6
-- Actual MMB 2361 lrecS
theorem p2361 (e : Nat → M) (a0 : M) (a1 : (M → Prop)) (a2 : M) (a3 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a1 (v 0))) : (t10 (M := M) (t142 (a0) (a1) (t131 (a2) (a3))) (t84 (M := M) (a1) (t63 (M := M) (a2) (t63 (M := M) (a3) (t142 (a0) (a1) (a3)))))) := by
  let e0  : M := (t131 (a2) (a3))
  let e3  : Prop := (t10 (M := M) (e0) ((show M from (t28 (M := M)))))
  let e5  : M := (t46 (M := M) (e0) ((show M from (t30 (M := M)))))
  let e6  : M := (t64 (M := M) (e5))
  let e7  : M := (t65 (M := M) (e5))
  let e8  : M := (t142 (a0) (a1) (e7))
  let e9  : M := (t63 (M := M) (e7) (e8))
  let e10  : M := (t63 (M := M) (e6) (e9))
  let e11  : M := (t84 (M := M) (a1) (e10))
  let e12  : M := (t50 (M := M) (e3) (a0) (e11))
  let e13  : M := (t142 (a0) (a1) (a3))
  let e14  : M := (t63 (M := M) (a3) (e13))
  let e15  : M := (t63 (M := M) (a2) (e14))
  let e16  : M := (t84 (M := M) (a1) (e15))
  let e21  : Prop := (t1 (e3))
  have v0 := p342 (M := M) ((show M from (t142 (a0) (a1) (e0)))) (e12) (e16)
  have v1 := p2359 (M := M) e (a1) (e0) (a0) predicate
  have v2 := ((v0) (v1))
  have v3 := p342 (M := M) (e12) (e11) (e16)
  have v4 := p987 (M := M) (e3) (a0) (e11)
  have v5 := p2191 (M := M) (a2) (a3)
  have v6 : (e21) := (show (e21) from v5)
  have v7 := ((v4) (v6))
  have v8 := ((v3) (v7))
  have v9 := p1480 (M := M) (a1) (e10) (e15)
  have v10 := p1244 (M := M) (e6) (a2) (e9) (e14)
  have v11 := p2199 (M := M) (a2) (a3)
  have v12 := ((v10) (v11))
  have v13 := p1244 (M := M) (e7) (a3) (e8) (e13)
  have v14 := p2200 (M := M) (a2) (a3)
  have v15 := ((v13) (v14))
  have v16 := p2358 (M := M) (a0) (a1) (e7) (a3)
  have v17 := ((v16) (v14))
  have v18 := ((v15) (v17))
  have v19 := ((v12) (v18))
  have v20 := ((v9) (v19))
  have v21 := ((v8) (v20))
  have v22 := ((v2) (v21))
  exact v22

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralContextCodeCertificate (from ProofSources/ModelLiteralContextCodeCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalContextBuildStep_member (k : M) :
 t89 (fun a=>t89 (fun _=>t82 (fun c=>t123 a c))) k ↔
 t65 k=t123 (t64 (t64 k)) (t65 (t65 (t64 k))) := by
 simp [t89,t73,t15,t16,t25,t14,t8,t0,t10,literalGraph_pair_member,p1277,p1278]
 rw [p1277,p1278]
def literalContextBuildStepFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) ((descriptionGraph literalInsertCodePredicate) ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))))))))))
def literalContextBuildStep_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t89 (fun a=>t89 (fun _=>t82 (fun c=>t123 a c))) (v 0)) where
 formula := literalContextBuildStepFormula
 correct := by
  intro v
  rw [literalContextBuildStep_member]
  have hl (x k:M) : unpairLeftGraph.val.Evalb ![x,k] ↔ x=t64 k := by
   rw [literalFst_modelUnpairLeft]; exact graphValue_spec unpairLeftGraph unpairLeftGraph_total x ![k]
  have hr (x k:M) : unpairRightGraph.val.Evalb ![x,k] ↔ x=t65 k := by
   rw [literalSnd_modelUnpairRight]; exact graphValue_spec unpairRightGraph unpairRightGraph_total x ![k]
  have hi (y a c:M) : (descriptionGraph literalInsertCodePredicate).Eval ![y,a,c] e ↔ y=t123 a c :=
   (literalInsertCode_certificate e).correct ![a,c] y
  simp [literalContextBuildStepFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons']
  have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
  simp only [hv,hl,hr,hi,exists_eq_left]
noncomputable def literalContextCode_certificate (e : Nat → M) :
 FunctionGraphCertificate e 1 (fun v=>t143 (v 0)) := by
 let ee : Nat → M := fun i=>Nat.casesOn i 0 e
 let g := literalNestedRec_certificate (literalContextBuildStep_certificate ee)
 refine ⟨substituteZeroParameter g.formula,?_⟩
 intro v y
 rw [substituteZeroParameter_eval]
 exact g.correct v y
def literalContextMembershipFormula (code : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (code ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))
noncomputable def literalContextMembership_certificate (e : Nat → M) :
 FormulaCertificate e 2 (fun v=>t144 (v 0) (v 1)) := by
 let c := literalContextCode_certificate e
 refine ⟨literalContextMembershipFormula c.formula,?_⟩
 intro v
 have hc (s g:M) : c.formula.Eval ![s,g] e ↔ s=t143 g := c.correct ![g] s
 simp [literalContextMembershipFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,hc,literalBitMembershipFormula_eval,exists_eq_left]
 rfl
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2378 (from ProofSources/ModelReplay2378.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2364 lmemseqd
theorem p2366   : (t10 (M := M) (t143 (t28 (M := M))) (t28 (M := M))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) (u1 : M) : M := (t123 u0 u1)
  let e2 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e3 (u0 : M) : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (e2 u0)))
  let e6  : Prop := (t10 (M := M) ((show M from (t143 (e0)))) (e0))
  have v0 := p2360 (M := M) (fun _=>0) (e0) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (e3 x0_0))))) (literalContextBuildStep_certificate (fun _=>0))
  have v1 : (e6) := (show (e6) from v0)
  exact v1
-- Actual MMB 2367 lmemsS
theorem p2367 (a0 : M) (a1 : M)  : (t10 (M := M) (t143 (t131 (a0) (a1))) (t123 (a0) (t143 (a1)))) := by
  let e1  : M := (t143 ((show M from (t131 (a0) (a1)))))
  let e2 (u0 : M) (u1 : M) : M := (t123 u0 u1)
  let e3 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e4 (u0 : M) : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (e3 u0)))
  let e5  : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e6  : M := (t28 (M := M))
  let e10  : M := (t84 (M := M) (e5) ((show M from (t63 (M := M) (a0) ((show M from (t63 (M := M) (a1) ((show M from (t142 (e6) (e5) (a1)))))))))))
  let e11  : M := (t143 (a1))
  let e12  : M := (t123 (a0) (e11))
  let e13  : Prop := (t10 (M := M) (e1) (e10))
  let e14  : Prop := (t10 (M := M) (e10) (e12))
  let e17 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e18 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e19 (u0 : M) : Prop := (t10 (M := M) u0 (e11))
  let e20 (u0 : M) (u1 : M) : Prop := (t2 (e17 u0) (e18 u1))
  let e21 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e20 u0 u1) (e19 u2))
  have v0 := p342 (M := M) (e1) (e10) (e12)
  have v1 := p2361 (M := M) (fun _=>0) (e6) (e5) (a0) (a1) (literalContextBuildStep_certificate (fun _=>0))
  have v2 : (e13) := (show (e13) from v1)
  have v3 := ((v0) (v2))
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p64 (e17 z0) (e18 z1) (e19 z2)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e20 z0 z1) (e19 z2)
  have v6 := fun z0 : M => fun z1 : M => fun z2 : M => p2115 (M := M) (e21 z0 z1 z2) z0 (a0) z2 (e11) (v4 z0 z1 z2) (v5 z0 z1 z2)
  have v7 := fun z0 : M => fun z1 : M => p1495 (M := M) (e20 z0 z1) (e11) (e12) (fun w3 : M => (e2 z0 w3)) ((fun w3 : M => v6 z0 z1 w3))
  have v8 := fun z0 : M => p1537 (M := M) (e17 z0) (a1) (e11) (e12) (fun w4 : M => (e3 z0)) ((fun w4 : M => v7 z0 w4))
  have v9 := p1539 (M := M) (a0) ((show M from (t63 (M := M) (a1) (e11)))) (e12) (fun w3 : M => (e4 w3)) ((fun w3 : M => v8 w3))
  have v10 : (e14) := (show (e14) from v9)
  have v11 := ((v3) (v10))
  exact v11
-- Actual MMB 2368 lmemssn
theorem p2375 (a0 : M)  : (t1 (t144 (a0) (t28 (M := M)))) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t143 (e0))
  let e2  : Prop := (t10 (M := M) (e1) (e0))
  let e3  : Prop := (t144 (a0) (e0))
  let e5  : Prop := (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e0)))))
  let e6  : Prop := (t3 (e3) (e5))
  let e7  : Prop := (t0 (e2) (e6))
  have v0 := p2020 (M := M) (a0) (e1) (e0)
  have v1 : (e7) := (show (e7) from v0)
  have v2 := p2366 (M := M)
  have v3 := b3 (e2) (e6) (v1) (v2)
  have v4 := p2044 (M := M) (a0)
  have v5 := p124 (e5) (e3) (v3) (v4)
  exact v5
-- Actual MMB 2376 lmemS
theorem p2376 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t144 (a0) (t131 (a1) (a2))) (t4 (t10 (M := M) (a0) (a1)) (t144 (a0) (a2)))) := by
  let e0  : M := (t131 (a1) (a2))
  let e1  : Prop := (t144 (a0) (e0))
  let e2  : M := (t143 (a2))
  let e3  : M := (t123 (a1) (e2))
  let e5  : Prop := (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e3)))))
  let e8  : Prop := (t4 ((show Prop from (t10 (M := M) (a0) (a1)))) ((show Prop from (t144 (a0) (a2)))))
  let e9  : M := (t143 (e0))
  let e12  : Prop := (t0 ((show Prop from (t10 (M := M) (e9) (e3)))) ((show Prop from (t3 (e1) (e5)))))
  let e13  : Prop := (t3 (e5) (e8))
  have v0 := p149 (e1) (e5) (e8)
  have v1 := p2020 (M := M) (a0) (e9) (e3)
  have v2 : (e12) := (show (e12) from v1)
  have v3 := p2367 (M := M) (a1) (a2)
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p2121 (M := M) (a0) (a1) (e2)
  have v7 : (e13) := (show (e13) from v6)
  have v8 := ((v5) (v7))
  exact v8
-- Actual MMB 2377 lmem1
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralGrecStepCertificate (from ProofSources/ModelLiteralGrecStepCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalSnd_certificate (e : Nat → M) :
 FunctionGraphCertificate e 1 (fun v => t65 (v 0)) where
 formula := Rew.bind (L:=ℒₒᵣ) Semiterm.bvar Empty.elim ▹ unpairRightGraph.val
 correct := by
   intro v y
   rw [Semiformula.eval_rew,literalSnd_modelUnpairRight]
   have he : (fun x : Empty => Semiterm.val (L:=ℒₒᵣ) (y :> v) e x.elim) = Empty.elim := by funext x; exact x.elim
   change unpairRightGraph.val.Eval (y :> v) (fun x : Empty => Semiterm.val (L:=ℒₒᵣ) (y :> v) e x.elim) ↔ _
   rw [he]
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
   simpa [Function.comp_def,hv,modelUnpairRight] using
     graphValue_spec unpairRightGraph unpairRightGraph_total y ![v 0]


lemma literalGrecStep_member (A : M → Prop) (b k : M) :
 t89 (fun n=>t82 (fun x=>t84 A (t63 (t46 b (t29 n)) x))) k ↔
 t65 k=t84 A (t63 (t46 b (t29 (t64 (t64 k)))) (t65 (t64 k))) := by
 simp [t89,t73,t15,t16,t25,t14,t8,t0,t10,literalGraph_pair_member,p1277,p1278]
noncomputable def literalGrecStep_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t89 (fun n=>t82 (fun x=>t84 A (t63 (t46 (e 1) (t29 n)) x))) (v 0)) := by
 let app := literalApply_certificate a
 let sub := literalSubtractCertificate e
 let fst := literalFst_certificate e
 let snd := literalSnd_certificate e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sub.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.fvar 1) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 3), (Semiterm.numeral 1)]) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (app.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![])))))))))))))))),?_⟩
 intro v
 rw [literalGrecStep_member]
 have hl (u k:M) := fst.correct ![k] u
 have hr (u k:M) := snd.correct ![k] u
 have hs (d b n:M) := sub.correct ![b,n] d
 have ha (y p:M) := app.correct ![p] y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,hl,hr,hs,ha,literalPairGraph_eval,t29]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelBindParameterCertificate (from ProofSources/ModelBindParameterCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def FunctionGraphCertificate.bindFirst {e : Nat → M} {F : M → M → M}
 (g : ∀a : M, FunctionGraphCertificate (fun i=>Nat.casesOn i a e) 1 (fun v=>F a (v 0)))
 (h : ∀a,(g 0).formula=(g a).formula) :
 FunctionGraphCertificate e 2 (fun v=>F (v 1) (v 0)) := by
 refine ⟨Rew.bind (L:=ℒₒᵣ) ![#0,#1] (fun i=>Nat.casesOn i #2 Semiterm.fvar) ▹ (g 0).formula,?_⟩
 intro v y
 rw [Semiformula.eval_rew]
 have hb : (Semiterm.val (L:=ℒₒᵣ) (y :> v) e ∘ (Rew.bind (L:=ℒₒᵣ) ![#0,#1] (fun i : Nat=>Nat.casesOn i #2 Semiterm.fvar)) ∘ Semiterm.bvar) = ![y,v 0] := by
  funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
 have hf : (Semiterm.val (L:=ℒₒᵣ) (y :> v) e ∘ (Rew.bind (L:=ℒₒᵣ) ![#0,#1] (fun i : Nat=>Nat.casesOn i #2 Semiterm.fvar)) ∘ Semiterm.fvar) = (fun i=>Nat.casesOn i (v 1) e) := by
  funext i; cases i <;> rfl
 rw [hb,hf,h (v 1)]
 exact (g (v 1)).correct ![v 0] y
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelTraceDefinitions (from ProofSources/ModelTraceDefinitions.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t170 (a0 : (M → Prop))  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (t53 (M := M) (t2 (t51 (M := M) (t69 (M := M) x0_0)) (t16 (t63 (M := M) (t64 (M := M) x0_0) (t68 (M := M) x0_0)) (a0))))))
noncomputable def t171 (a0 : (M → Prop)) (a1 : M)  : M := (t142 (t30) (t170 (M := M) (a0)) (a1))
noncomputable def t172 (a0 : (M → Prop)) (a1 : M)  : Prop := (t51 (M := M) (t171 (M := M) (a0) (a1)))
noncomputable def t173 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : Prop := (t2 (t172 (M := M) (a0) (a1)) (t144 (a2) (a1)))
noncomputable def t174 (a0 : (M → Prop))  : Prop := (t8 (fun x0_0 : M => (t8 (fun x1_0 : M => (t8 (fun x2_0 : M => (t0 (t16 (t63 (M := M) x0_0 x1_0) (a0)) (t16 (t63 (M := M) x0_0 (t149 (M := M) x1_0 x2_0)) (a0)))))))))

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralTraceStepCertificate (from ProofSources/ModelLiteralTraceStepCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalTraceStepValue_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t53 (t2 (t51 (t69 (v 0))) (t16 (t63 (t64 (v 0)) (t68 (v 0))) A))) := by
 let fst := literalFst_certificate e
 let snd := literalSnd_certificate e
 refine ⟨(∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (fst.formula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (snd.formula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (a.formula ⇜ ((Semiterm.bvar 0) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])) (a.formula ⇜ ((Semiterm.bvar 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.numeral 0)]))))))))))))),?_⟩
 intro v y
 have hl (u k:M) := fst.correct ![k] u
 have hr (u k:M) := snd.correct ![k] u
 have ha (p:M) : a.formula.Eval ![p] e ↔ A p := (a.correct ![p]).symm
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,hl,hr,ha,literalPairGraph_eval]
 classical
 simp only [t53,literalConditional_value,t2,t1,t0,t51,t13,t10,t28,t30,t29,t68,t69,t16]
 by_cases hc : t65 (t65 (v 0))=0 <;> by_cases hp : A (t63 (t64 (v 0)) (t64 (t65 (v 0)))) <;> simp_all
noncomputable def literalTraceStep_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t170 A (v 0)) :=
 literalGraph_certificate (F := fun x=>t53 (t2 (t51 (t69 x)) (t16 (t63 (t64 x) (t68 x)) A))) (literalTraceStepValue_certificate a)
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralTraceCertificate (from ProofSources/ModelLiteralTraceCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalTraceCheck_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t171 A (v 0)) := by
 let g := FunctionGraphCertificate.bindFirst (e := e) (F := fun i n=>t142 i (t170 A) n)
  (fun i : M=>literalNestedRec_certificate (literalTraceStep_certificate (a.prependParameter i))) (by intro i; rfl)
 refine ⟨(g.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))),?_⟩
 intro v y
 have hg (y n i:M) : g.formula.Eval ![y,n,i] e ↔ y=t142 i (t170 A) n := g.correct ![n,i] y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,hg]
 simp [t171,t30,t29,t28]
noncomputable def literalTraceValid_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t172 A (v 0)) := by
 let g := literalTraceCheck_certificate a
 refine ⟨(∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (g.formula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))),?_⟩
 intro v
 have hg (y x:M) := g.correct ![x] y
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,hg,t172,t51,t13,t10,t28,t1]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2756 (from ProofSources/ModelReplay2756.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2726 traceStepeqd
theorem p2750 (a0 : (M → Prop)) (a1 : M) (a2 : M) (a3 : M)  : (t10 (M := M) (t84 (M := M) (t170 (M := M) (a0)) (t63 (M := M) (a1) (t63 (M := M) (a2) (a3)))) (t53 (M := M) (t2 (t51 (M := M) (a3)) (t16 (M := M) (t63 (M := M) (a1) (a2)) (a0))))) := by
  let e0  : M := (t63 (M := M) (a2) (a3))
  let e1  : M := (t63 (M := M) (a1) (e0))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (e1))
  let e3 (u0 : M) : M := (t69 (M := M) u0)
  let e5 (u0 : M) : M := (t64 (M := M) u0)
  let e7 (u0 : M) : M := (t68 (M := M) u0)
  let e9 (u0 : M) : M := (t63 (M := M) (e5 u0) (e7 u0))
  let e10  : M := (t63 (M := M) (a1) (a2))
  let e11 (u0 : M) : Prop := (t51 (M := M) (e3 u0))
  let e12  : Prop := (t51 (M := M) (a3))
  let e13 (u0 : M) : Prop := (t16 (M := M) (e9 u0) (a0))
  let e14  : Prop := (t16 (M := M) (e10) (a0))
  let e15 (u0 : M) : Prop := (t2 (e11 u0) (e13 u0))
  let e16  : Prop := (t2 (e12) (e14))
  let e17  : M := (t53 (M := M) (e16))
  let e18 (u0 : M) : M := (t53 (M := M) (e15 u0))
  let e21  : Prop := (t10 (M := M) ((show M from (t84 (M := M) ((show (M → Prop) from (t170 (M := M) (a0)))) (e1)))) (e17))
  have v0 := p1305 (M := M) (a1) (a2) (a3)
  have v1 := fun z0 : M => p8 (e2 z0)
  have v2 := fun z0 : M => p1296 (M := M) (e2 z0) z0 (e1) (v1 z0)
  have v3 := fun z0 : M => p362 (M := M) (e2 z0) (e3 z0) ((show M from (t69 (M := M) (e1)))) (a3) (v0) (v2 z0)
  have v4 := fun z0 : M => p993 (M := M) (e2 z0) (e3 z0) (a3) (v3 z0)
  have v5 := p1277 (M := M) (a1) (e0)
  have v6 := fun z0 : M => p1266 (M := M) (e2 z0) z0 (e1) (v1 z0)
  have v7 := fun z0 : M => p362 (M := M) (e2 z0) (e5 z0) ((show M from (t64 (M := M) (e1)))) (a1) (v5) (v6 z0)
  have v8 := p1304 (M := M) (a1) (a2) (a3)
  have v9 := fun z0 : M => p1294 (M := M) (e2 z0) z0 (e1) (v1 z0)
  have v10 := fun z0 : M => p362 (M := M) (e2 z0) (e7 z0) ((show M from (t68 (M := M) (e1)))) (a2) (v8) (v9 z0)
  have v11 := fun z0 : M => p1243 (M := M) (e2 z0) (e5 z0) (a1) (e7 z0) (a2) (v7 z0) (v10 z0)
  have v12 := fun z0 : M => p574 (M := M) (e2 z0) (e9 z0) (e10) (a0) (v11 z0)
  have v13 := fun z0 : M => p196 (e2 z0) (e11 z0) (e12) (e13 z0) (e14) (v4 z0) (v12 z0)
  have v14 := fun z0 : M => p997 (M := M) (e2 z0) (e15 z0) (e16) (v13 z0)
  have v15 := p1494 (M := M) (e1) (e17) (fun w2 : M => (e18 w2)) ((fun w2 : M => v14 w2))
  have v16 : (e21) := (show (e21) from v15)
  exact v16
-- Actual MMB 2751 traceCheck_nil
theorem p2751 (env : Nat → M) (a0 : (M → Prop)) (c0 : ZF209.MM0ModelPeano.FormulaCertificate env 1 (fun v=>a0 (v 0)))  : (t10 (M := M) (t171 (M := M) (a0) (t28 (M := M))) (t30 (M := M))) := by
  let e0  : M := (t30 (M := M))
  let e4  : Prop := (t10 (M := M) ((show M from (t171 (M := M) (a0) ((show M from (t28 (M := M))))))) (e0))
  have v0 := p2360 (M := M) env (e0) ((show (M → Prop) from (t170 (M := M) (a0)))) (literalTraceStep_certificate c0)
  have v1 : (e4) := (show (e4) from v0)
  exact v1
-- Actual MMB 2752 traceCheck_cons
theorem p2752 (env : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (c0 : ZF209.MM0ModelPeano.FormulaCertificate env 1 (fun v=>a0 (v 0)))  : (t10 (M := M) (t171 (M := M) (a0) (t131 (a1) (a2))) (t53 (M := M) (t2 (t172 (M := M) (a0) (a2)) (t16 (M := M) (t63 (M := M) (a1) (a2)) (a0))))) := by
  let e1  : M := (t171 (M := M) (a0) ((show M from (t131 (a1) (a2)))))
  let e2  : (M → Prop) := (t170 (M := M) (a0))
  let e3  : M := (t30 (M := M))
  let e4  : M := (t142 (e3) (e2) (a2))
  let e7  : M := (t84 (M := M) (e2) ((show M from (t63 (M := M) (a1) ((show M from (t63 (M := M) (a2) (e4))))))))
  let e12  : M := (t53 (M := M) ((show Prop from (t2 ((show Prop from (t172 (M := M) (a0) (a2)))) ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a1) (a2)))) (a0))))))))
  let e13  : Prop := (t10 (M := M) (e1) (e7))
  let e14  : Prop := (t10 (M := M) (e7) (e12))
  have v0 := p342 (M := M) (e1) (e7) (e12)
  have v1 := p2361 (M := M) env (e3) (e2) (a1) (a2) (literalTraceStep_certificate c0)
  have v2 : (e13) := (show (e13) from v1)
  have v3 := ((v0) (v2))
  have v4 := p2750 (M := M) (a0) (a1) (a2) (e4)
  have v5 : (e14) := (show (e14) from v4)
  have v6 := ((v3) (v5))
  exact v6
-- Actual MMB 2753 traceValid_nil
theorem p2753 (env : Nat → M) (a0 : (M → Prop)) (c0 : ZF209.MM0ModelPeano.FormulaCertificate env 1 (fun v=>a0 (v 0)))  : (t172 (M := M) (a0) (t28 (M := M))) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t171 (M := M) (a0) (e0))
  let e2  : M := (t30 (M := M))
  let e3  : Prop := (t10 (M := M) (e1) (e2))
  let e4  : Prop := (t172 (M := M) (a0) (e0))
  let e5  : Prop := (t51 (M := M) (e2))
  let e6  : Prop := (t3 (e4) (e5))
  let e7  : Prop := (t0 (e3) (e6))
  have v0 := p994 (M := M) (e1) (e2)
  have v1 : (e7) := (show (e7) from v0)
  have v2 := p2751 (M := M) env (a0) c0
  have v3 := b3 (e3) (e6) (v1) (v2)
  have v4 := p999 (M := M)
  have v5 := p118 (e5) (e4) (v3) (v4)
  exact v5
-- Actual MMB 2754 traceValid_cons
theorem p2754 (env : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (c0 : ZF209.MM0ModelPeano.FormulaCertificate env 1 (fun v=>a0 (v 0)))  : (t3 (t172 (M := M) (a0) (t131 (a1) (a2))) (t2 (t172 (M := M) (a0) (a2)) (t16 (M := M) (t63 (M := M) (a1) (a2)) (a0)))) := by
  let e0  : M := (t131 (a1) (a2))
  let e1  : Prop := (t172 (M := M) (a0) (e0))
  let e5  : Prop := (t2 ((show Prop from (t172 (M := M) (a0) (a2)))) ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a1) (a2)))) (a0)))))
  let e6  : M := (t53 (M := M) (e5))
  let e7  : Prop := (t51 (M := M) (e6))
  let e8  : M := (t171 (M := M) (a0) (e0))
  let e11  : Prop := (t0 ((show Prop from (t10 (M := M) (e8) (e6)))) ((show Prop from (t3 (e1) (e7)))))
  have v0 := p149 (e1) (e7) (e5)
  have v1 := p994 (M := M) (e8) (e6)
  have v2 : (e11) := (show (e11) from v1)
  have v3 := p2752 (M := M) env (a0) (a1) (a2) c0
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1011 (M := M) (e5)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 2755 traceDerives_head
end ZF209.MM0ModelReplay
end

section
/-! unit: ExactTailIteration (from ProofSources/ExactTailIteration.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleTail_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelListTail (M:=M)) listTailGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact listTailGraph_eval _ _)
def tailIterationBlueprint : PR.Blueprint 1 where
 zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])
 succ := .mkSigma (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))
noncomputable def tailIterationConstruction : PR.Construction M tailIterationBlueprint where
 zero := fun v => v 0
 succ := fun _ _ z => modelListTail z
 zero_defined := .mk (by intro v; simp [tailIterationBlueprint])
 succ_defined := .mk (by intro v; simp [tailIterationBlueprint,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,ruleTail_defined.iff])
noncomputable def modelTailIter (k n : M) : M := tailIterationConstruction.result ![n] k
def tailIterationGraph : 𝚺ᴬ₁.Semisentence 3 := tailIterationBlueprint.resultDef
lemma tailIterationGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelTailIter (M:=M)) tailIterationGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact tailIterationConstruction.result_defined_iff _)
lemma modelTailIter_zero (n : M) : modelTailIter 0 n=n := tailIterationConstruction.result_zero ![n]
lemma modelTailIter_succ (k n : M) : modelTailIter (k+1) n=modelListTail (modelTailIter k n) :=
 tailIterationConstruction.result_succ ![n] k
end ZFR.ArithmeticRepresentation
end


