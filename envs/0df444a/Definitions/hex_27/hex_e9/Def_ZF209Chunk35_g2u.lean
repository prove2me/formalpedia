-- Prove2me | Definitions.hex_27.hex_e9.Def_ZF209Chunk35_g2u
-- name    : ZF209Chunk35_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:07:19.611584+00:00
-- url     : https://prove2.me/theorems/27e9ed59-f11c-55aa-bc06-e157ff775d4b
-- title:
--   ZF209Chunk35_g2u
-- statement:
--   ZF209Chunk35_g2u is a chunk in the ZF209 development, the 35 successor importing only the published Def_ZF209Chunk34_g2u module. It develops model history lookup, replay, literal course and family/domain size certificates for the ZF209 model.

module

public import Definitions.hex_52.hex_85.Def_ZF209Chunk34_g2u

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
/-! unit: ModelHistoryLookupCertificate (from ProofSources/ModelHistoryLookupCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def historyLookupFormula : ArithmeticSemiformula Nat 2 :=
 (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.fvar 0), (Semiterm.bvar 1)]) ((descriptionGraph literalBitApplicationPredicate) ⇜ ((Semiterm.fvar 1) :> ((Semiterm.fvar 0) :> ((Semiterm.bvar 0) :> (![]))))))
lemma historyLookupFormula_eval (e : Nat → M) (h n : M) :
 historyLookupFormula.Eval ![h,n] e ↔ (e 0<n → t84 (t120 h) (e 0)=e 1) := by
 simp [historyLookupFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x : M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp only [hv]
 have hg : (descriptionGraph literalBitApplicationPredicate).Eval ![e 1,e 0,h] e ↔ e 1=t84 (t120 h) (e 0) :=
   (literalBitApplication_certificate e).correct ![e 0,h] (e 1)
 simp only [hg]
 simp [eq_comm]
noncomputable def historyLookup_certificate {e : Nat → M} {A : M → Prop}
 (p : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>e 0<v 0 → t84 (t120 (t137 A (v 0))) (e 0)=e 1) := by
 let q : FormulaCertificate e 2 (fun v=>e 0<v 1 → t84 (t120 (v 0)) (e 0)=e 1) := {
   formula := historyLookupFormula
   correct := by
     intro v
     have hv : ![v 0,v 1]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
     rw [←hv]
     exact (historyLookupFormula_eval e (v 0) (v 1)).symm
 }
 exact (literalHistory_certificate p).substitute q
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2322 (from ProofSources/ModelReplay2322.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2322 srecauxapp
theorem p2322 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t0 (t48 (M := M) (a1) (a2)) (t10 (M := M) (t84 (M := M) (t120 (t137 (a0) (a2))) (a1)) (t138 (a0) (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : M := (t137 (a0) u0)
  let e2  : M := (t137 (a0) (a2))
  let e3 (u0 : M) : (M → Prop) := (t120 (e1 u0))
  let e4  : (M → Prop) := (t120 (e2))
  let e5 (u0 : M) : M := (t84 (M := M) (e3 u0) (a1))
  let e6  : M := (t84 (M := M) (e4) (a1))
  let e7  : M := (t138 (a0) (a1))
  let e8 (u0 : M) : Prop := (t48 (M := M) (a1) u0)
  let e9  : Prop := (t48 (M := M) (a1) (a2))
  let e10 (u0 : M) : Prop := (t10 (M := M) (e5 u0) (e7))
  let e11  : Prop := (t10 (M := M) (e6) (e7))
  let e12  : M := (t28 (M := M))
  let e13 (u0 : M) : Prop := (t10 (M := M) u0 (e12))
  let e14  : M := (t137 (a0) (e12))
  let e15  : (M → Prop) := (t120 (e14))
  let e16  : M := (t84 (M := M) (e15) (a1))
  let e17  : Prop := (t48 (M := M) (a1) (e12))
  let e18  : Prop := (t10 (M := M) (e16) (e7))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) : M := (t137 (a0) u0)
  let e21 (u0 : M) : (M → Prop) := (t120 (e20 u0))
  let e22 (u0 : M) : M := (t84 (M := M) (e21 u0) (a1))
  let e23 (u0 : M) : Prop := (t48 (M := M) (a1) u0)
  let e24 (u0 : M) : Prop := (t10 (M := M) (e22 u0) (e7))
  let e25 (u0 : M) : M := (t29 (M := M) u0)
  let e26 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e25 u1))
  let e27 (u0 : M) : M := (t137 (a0) (e25 u0))
  let e28 (u0 : M) : (M → Prop) := (t120 (e27 u0))
  let e29 (u0 : M) : M := (t84 (M := M) (e28 u0) (a1))
  let e30 (u0 : M) : Prop := (t48 (M := M) (a1) (e25 u0))
  let e31 (u0 : M) : Prop := (t10 (M := M) (e29 u0) (e7))
  let e33  : Prop := (t0 (e17) (e18))
  let e34 (u0 : M) : M := (t84 (M := M) (a0) (e20 u0))
  let e35 (u0 : M) : (M → Prop) := (t136 (e21 u0) u0 (e34 u0))
  let e36 (u0 : M) : Prop := (t17 (M := M) (e28 u0) (e35 u0))
  let e37 (u0 : M) : M := (t84 (M := M) (e35 u0) (a1))
  let e38 (u0 : M) : Prop := (t10 (M := M) (e29 u0) (e37 u0))
  let e39 (u0 : M) : Prop := (t13 (M := M) (a1) u0)
  let e40 (u0 : M) : Prop := (t10 (M := M) (e37 u0) (e22 u0))
  let e41 (u0 : M) : Prop := (t10 (M := M) (a1) u0)
  let e42  : M := (t29 (M := M) (a1))
  let e43  : M := (t137 (a0) (e42))
  let e44 (u0 : M) : Prop := (t0 (e41 u0) (e31 u0))
  let e45 (u0 : M) : Prop := (t0 (e23 u0) (e24 u0))
  let e46 (u0 : M) : Prop := (t47 (M := M) (a1) u0)
  let e47 (u0 : M) : Prop := (t4 (e23 u0) (e41 u0))
  let e48 (u0 : M) : Prop := (t0 (e8 u0) (e10 u0))
  let e49  : Prop := (t0 (e9) (e11))
  let e50 (u0 : M) : Prop := (t0 (e30 u0) (e31 u0))
  let ee : Nat → M := fun i => Nat.casesOn i a1 (fun i => Nat.casesOn i e7 e)
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e48 (v 0)) := {
    formula := (historyLookup_certificate ((predicate.prependParameter e7).prependParameter a1)).formula
    correct := by
      intro v
      simpa [e48,e8,e10,e5,e3,e1,ee,t0,t10,literalLt_order] using
        (historyLookup_certificate ((predicate.prependParameter e7).prependParameter a1)).correct v
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p890 (M := M) (e0 z0) (a1) z0 (a2) (v0 z0)
  have v2 := fun z0 : M => p2310 (M := M) (e0 z0) (a0) z0 (a2) (v0 z0)
  have v3 := fun z0 : M => p2015 (M := M) (e0 z0) (e1 z0) (e2) (v2 z0)
  have v4 := fun z0 : M => p1477 (M := M) (e0 z0) (e3 z0) (e4) (a1) (v3 z0)
  have v5 := fun z0 : M => p348 (M := M) (e0 z0) (e5 z0) (e6) (e7) (v4 z0)
  have v6 := fun z0 : M => p188 (e0 z0) (e8 z0) (e9) (e10 z0) (e11) (v1 z0) (v5 z0)
  have v7 := fun z0 : M => p8 (e13 z0)
  have v8 := fun z0 : M => p890 (M := M) (e13 z0) (a1) z0 (e12) (v7 z0)
  have v9 := fun z0 : M => p2310 (M := M) (e13 z0) (a0) z0 (e12) (v7 z0)
  have v10 := fun z0 : M => p2015 (M := M) (e13 z0) (e1 z0) (e14) (v9 z0)
  have v11 := fun z0 : M => p1477 (M := M) (e13 z0) (e3 z0) (e15) (a1) (v10 z0)
  have v12 := fun z0 : M => p348 (M := M) (e13 z0) (e5 z0) (e16) (e7) (v11 z0)
  have v13 := fun z0 : M => p188 (e13 z0) (e8 z0) (e17) (e10 z0) (e18) (v8 z0) (v12 z0)
  have v14 := fun z0 : M => fun z1 : M => p8 (e19 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p890 (M := M) (e19 z0 z1) (a1) z0 z1 (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p2310 (M := M) (e19 z0 z1) (a0) z0 z1 (v14 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p2015 (M := M) (e19 z0 z1) (e1 z0) (e20 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p1477 (M := M) (e19 z0 z1) (e3 z0) (e21 z1) (a1) (v17 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p348 (M := M) (e19 z0 z1) (e5 z0) (e22 z1) (e7) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p188 (e19 z0 z1) (e8 z0) (e23 z1) (e10 z0) (e24 z1) (v15 z0 z1) (v19 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p8 (e26 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p890 (M := M) (e26 z0 z1) (a1) z0 (e25 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p2310 (M := M) (e26 z0 z1) (a0) z0 (e25 z1) (v21 z0 z1)
  have v24 := fun z0 : M => fun z1 : M => p2015 (M := M) (e26 z0 z1) (e1 z0) (e27 z1) (v23 z0 z1)
  have v25 := fun z0 : M => fun z1 : M => p1477 (M := M) (e26 z0 z1) (e3 z0) (e28 z1) (a1) (v24 z0 z1)
  have v26 := fun z0 : M => fun z1 : M => p348 (M := M) (e26 z0 z1) (e5 z0) (e29 z1) (e7) (v25 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p188 (e26 z0 z1) (e8 z0) (e30 z1) (e10 z0) (e31 z1) (v22 z0 z1) (v26 z0 z1)
  have v28 := p22 (e17) (e18)
  have v29 := p904 (M := M) (a1)
  have v30 := ((v28) (v29))
  have v31 := fun z0 : M => p910 (M := M) (a1) z0
  have v32 := fun z0 : M => p926 (M := M) (a1) z0
  have v33 := fun z0 : M => p1478 (M := M) (e28 z0) (e35 z0) (a1)
  have v34 := fun z0 : M => p2313 (M := M) e (a0) z0 predicate
  have v35 := fun z0 : M => ((v33 z0) (v34 z0))
  have v36 := fun z0 : M => p2298 (M := M) (e21 z0) z0 (e34 z0) (a1)
  have v37 := fun z0 : M => p914 (M := M) (a1) z0
  have v38 := fun z0 : M => p10 (e23 z0) (e39 z0) (e40 z0) (v36 z0) (v37 z0)
  have v39 := fun z0 : M => p360 (M := M) (e23 z0) (e29 z0) (e37 z0) (e22 z0) (v35 z0) (v38 z0)
  have v40 := fun z0 : M => p348 (M := M) (e23 z0) (e29 z0) (e22 z0) (e7) (v39 z0)
  have v41 := fun z0 : M => p110 (e23 z0) (e31 z0) (e24 z0) (v40 z0)
  have v42 := fun z0 : M => p5 (e23 z0) (e24 z0) (e31 z0) (v41 z0)
  have v43 := fun z0 : M => p341 (M := M) (a1) z0
  have v44 := fun z0 : M => p740 (M := M) (e41 z0) z0 (a1) (v43 z0)
  have v45 := fun z0 : M => p2310 (M := M) (e41 z0) (a0) (e25 z0) (e42) (v44 z0)
  have v46 := fun z0 : M => p2022 (M := M) (e41 z0) (e27 z0) (e43) (a1) (v45 z0)
  have v47 : (∀ z0 : M, (e44 z0)) := (show (∀ z0 : M, (e44 z0)) from v46)
  have v48 := fun z0 : M => p4 (e45 z0) (e44 z0) (v47 z0)
  have v49 := fun z0 : M => p252 (e45 z0) (e23 z0) (e41 z0) (e31 z0) (v42 z0) (v48 z0)
  have v50 := fun z0 : M => p161 (e45 z0) (e46 z0) (e47 z0) (e31 z0) (v32 z0) (v49 z0)
  have v51 := fun z0 : M => p162 (e45 z0) (e30 z0) (e46 z0) (e31 z0) (v31 z0) (v50 z0)
  have v52 := p741 (M := M) ee (fun w1 : M => (a2)) (fun w0 : M => (e48 w0)) (fun w1 : M => (e33)) (fun w1 : M => (e49)) (fun w1 : M => (e45 w1)) (fun w1 : M => (e50 w1)) inductionCertificate ((fun w0 : M => (fun w1 : M => v6 w0))) ((fun w0 : M => (fun w1 : M => v13 w0))) ((fun w0 : M => (fun w1 : M => v20 w0 w1))) ((fun w0 : M => (fun w1 : M => v27 w0 w1))) ((fun w1 : M => v30)) ((fun w1 : M => v51 w1)) 0
  exact v52

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralCourseRecCertificate (from ProofSources/ModelLiteralCourseRecCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalCourseRecFormula (hist : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (hist ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> (![])))) ((descriptionGraph literalBitApplicationPredicate) ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))
noncomputable def literalCourseRec_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t138 A (v 0)) := by
 let h := literalHistory_certificate a
 refine ⟨literalCourseRecFormula h.formula,?_⟩
 intro v y
 have hh (s n:M) : h.formula.Eval ![s,n] e ↔ s=t137 A n := h.correct ![n] s
 have hb (y n s:M) : (descriptionGraph literalBitApplicationPredicate).Eval ![y,n,s] e ↔ y=t84 (t120 s) n :=
  (literalBitApplication_certificate e).correct ![n,s] y
 simp [literalCourseRecFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,hh,hb]
 simp [t138,t29,Matrix.empty_eq]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2326 (from ProofSources/ModelReplay2326.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2323 srecval2
theorem p2323 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t10 (M := M) (t138 (a0) (a1)) (t84 (M := M) (a0) (t137 (a0) (a1)))) := by
  let e1  : M := (t29 (M := M) (a1))
  let e3  : (M → Prop) := (t120 ((show M from (t137 (a0) (e1)))))
  let e4  : M := (t84 (M := M) (e3) (a1))
  let e5  : M := (t137 (a0) (a1))
  let e6  : M := (t84 (M := M) (a0) (e5))
  let e12  : (M → Prop) := (t120 (e5))
  let e13  : (M → Prop) := (t136 (e12) (a1) (e6))
  have v0 := p332 (M := M) ((show M from (t138 (a0) (a1)))) (e4) (e6)
  have v1 := p2322 (M := M) e (a0) (a1) (e1) predicate
  have v2 := p902 (M := M) (a1)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p342 (M := M) (e4) ((show M from (t84 (M := M) (e13) (a1)))) (e6)
  have v6 := p1478 (M := M) (e3) (e13) (a1)
  have v7 := p2313 (M := M) e (a0) (a1) predicate
  have v8 := ((v6) (v7))
  have v9 := ((v5) (v8))
  have v10 := p2297 (M := M) (e12) (a1) (e6)
  have v11 := ((v9) (v10))
  have v12 := ((v4) (v11))
  exact v12
-- Actual MMB 2324 srecres
theorem p2324 (e : Nat → M) (a0 : (M → Prop)) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t17 (M := M) (t81 (M := M) (t82 (M := M) (fun x2_0 : M => (t138 (a0) x2_0))) (t120 (t124 (a2)))) (t120 (t137 (a0) (a2)))) := by
  let e0 (u0 : M) : M := (t138 (a0) u0)
  let e3  : (M → Prop) := (t120 ((show M from (t124 (a2)))))
  let e6  : (M → Prop) := (t120 ((show M from (t137 (a0) (a2)))))
  let e7 (u0 : M) : M := (t84 (M := M) (e6) u0)
  let e8  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e7 x0_0)))
  let e9  : (M → Prop) := (t81 (M := M) (e8) (e3))
  let e10 (u0 : M) : Prop := (t16 (M := M) u0 (e3))
  let e11 (u0 : M) : Prop := (t48 (M := M) u0 (a2))
  let e12 (u0 : M) : Prop := (t10 (M := M) (e7 u0) (e0 u0))
  let e13 (u0 : M) : Prop := (t0 (e10 u0) (e12 u0))
  let e19  : (M → Prop) := (t76 (M := M) (e6))
  let e20  : (M → Prop) := (t81 (M := M) (e8) (e19))
  have v0 := p559 (M := M) ((show (M → Prop) from (t81 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e0 x0_0))))) (e3)))) (e9) (e6)
  have v1 := p1455 (M := M) (e3) (fun w1 : M => (e7 w1)) (fun w1 : M => (e0 w1))
  have v2 := fun z0 : M => p2139 (M := M) z0 (a2)
  have v3 := fun z0 : M => p2322 (M := M) e (a0) z0 (a2) predicate
  have v4 := fun z0 : M => p155 (e10 z0) (e11 z0) (e12 z0) (v2 z0) (v3 z0)
  have v5 := b325 (M := M) (fun w0 : M => (e13 w0)) ((fun w0 : M => v4 w0))
  have v6 := ((v1) (v5))
  have v7 := ((v0) (v6))
  have v8 := p559 (M := M) (e9) (e20) (e6)
  have v9 := p1421 (M := M) (e8) (e19) (e3)
  have v10 := p2314 (M := M) e (a0) (a2) predicate
  have v11 := ((v9) (v10))
  have v12 := ((v8) (v11))
  have v13 := p1499 (M := M) (e6)
  have v14 := p2315 (M := M) e (a0) (a2) predicate
  have v15 := p118 ((show Prop from (t72 (M := M) (e6)))) ((show Prop from (t17 (M := M) (e20) (e6)))) (v13) (v14)
  have v16 := ((v12) (v15))
  have v17 := ((v7) (v16))
  exact v17
-- Actual MMB 2325 srecrlam
theorem p2326 (e : Nat → M) (a0 : M) (a1 : M) (a3 : M → M) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a3 (v 0)))  : (t0 (t10 (M := M) (a0) (t135 (M := M) (t124 (a1)) (fun x2_0 : M => (a3 x2_0)))) (t10 (M := M) (t125 (t76 (M := M) (t120 (a0)))) (a1))) := by
  let e0  : M := (t124 (a1))
  let e1  : M := (t135 (M := M) (e0) (fun x0_0 : M => (a3 x0_0)))
  let e2  : Prop := (t10 (M := M) (a0) (e1))
  let e3  : (M → Prop) := (t120 (a0))
  let e4  : (M → Prop) := (t120 (e1))
  let e5  : (M → Prop) := (t76 (M := M) (e3))
  let e7  : (M → Prop) := (t120 (e0))
  have v0 := p2150 (M := M) (a1)
  have v1 := p2267 (M := M) e (fun w0 : M => (e0)) (fun w0 : M => (a3 w0)) graph 0
  have v2 := p2016 (M := M) (a0) (e1)
  have v3 := p1376 (M := M) (e2) (e3) (e4) (v2)
  have v4 := p568 (M := M) (e5) ((show (M → Prop) from (t76 (M := M) (e4)))) (e7) (e2) (v1) (v3)
  have v5 := p2145 (M := M) (e2) (e5) (e7) (v4)
  have v6 := p362 (M := M) (e2) ((show M from (t125 (e5)))) ((show M from (t125 (e7)))) (a1) (v0) (v5)
  exact v6

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2328 (from ProofSources/ModelReplay2328.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2327 sreclem2
theorem p2327 (e : Nat → M) (a0 : M) (a1 : M) (a3 : M → M) (a4 : M → M) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a3 (v 0)))  : (∀ z0 : M, (t0 (t10 (M := M) (a0) (t135 (M := M) (t124 (a1)) (fun x2_0 : M => (a3 x2_0)))) (t0 (t48 (M := M) (a4 z0) (a1)) (t10 (M := M) (t84 (M := M) (t120 (a0)) (a4 z0)) (t43 (M := M) (a4 z0) (fun x3_1 : M => (a3 x3_1))))))) := by
  let e0  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e1  : M := (t124 (a1))
  let e2  : (M → Prop) := (t120 (e1))
  let e3  : (M → Prop) := (t81 (M := M) (e0) (e2))
  let e6  : (M → Prop) := (t120 (a0))
  let e9  : Prop := (t10 (M := M) (a0) ((show M from (t121 (e3)))))
  let e12  : Prop := (t10 (M := M) (a0) ((show M from (t135 (M := M) (e1) (fun x0_0 : M => (a3 x0_0))))))
  let e13 (u0 : M) : Prop := (t48 (M := M) (a4 u0) (a1))
  let e14 (u0 : M) : Prop := (t2 (e12) (e13 u0))
  let e15 (u0 : M) : Prop := (t0 (e14 u0) (e9))
  let e16 (u0 : M) : Prop := (t16 (M := M) (a4 u0) (e2))
  let e17 (u0 : M) : M := (t84 (M := M) (e3) (a4 u0))
  let e18 (u0 : M) : M := (t84 (M := M) (e0) (a4 u0))
  let e19 (u0 : M) : Prop := (t10 (M := M) (e17 u0) (e18 u0))
  let e20 (u0 : M) : M := (t84 (M := M) (e6) (a4 u0))
  let e21 (u0 : M) : M := (t43 (M := M) (a4 u0) (fun x0_1 : M => (a3 x0_1)))
  let e22 (u0 : M) : Prop := (t10 (M := M) (e20 u0) (e21 u0))
  let ee : Nat → M := fun i => Nat.casesOn i e1 e
  let restrictionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e3 (v 0)) :=
    literalRestrictedGraph_certificate (literalBitAt_certificate ee 0) (graph.prependParameter e1)
  have v0 := fun z0 : M => p1492 (M := M) (fun w0 : M => (a3 w0)) (fun w0 : M => (a4 w0)) z0
  have v1 := p2098 (M := M) ee (e3) (a0) restrictionCertificate
  have v2 := p1449 (M := M) e (e2) (fun w1 : M => (a3 w1)) graph
  have v3 := p2090 (M := M) (e1)
  have v4 := ((v2) (v3))
  have v5 := ((v1) (v4))
  have v6 := fun z0 : M => p53 (e12) (e13 z0)
  have v7 : (∀ z0 : M, (e15 z0)) := (show (∀ z0 : M, (e15 z0)) from v6)
  have v8 := fun z0 : M => p154 (e14 z0) (e9) ((show Prop from (t17 (M := M) (e6) (e3)))) (v5) (v7 z0)
  have v9 := fun z0 : M => p1477 (M := M) (e14 z0) (e6) (e3) (a4 z0) (v8 z0)
  have v10 := fun z0 : M => p1490 (M := M) (e2) (e0) (a4 z0)
  have v11 := fun z0 : M => p2139 (M := M) (a4 z0) (a1)
  have v12 := fun z0 : M => p54 (e12) (e13 z0)
  have v13 := fun z0 : M => p154 (e14 z0) (e13 z0) (e16 z0) (v11 z0) (v12 z0)
  have v14 := fun z0 : M => p10 (e14 z0) (e16 z0) (e19 z0) (v10 z0) (v13 z0)
  have v15 := fun z0 : M => p357 (M := M) (e14 z0) (e20 z0) (e17 z0) (e18 z0) (v9 z0) (v14 z0)
  have v16 := fun z0 : M => p362 (M := M) (e14 z0) (e20 z0) (e18 z0) (e21 z0) (v0 z0) (v15 z0)
  have v17 := fun z0 : M => p84 (e12) (e13 z0) (e22 z0) (v16 z0)
  exact v17
-- Actual MMB 2328 srecval
theorem p2328 (e : Nat → M) (a1 : (M → Prop)) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a1 (v 0)))  : (t10 (M := M) (t138 (a1) (a2)) (t84 (M := M) (a1) (t135 (M := M) (t124 (a2)) (fun x2_0 : M => (t138 (a1) x2_0))))) := by
  let e1  : M := (t137 (a1) (a2))
  let e3  : M := (t124 (a2))
  let e4 (u0 : M) : M := (t138 (a1) u0)
  let e5  : M := (t135 (M := M) (e3) (fun x0_0 : M => (e4 x0_0)))
  let e11  : (M → Prop) := (t120 (e1))
  let e12  : M := (t121 (e11))
  let e15  : (M → Prop) := (t81 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e4 x0_0))))) ((show (M → Prop) from (t120 (e3)))))
  let e18  : Prop := (t0 ((show Prop from (t17 (M := M) (e15) (e11)))) ((show Prop from (t10 (M := M) (e5) (e12)))))
  have v0 := p344 (M := M) ((show M from (t138 (a1) (a2)))) ((show M from (t84 (M := M) (a1) (e1)))) ((show M from (t84 (M := M) (a1) (e5))))
  have v1 := p2323 (M := M) e (a1) (a2) predicate
  have v2 := ((v0) (v1))
  have v3 := p1480 (M := M) (a1) (e5) (e1)
  have v4 := p342 (M := M) (e5) (e12) (e1)
  have v5 := p2092 (M := M) (e15) (e11)
  have v6 : (e18) := (show (e18) from v5)
  have v7 := p2324 (M := M) e (a1) (a2) predicate
  have v8 := ((v6) (v7))
  have v9 := ((v4) (v8))
  have v10 := p2096 (M := M) (e1)
  have v11 := ((v9) (v10))
  have v12 := ((v3) (v11))
  have v13 := ((v2) (v12))
  exact v13

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralFamilySizeCertificate (from ProofSources/ModelLiteralFamilySizeCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalFamilyLeastPredicate (φ : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (φ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))
def literalFamilyLeast_certificate {e : Nat → M} {P : M → M → Prop}
 (p : FormulaCertificate e 2 (fun v=>P (v 0) (v 1))) :
 FunctionGraphCertificate e 1 (fun v=>t90 (fun k=>P k (v 0))) := by
 let q : FormulaCertificate e 2 (fun v=>t2 (P (v 0) (v 1)) (t8 (fun k=>t0 (P k (v 1)) (t47 (v 0) k)))) := {
  formula := literalFamilyLeastPredicate p.formula
  correct := by
   intro v
   have hp (k x:M) : p.formula.Eval ![k,x] e ↔ P k x := (p.correct ![k,x]).symm
   simp [literalFamilyLeastPredicate,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
   have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
    funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
   simp only [hv,hp]
   simp [t2,t1,t0,t8,literalLe_order] }
 exact FunctionGraphCertificate.ofDescription q

def literalFamilyBoundPredicate (φ : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))
def literalFamilySize_certificate {e : Nat → M} {P : M → M → Prop}
 (p : FormulaCertificate e 2 (fun v=>P (v 0) (v 1))) :
 FunctionGraphCertificate e 1 (fun v=>t125 (fun k=>P k (v 0))) := by
 let q : FormulaCertificate e 2 (fun v=>t18 (fun k=>P k (v 1)) (t120 (t124 (v 0)))) := {
  formula := literalFamilyBoundPredicate p.formula
  correct := by
   intro v
   have hp (k x:M) : p.formula.Eval ![k,x] e ↔ P k x := (p.correct ![k,x]).symm
   simp [literalFamilyBoundPredicate,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
   have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
    funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
   simp only [hv,hp]
   simp [t18,t8,t0,t16,literalUpto_member] }
 exact literalFamilyLeast_certificate (P:=fun n x=>t18 (fun k=>P k x) (t120 (t124 n))) q
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralDomainSizeCertificate (from ProofSources/ModelLiteralDomainSizeCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalBitDomainFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))
lemma literalBitDomainFormula_eval (e : Nat → M) (k s : M) :
 literalBitDomainFormula.Eval ![k,s] e ↔ t76 (t120 s) k := by
 simp [literalBitDomainFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,literalPairGraph_eval,literalBitMembershipFormula_eval,exists_eq_left]
 simp [t76,t15,t9,t1,t8,t16]
def literalBitDomain_certificate (e : Nat → M) :
 FormulaCertificate e 2 (fun v=>t76 (t120 (v 1)) (v 0)) where
 formula := literalBitDomainFormula
 correct := by
  intro v
  have hv : ![v 0,v 1]=v := by
   funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  rw [←hv]
  exact (literalBitDomainFormula_eval e (v 0) (v 1)).symm
def literalBitDomainSize_certificate (e : Nat → M) :
 FunctionGraphCertificate e 1 (fun v=>t125 (t76 (t120 (v 0)))) :=
 literalFamilySize_certificate (P:=fun k s=>t76 (t120 s) k) (literalBitDomain_certificate e)
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2358 (from ProofSources/ModelReplay2358.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2351 lreceqd
theorem p2351 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (a4 : (M → Prop)) (a5 : M) (a6 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) (h2 : (t0 (a0) (t10 (M := M) (a5) (a6)))) : (t0 (a0) (t10 (M := M) (t142 (a1) (a3) (a5)) (t142 (a2) (a4) (a6)))) := by
  let e0 (u0 : M) : (M → Prop) := (t120 u0)
  let e1 (u0 : M) : (M → Prop) := (t76 (M := M) (e0 u0))
  let e2 (u0 : M) : M := (t125 (e1 u0))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 ((show M from (t28 (M := M)))))
  let e6 (u0 : M) : M := (t46 (M := M) u0 ((show M from (t30 (M := M)))))
  let e7 (u0 : M) : M := (t64 (M := M) (e6 u0))
  let e8 (u0 : M) : M := (t65 (M := M) (e6 u0))
  let e9 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) (e8 u1))
  let e10 (u0 : M) (u1 : M) : M := (t63 (M := M) (e8 u1) (e9 u0 u1))
  let e11 (u0 : M) (u1 : M) : M := (t63 (M := M) (e7 u1) (e10 u0 u1))
  let e12 (u0 : M) (u1 : M) : M := (t84 (M := M) (a3) (e11 u0 u1))
  let e13 (u0 : M) (u1 : M) : M := (t84 (M := M) (a4) (e11 u0 u1))
  let e14 (u0 : M) (u1 : M) : M := (t50 (M := M) (e4 u1) (a1) (e12 u0 u1))
  let e15 (u0 : M) (u1 : M) : M := (t50 (M := M) (e4 u1) (a2) (e13 u0 u1))
  let e16 (u0 : M) : M := (t43 (M := M) (e2 u0) (fun x0_1 : M => (e14 u0 x0_1)))
  let e17 (u0 : M) : M := (t43 (M := M) (e2 u0) (fun x0_1 : M => (e15 u0 x0_1)))
  let e23  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t142 (a1) (a3) (a5)))) ((show M from (t142 (a2) (a4) (a6))))))))
  have v0 := fun z0 : M => p354 (M := M) (a0) (e2 z0)
  have v1 := fun z0 : M => p116 (a0) (e4 z0)
  have v2 := fun z0 : M => fun z1 : M => p1477 (M := M) (a0) (a3) (a4) (e11 z0 z1) (h1)
  have v3 := fun z0 : M => fun z1 : M => p978 (M := M) (a0) (e4 z1) (e4 z1) (a1) (a2) (e12 z0 z1) (e13 z0 z1) (v1 z1) (h0) (v2 z0 z1)
  have v4 := fun z0 : M => p772 (M := M) (a0) (fun w1 : M => (e2 z0)) (fun w1 : M => (e2 z0)) (fun w1 : M => (e14 z0 w1)) (fun w1 : M => (e15 z0 w1)) ((fun w1 : M => v0 z0)) ((fun w1 : M => v3 z0 w1)) 0
  have v5 := p1436 (M := M) (a0) (fun w1 : M => (e16 w1)) (fun w1 : M => (e17 w1)) ((fun w1 : M => v4 w1))
  have v6 := p2316 (M := M) (a0) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e16 x0_0))))) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e17 x0_0))))) (a5) (a6) (v5) (h2)
  have v7 : (e23) := (show (e23) from v6)
  exact v7
-- Actual MMB 2352 lreceq
theorem p2357 (a0 : Prop) (a1 : M) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t142 (a1) (a2) (a3)) (t142 (a1) (a2) (a4)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p562 (M := M) (a0) (a2)
  have v2 := p2351 (M := M) (a0) (a1) (a1) (a2) (a2) (a3) (a4) (v0) (v1) (h0)
  exact v2
-- Actual MMB 2358 lreceq3
theorem p2358 (a0 : M) (a1 : (M → Prop)) (a2 : M) (a3 : M)  : (t0 (t10 (M := M) (a2) (a3)) (t10 (M := M) (t142 (a0) (a1) (a2)) (t142 (a0) (a1) (a3)))) := by
  let e0  : Prop := (t10 (M := M) (a2) (a3))
  have v0 := p8 (e0)
  have v1 := p2357 (M := M) (e0) (a0) (a1) (a2) (a3) (v0)
  exact v1

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralNestedRecCertificate (from ProofSources/ModelLiteralNestedRecCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalNestedStepFormula (dom app : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (dom ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.fvar 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (predecessorGraph ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((descriptionGraph literalBitApplicationPredicate) ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 8) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (app ⇜ ((Semiterm.bvar 7) :> ((Semiterm.bvar 0) :> (![]))))))))))))))))))))
noncomputable def literalNestedStep_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t43 (t125 (t76 (t120 (v 0)))) (fun n=>t50 (t10 n t28) (e 0)
  (t84 A (t63 (t64 (t46 n t30)) (t63 (t65 (t46 n t30)) (t84 (t120 (v 0)) (t65 (t46 n t30)))))))) := by
 let dom := literalBitDomainSize_certificate e
 let app := literalApply_certificate a
 refine ⟨literalNestedStepFormula dom.formula app.formula,?_⟩
 intro v y
 have hd (n s:M) : dom.formula.Eval ![n,s] e ↔ n=t125 (t76 (t120 s)) := dom.correct ![s] n
 have ha (y p:M) : app.formula.Eval ![y,p] e ↔ y=t84 A p := app.correct ![p] y
 have hp (m n:M) : predecessorGraph.val.Evalb ![m,n] ↔ m=t46 n 1 := by
  rw [literalSubOne_modelPredecessor]; exact predecessorGraph_value m n
 have hl (x k:M) : unpairLeftGraph.val.Evalb ![x,k] ↔ x=t64 k := by
  rw [literalFst_modelUnpairLeft]; exact graphValue_spec unpairLeftGraph unpairLeftGraph_total x ![k]
 have hr (x k:M) : unpairRightGraph.val.Evalb ![x,k] ↔ x=t65 k := by
  rw [literalSnd_modelUnpairRight]; exact graphValue_spec unpairRightGraph unpairRightGraph_total x ![k]
 have hb (y n s:M) : (descriptionGraph literalBitApplicationPredicate).Eval ![y,n,s] e ↔ y=t84 (t120 s) n :=
  (literalBitApplication_certificate e).correct ![n,s] y
 simp [literalNestedStepFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,hd,ha,hp,hl,hr,hb,literalPairGraph_eval,exists_eq_left]
 classical
 simp [literalSubstitute_value,t10,t28,t30,t29,literalConditional_value]
 split_ifs <;> simp_all
noncomputable def literalNestedRec_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t142 (e 0) A (v 0)) :=
 literalCourseRec_certificate (literalGraph_certificate (literalNestedStep_certificate a))
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2359 (from ProofSources/ModelReplay2359.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2359 lrecval
theorem p2359 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t10 (M := M) (t142 (a2) (a0) (a1)) (t50 (M := M) (t10 (M := M) (a1) (t28 (M := M))) (a2) (t84 (M := M) (a0) (t63 (M := M) (t64 (M := M) (t46 (M := M) (a1) (t30 (M := M)))) (t63 (M := M) (t65 (M := M) (t46 (M := M) (a1) (t30 (M := M)))) (t142 (a2) (a0) (t65 (M := M) (t46 (M := M) (a1) (t30 (M := M)))))))))) := by
  let e0  : M := (t142 (a2) (a0) (a1))
  let e1 (u0 : M) : (M → Prop) := (t120 u0)
  let e2 (u0 : M) : (M → Prop) := (t76 (M := M) (e1 u0))
  let e3 (u0 : M) : M := (t125 (e2 u0))
  let e4  : M := (t28 (M := M))
  let e5 (u0 : M) : Prop := (t10 (M := M) u0 (e4))
  let e6  : M := (t30 (M := M))
  let e7 (u0 : M) : M := (t46 (M := M) u0 (e6))
  let e8 (u0 : M) : M := (t64 (M := M) (e7 u0))
  let e9 (u0 : M) : M := (t65 (M := M) (e7 u0))
  let e10 (u0 : M) (u1 : M) : M := (t84 (M := M) (e1 u0) (e9 u1))
  let e11 (u0 : M) (u1 : M) : M := (t63 (M := M) (e9 u1) (e10 u0 u1))
  let e12 (u0 : M) (u1 : M) : M := (t63 (M := M) (e8 u1) (e11 u0 u1))
  let e13 (u0 : M) (u1 : M) : M := (t84 (M := M) (a0) (e12 u0 u1))
  let e14 (u0 : M) (u1 : M) : M := (t50 (M := M) (e5 u1) (a2) (e13 u0 u1))
  let e15 (u0 : M) : M := (t43 (M := M) (e3 u0) (fun x0_1 : M => (e14 u0 x0_1)))
  let e16  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e15 x0_0)))
  let e18 (u0 : M) : M := (t142 (a2) (a0) u0)
  let e19  : M := (t135 ((show M from (t124 (a1)))) (fun x0_0 : M => (e18 x0_0)))
  let e20  : M := (t84 (M := M) (e16) (e19))
  let e21  : Prop := (t10 (M := M) (a1) (e4))
  let e22  : M := (t46 (M := M) (a1) (e6))
  let e23  : M := (t64 (M := M) (e22))
  let e24  : M := (t65 (M := M) (e22))
  let e25  : M := (t142 (a2) (a0) (e24))
  let e26  : M := (t63 (M := M) (e24) (e25))
  let e27  : M := (t63 (M := M) (e23) (e26))
  let e28  : M := (t84 (M := M) (a0) (e27))
  let e29  : M := (t50 (M := M) (e21) (a2) (e28))
  let e30  : Prop := (t10 (M := M) (e0) (e20))
  let e34 (u0 : M) : Prop := (t10 (M := M) u0 (e19))
  let e35 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e3 u0))
  let e36 (u0 : M) : Prop := (t10 (M := M) (e3 u0) (a1))
  let e37 (u0 : M) (u1 : M) : Prop := (t2 (e34 u0) (e35 u0 u1))
  let e38  : Prop := (t1 (e21))
  let e39 (u0 : M) : Prop := (t10 (M := M) (e8 u0) (e23))
  let e40 (u0 : M) : Prop := (t10 (M := M) (e9 u0) (e24))
  let e41 (u0 : M) (u1 : M) : Prop := (t2 (e37 u0 u1) (e38))
  let e42  : M := (t131 (e23) (e24))
  let e43  : Prop := (t10 (M := M) (e42) (a1))
  let e44  : Prop := (t0 (e38) (e43))
  let e46  : Prop := (t48 (M := M) (e24) (a1))
  let e47 (u0 : M) : M := (t84 (M := M) (e1 u0) (e24))
  let e48  : M := (t43 (M := M) (e24) (fun x0_1 : M => (e18 x0_1)))
  let e49 (u0 : M) : Prop := (t10 (M := M) (e47 u0) (e48))
  let e50 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e13 u0 u1) (e28))
  let e51 (u0 : M) (u1 : M) : M := (t50 (M := M) (e21) (a2) (e13 u0 u1))
  let e52 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e51 u0 u1) (e29))
  let ee : Nat → M := fun i => Nat.casesOn i a2 e
  let stepCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v=>e16 (v 0)) :=
    literalGraph_certificate (literalNestedStep_certificate (predicate.prependParameter a2))
  let recCertificate : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v=>e18 (v 0)) :=
    literalNestedRec_certificate (predicate.prependParameter a2)
  have v0 := p342 (M := M) (e0) (e20) (e29)
  have v1 := p2328 (M := M) ee (e16) (a1) stepCertificate
  have v2 : (e30) := (show (e30) from v1)
  have v3 := ((v0) (v2))
  have v4 := fun z0 : M => fun z1 : M => p54 (e34 z0) (e35 z0 z1)
  have v5 := fun z0 : M => p2326 (M := M) ee z0 (a1) (fun w2 : M => (e18 w2)) recCertificate
  have v6 := fun z0 : M => fun z1 : M => p62 (e34 z0) (e35 z0 z1) (e36 z0) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p357 (M := M) (e37 z0 z1) z1 (e3 z0) (a1) (v4 z0 z1) (v6 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p348 (M := M) (e37 z0 z1) z1 (a1) (e4) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p980 (M := M) (e37 z0 z1) (e5 z1) (e21) (a2) (e13 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p990 (M := M) (a2) (e13 z0 z1) (e28) (e21)
  have v11 := fun z0 : M => fun z1 : M => p839 (M := M) (e37 z0 z1) z1 (a1) (e6) (v7 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p1266 (M := M) (e37 z0 z1) (e7 z1) (e22) (v11 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p62 (e37 z0 z1) (e38) (e39 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p1268 (M := M) (e37 z0 z1) (e7 z1) (e22) (v11 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p62 (e37 z0 z1) (e38) (e40 z1) (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p1479 (M := M) (e41 z0 z1) (e1 z0) (e9 z1) (e24) (v15 z0 z1)
  have v17 := fun z0 : M => p2358 (M := M) (a2) (a0) z0 (e24)
  have v18 := p782 (M := M) (e24) (fun w0 : M => (e18 w0)) (e25) ((fun w0 : M => v17 w0))
  have v19 := fun z0 : M => p2327 (M := M) ee z0 (a1) (fun w2 : M => (e18 w2)) (fun w2 : M => (e24)) recCertificate 0
  have v20 := fun z0 : M => fun z1 : M => p64 (e34 z0) (e35 z0 z1) (e38)
  have v21 := p2193 (M := M) (e23) (e24)
  have v22 := p2194 (M := M) (a1)
  have v23 : (e44) := (show (e44) from v22)
  have v24 := fun z0 : M => fun z1 : M => p63 (e37 z0 z1) (e38) (e43) (v23)
  have v25 := fun z0 : M => fun z1 : M => p890 (M := M) (e41 z0 z1) (e24) (e42) (a1) (v24 z0 z1)
  have v26 := fun z0 : M => fun z1 : M => p121 (e41 z0 z1) ((show Prop from (t48 (M := M) (e24) (e42)))) (e46) (v21) (v25 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p15 (e41 z0 z1) (e34 z0) (e46) (e49 z0) (v19 z0) (v20 z0 z1) (v26 z0 z1)
  have v28 := fun z0 : M => fun z1 : M => p362 (M := M) (e41 z0 z1) (e47 z0) (e48) (e25) (v18) (v27 z0 z1)
  have v29 := fun z0 : M => fun z1 : M => p357 (M := M) (e41 z0 z1) (e10 z0 z1) (e47 z0) (e25) (v16 z0 z1) (v28 z0 z1)
  have v30 := fun z0 : M => fun z1 : M => p1243 (M := M) (e41 z0 z1) (e9 z1) (e24) (e10 z0 z1) (e25) (v15 z0 z1) (v29 z0 z1)
  have v31 := fun z0 : M => fun z1 : M => p1243 (M := M) (e41 z0 z1) (e8 z1) (e23) (e11 z0 z1) (e26) (v13 z0 z1) (v30 z0 z1)
  have v32 := fun z0 : M => fun z1 : M => p1479 (M := M) (e41 z0 z1) (a0) (e12 z0 z1) (e27) (v31 z0 z1)
  have v33 := fun z0 : M => fun z1 : M => p87 (e37 z0 z1) (e38) (e50 z0 z1) (e52 z0 z1) (v10 z0 z1) (v32 z0 z1)
  have v34 := fun z0 : M => fun z1 : M => p357 (M := M) (e37 z0 z1) (e14 z0 z1) (e51 z0 z1) (e29) (v9 z0 z1) (v33 z0 z1)
  have v35 := fun z0 : M => p783 (M := M) (e34 z0) (e3 z0) (fun w1 : M => (e14 z0 w1)) (e29) ((fun w1 : M => v34 z0 w1))
  have v36 := p1494 (M := M) (e19) (e29) (fun w2 : M => (e15 w2)) ((fun w2 : M => v35 w2))
  have v37 := ((v3) (v36))
  exact v37

end ZF209.MM0ModelReplay
end


