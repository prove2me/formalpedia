-- Prove2me | Definitions.hex_d3.hex_14.Def_ZF209Chunk31_g2u
-- name    : ZF209Chunk31_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:56:26.139658+00:00
-- url     : https://prove2.me/theorems/d314410f-1ccf-56c4-86a7-5e8877301a32
-- title:
--   ZF209Chunk31_g2u
-- statement:
--   ZF209Chunk31_g2u is a chunk in the ZF209 development, the 31_g2 successor importing only the published Def_ZF209Chunk30_g2u module. It develops ModelLiteralRecnStepCertificate, ModelReplay units, and literal recursion certificates.

module

public import Definitions.hex_5d.hex_48.Def_ZF209Chunk30_g2u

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
/-! unit: ModelLiteralRecnStepCertificate (from ProofSources/ModelLiteralRecnStepCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalRecnStep_certificate {e : Nat → M} {A : M → Prop}
 (p : FormulaCertificate e 1 (fun v => A (v 0))) :
 FormulaCertificate e 1 (fun v => t82 (fun x => t63 (t29 (t64 x)) (t84 A x)) (v 0)) := by
 let succGraph : FunctionGraphCertificate e 1 (fun v => v 0+1) := {
   formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])
   correct := by intro v y; rfl
 }
 let fstSucc := succGraph.compose (F := fun x : M => x+1) (G := fun x => t64 x) (literalFst_certificate e)
 exact literalGraph_certificate (F := fun x => t63 (t29 (t64 x)) (t84 A x))
  (literalPairFunctions_certificate (F := fun x => t29 (t64 x)) (G := fun x => t84 A x) fstSucc (literalApply_certificate p))
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1915 (from ProofSources/ModelReplay1915.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1915 recnauxS2
theorem p1915 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t10 (M := M) (t111 (M := M) (a2) (a0) (t29 (M := M) (a1))) (t63 (M := M) (t29 (M := M) (t64 (M := M) (t111 (M := M) (a2) (a0) (a1)))) (t84 (M := M) (a0) (t111 (M := M) (a2) (a0) (a1))))) := by
  let e1  : M := (t111 (M := M) (a2) (a0) ((show M from (t29 (M := M) (a1)))))
  let e2 (u0 : M) : M := (t64 (M := M) u0)
  let e3 (u0 : M) : M := (t29 (M := M) (e2 u0))
  let e4 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e5 (u0 : M) : M := (t63 (M := M) (e3 u0) (e4 u0))
  let e6  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e8  : M := (t63 (M := M) ((show M from (t28 (M := M)))) (a2))
  let e10  : M := (t84 (M := M) (e6) ((show M from (t110 (M := M) (e8) (e6) (a1)))))
  let e11  : M := (t111 (M := M) (a2) (a0) (a1))
  let e12  : M := (t64 (M := M) (e11))
  let e13  : M := (t29 (M := M) (e12))
  let e14  : M := (t84 (M := M) (a0) (e11))
  let e15  : M := (t63 (M := M) (e13) (e14))
  let e16  : Prop := (t10 (M := M) (e1) (e10))
  let e17  : Prop := (t10 (M := M) (e10) (e15))
  let e20 (u0 : M) : Prop := (t10 (M := M) u0 (e11))
  have v0 := p342 (M := M) (e1) (e10) (e15)
  have v1 := p1905 (M := M) e (e8) (e6) (a1) (literalRecnStep_certificate predicate)
  have v2 : (e16) := (show (e16) from v1)
  have v3 := ((v0) (v2))
  have v4 := fun z0 : M => p1267 (M := M) z0 (e11)
  have v5 := fun z0 : M => p740 (M := M) (e20 z0) (e2 z0) (e12) (v4 z0)
  have v6 := fun z0 : M => p1480 (M := M) (a0) z0 (e11)
  have v7 := fun z0 : M => p1243 (M := M) (e20 z0) (e3 z0) (e13) (e4 z0) (e14) (v5 z0) (v6 z0)
  have v8 := p1494 (M := M) (e11) (e15) (fun w2 : M => (e5 w2)) ((fun w2 : M => v7 w2))
  have v9 : (e17) := (show (e17) from v8)
  have v10 := ((v3) (v9))
  exact v10

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1916 (from ProofSources/ModelReplay1916.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1916 recnauxfst
theorem p1916 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t10 (M := M) (t64 (M := M) (t111 (M := M) (a2) (a0) (a1))) (a1)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : M := (t111 (M := M) (a2) (a0) u0)
  let e2  : M := (t111 (M := M) (a2) (a0) (a1))
  let e3 (u0 : M) : M := (t64 (M := M) (e1 u0))
  let e4  : M := (t64 (M := M) (e2))
  let e5  : M := (t28 (M := M))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (e5))
  let e7  : M := (t111 (M := M) (a2) (a0) (e5))
  let e8  : M := (t64 (M := M) (e7))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e10 (u0 : M) : M := (t111 (M := M) (a2) (a0) u0)
  let e11 (u0 : M) : M := (t64 (M := M) (e10 u0))
  let e12 (u0 : M) : M := (t29 (M := M) u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e12 u1))
  let e14 (u0 : M) : M := (t111 (M := M) (a2) (a0) (e12 u0))
  let e15 (u0 : M) : M := (t64 (M := M) (e14 u0))
  let e16  : M := (t63 (M := M) (e5) (a2))
  let e23 (u0 : M) : M := (t29 (M := M) (e11 u0))
  let e24 (u0 : M) : M := (t84 (M := M) (a0) (e10 u0))
  let e25 (u0 : M) : M := (t63 (M := M) (e23 u0) (e24 u0))
  let e26 (u0 : M) : M := (t64 (M := M) (e25 u0))
  let e27 (u0 : M) : Prop := (t10 (M := M) (e14 u0) (e25 u0))
  let e28 (u0 : M) : Prop := (t10 (M := M) (e15 u0) (e26 u0))
  let e29 (u0 : M) : Prop := (t10 (M := M) (e26 u0) (e23 u0))
  let e30 (u0 : M) : Prop := (t10 (M := M) (e15 u0) (e23 u0))
  let e31 (u0 : M) : Prop := (t0 (e29 u0) (e30 u0))
  let e32 (u0 : M) : Prop := (t10 (M := M) (e11 u0) u0)
  let e33 (u0 : M) : Prop := (t10 (M := M) (e3 u0) u0)
  let e35 (u0 : M) : Prop := (t10 (M := M) (e15 u0) (e12 u0))
  let init : M := t63 (M := M) (t28 (M := M)) a2
  let ee : Nat → M := fun i => Nat.casesOn i init e
  let recGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => t111 (M := M) a2 a0 (v 0)) :=
    literalRecursion_certificate (literalRecnStep_certificate (predicate.prependParameter init))
  let idGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => v 0) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)])
    correct := by intro v y; rfl
  }
  let stepCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e33 (v 0)) :=
    ((literalFst_certificate ee).compose (G := fun x => t111 (M := M) a2 a0 x) recGraph).equal idGraph
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p1912 (M := M) (e0 z0) (a2) (a0) z0 (a1) (v0 z0)
  have v2 := fun z0 : M => p1266 (M := M) (e0 z0) (e1 z0) (e2) (v1 z0)
  have v3 := fun z0 : M => p350 (M := M) (e0 z0) (e3 z0) (e4) z0 (a1) (v2 z0) (v0 z0)
  have v4 := fun z0 : M => p8 (e6 z0)
  have v5 := fun z0 : M => p1912 (M := M) (e6 z0) (a2) (a0) z0 (e5) (v4 z0)
  have v6 := fun z0 : M => p1266 (M := M) (e6 z0) (e1 z0) (e7) (v5 z0)
  have v7 := fun z0 : M => p350 (M := M) (e6 z0) (e3 z0) (e8) z0 (e5) (v6 z0) (v4 z0)
  have v8 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p1912 (M := M) (e9 z0 z1) (a2) (a0) z0 z1 (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p1266 (M := M) (e9 z0 z1) (e1 z0) (e10 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p350 (M := M) (e9 z0 z1) (e3 z0) (e11 z1) z0 z1 (v10 z0 z1) (v8 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p8 (e13 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p1912 (M := M) (e13 z0 z1) (a2) (a0) z0 (e12 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p1266 (M := M) (e13 z0 z1) (e1 z0) (e14 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p350 (M := M) (e13 z0 z1) (e3 z0) (e15 z1) z0 (e12 z1) (v14 z0 z1) (v12 z0 z1)
  have v16 := p342 (M := M) (e8) ((show M from (t64 (M := M) (e16)))) (e5)
  have v17 := p1267 (M := M) (e7) (e16)
  have v18 := p1914 (M := M) (a0) (a2)
  have v19 := ((v17) (v18))
  have v20 := ((v16) (v19))
  have v21 := p1277 (M := M) (e5) (a2)
  have v22 := ((v20) (v21))
  have v23 := fun z0 : M => p342 (M := M) (e15 z0) (e26 z0) (e23 z0)
  have v24 := fun z0 : M => p1267 (M := M) (e14 z0) (e25 z0)
  have v25 := fun z0 : M => p1915 (M := M) e (a0) z0 (a2) predicate
  have v26 := fun z0 : M => ((v24 z0) (v25 z0))
  have v27 := fun z0 : M => ((v23 z0) (v26 z0))
  have v28 := fun z0 : M => p1277 (M := M) (e23 z0) (e24 z0)
  have v29 := fun z0 : M => ((v27 z0) (v28 z0))
  have v30 := fun z0 : M => p739 (M := M) (e11 z0) z0
  have v31 := fun z0 : M => p360 (M := M) (e32 z0) (e15 z0) (e23 z0) (e12 z0) (v29 z0) (v30 z0)
  have v32 := p741 (M := M) ee (fun w1 : M => (a1)) (fun w0 : M => (e33 w0)) (fun w1 : M => ((show Prop from (t10 (M := M) (e8) (e5))))) (fun w1 : M => ((show Prop from (t10 (M := M) (e4) (a1))))) (fun w1 : M => (e32 w1)) (fun w1 : M => (e35 w1)) stepCertificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v22)) ((fun w1 : M => v31 w1)) 0
  exact v32

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1926 (from ProofSources/ModelReplay1926.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1917 recneqd
theorem p1917 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (a4 : (M → Prop)) (a5 : M) (a6 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) (h2 : (t0 (a0) (t10 (M := M) (a5) (a6)))) : (t0 (a0) (t10 (M := M) (t112 (M := M) (a1) (a3) (a5)) (t112 (M := M) (a2) (a4) (a6)))) := by
  let e5  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t112 (M := M) (a1) (a3) (a5)))) ((show M from (t112 (M := M) (a2) (a4) (a6))))))))
  have v0 := p1906 (M := M) (a0) (a1) (a2) (a3) (a4) (a5) (a6) (h0) (h1) (h2)
  have v1 := p1268 (M := M) (a0) ((show M from (t111 (M := M) (a1) (a3) (a5)))) ((show M from (t111 (M := M) (a2) (a4) (a6)))) (v0)
  have v2 : (e5) := (show (e5) from v1)
  exact v2
-- Actual MMB 1918 recneq
theorem p1925 (a0 : (M → Prop)) (a1 : M)  : (t10 (M := M) (t112 (M := M) (a1) (a0) (t28 (M := M))) (a1)) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t112 (M := M) (a1) (a0) (e0))
  let e2  : M := (t63 (M := M) (e0) (a1))
  let e3  : M := (t65 (M := M) (e2))
  let e4  : M := (t111 (M := M) (a1) (a0) (e0))
  let e5  : Prop := (t10 (M := M) (e4) (e2))
  let e7  : Prop := (t0 (e5) ((show Prop from (t10 (M := M) (e1) (e3)))))
  let e8 (u0 : M) : M := (t64 (M := M) u0)
  let e9 (u0 : M) : M := (t29 (M := M) (e8 u0))
  let e10 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e11 (u0 : M) : M := (t63 (M := M) (e9 u0) (e10 u0))
  have v0 := p342 (M := M) (e1) (e3) (a1)
  have v1 := p1269 (M := M) (e4) (e2)
  have v2 : (e7) := (show (e7) from v1)
  have v3 := p1904 (M := M) (e2) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e11 x0_0)))))
  have v4 : (e5) := (show (e5) from v3)
  have v5 := ((v2) (v4))
  have v6 := ((v0) (v5))
  have v7 := p1278 (M := M) (e0) (a1)
  have v8 := ((v6) (v7))
  exact v8
-- Actual MMB 1926 recnS
theorem p1926 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (a2 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t10 (M := M) (t112 (M := M) (a2) (a0) (t29 (M := M) (a1))) (t84 (M := M) (a0) (t63 (M := M) (a1) (t112 (M := M) (a2) (a0) (a1))))) := by
  let e0  : M := (t29 (M := M) (a1))
  let e1  : M := (t112 (M := M) (a2) (a0) (e0))
  let e2  : M := (t111 (M := M) (a2) (a0) (a1))
  let e3  : M := (t64 (M := M) (e2))
  let e4  : M := (t29 (M := M) (e3))
  let e5  : M := (t84 (M := M) (a0) (e2))
  let e6  : M := (t63 (M := M) (e4) (e5))
  let e7  : M := (t65 (M := M) (e6))
  let e9  : M := (t63 (M := M) (a1) ((show M from (t112 (M := M) (a2) (a0) (a1)))))
  let e10  : M := (t84 (M := M) (a0) (e9))
  let e11  : M := (t111 (M := M) (a2) (a0) (e0))
  let e14  : Prop := (t0 ((show Prop from (t10 (M := M) (e11) (e6)))) ((show Prop from (t10 (M := M) (e1) (e7)))))
  let e21  : M := (t65 (M := M) (e2))
  let e22  : M := (t63 (M := M) (e3) (e21))
  let e28  : Prop := (t0 ((show Prop from (t10 (M := M) (e3) (a1)))) ((show Prop from (t10 (M := M) (e22) (e9)))))
  have v0 := p342 (M := M) (e1) (e7) (e10)
  have v1 := p1269 (M := M) (e11) (e6)
  have v2 : (e14) := (show (e14) from v1)
  have v3 := p1915 (M := M) e (a0) (a1) (a2) predicate
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p342 (M := M) (e7) (e5) (e10)
  have v7 := p1278 (M := M) (e4) (e5)
  have v8 := ((v6) (v7))
  have v9 := p1480 (M := M) (a0) (e2) (e9)
  have v10 := p332 (M := M) (e2) (e22) (e9)
  have v11 := p1279 (M := M) (e2)
  have v12 := ((v10) (v11))
  have v13 := p1246 (M := M) (e3) (a1) (e21)
  have v14 : (e28) := (show (e28) from v13)
  have v15 := p1916 (M := M) e (a0) (a1) (a2) predicate
  have v16 := ((v14) (v15))
  have v17 := ((v12) (v16))
  have v18 := ((v9) (v17))
  have v19 := ((v8) (v18))
  have v20 := ((v5) (v19))
  exact v20

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1965 (from ProofSources/ModelReplay1965.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1927 ocaseeqd
theorem p1959 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t117 (M := M) (a1) (a3)) (t117 (M := M) (a2) (a4)))) := by
  let e0  : M := (t30 (M := M))
  let e1 (u0 : M) : M := (t45 (M := M) (a1) u0)
  let e2 (u0 : M) : M := (t45 (M := M) (a2) u0)
  let e8  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t117 (M := M) (a1) (a3)))) ((show M from (t117 (M := M) (a2) (a4))))))))
  have v0 := p354 (M := M) (a0) (e0)
  have v1 := fun z0 : M => p802 (M := M) (a0) (a1) (a2) z0 (h0)
  have v2 := p1436 (M := M) (a0) (fun w1 : M => (e1 w1)) (fun w1 : M => (e2 w1)) ((fun w1 : M => v1 w1))
  have v3 := p1895 (M := M) (a0) (e0) (e0) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e1 x0_0))))) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e2 x0_0))))) (a3) (a4) (v0) (v2) (h1)
  have v4 : (e8) := (show (e8) from v3)
  exact v4
-- Actual MMB 1960 poweq
theorem p1963 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t117 (M := M) (a1) (a2)) (t117 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p1959 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1964 poweq2
theorem p1964 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t117 (M := M) (a0) (a1)) (t117 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p1963 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1965 pow0
theorem p1965 (a0 : M)  : (t10 (M := M) (t117 (M := M) (a0) (t28 (M := M))) (t30 (M := M))) := by
  let e0  : M := (t30 (M := M))
  let e1 (u0 : M) : M := (t45 (M := M) (a0) u0)
  let e5  : Prop := (t10 (M := M) ((show M from (t117 (M := M) (a0) ((show M from (t28 (M := M))))))) (e0))
  have v0 := p1904 (M := M) (e0) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e1 x0_0)))))
  have v1 : (e5) := (show (e5) from v0)
  exact v1

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1969 (from ProofSources/ModelReplay1969.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1966 powS
theorem p1966 (a0 : M) (a1 : M)  : (t10 (M := M) (t117 (M := M) (a0) (t29 (M := M) (a1))) (t45 (M := M) (a0) (t117 (M := M) (a0) (a1)))) := by
  let e1  : M := (t117 (M := M) (a0) ((show M from (t29 (M := M) (a1)))))
  let e2 (u0 : M) : M := (t45 (M := M) (a0) u0)
  let e3  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4  : M := (t30 (M := M))
  let e6  : M := (t84 (M := M) (e3) ((show M from (t110 (M := M) (e4) (e3) (a1)))))
  let e7  : M := (t117 (M := M) (a0) (a1))
  let e8  : M := (t45 (M := M) (a0) (e7))
  let e9  : Prop := (t10 (M := M) (e1) (e6))
  let e10  : Prop := (t10 (M := M) (e6) (e8))
  let ee : Nat → M := fun _ => a0
  let multGraph : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun v => t45 (M := M) a0 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 1)])])
    correct := by intro v y; rfl
  }
  have v0 := p342 (M := M) (e1) (e6) (e8)
  have v1 := p1905 (M := M) ee (e4) (e3) (a1) (literalGraph_certificate (F := fun x => t45 (M := M) a0 x) multGraph)
  have v2 : (e9) := (show (e9) from v1)
  have v3 := ((v0) (v2))
  have v4 := fun z0 : M => p805 (M := M) (a0) z0 (e7)
  have v5 := p1494 (M := M) (e7) (e8) (fun w2 : M => (e2 w2)) ((fun w2 : M => v4 w2))
  have v6 : (e10) := (show (e10) from v5)
  have v7 := ((v3) (v6))
  exact v7
-- Actual MMB 1967 powS2
theorem p1967 (a0 : M) (a1 : M)  : (t10 (M := M) (t117 (M := M) (a0) (t29 (M := M) (a1))) (t45 (M := M) (t117 (M := M) (a0) (a1)) (a0))) := by
  let e1  : M := (t117 (M := M) (a0) ((show M from (t29 (M := M) (a1)))))
  let e2  : M := (t117 (M := M) (a0) (a1))
  let e3  : M := (t45 (M := M) (a0) (e2))
  let e4  : M := (t45 (M := M) (e2) (a0))
  let e6  : Prop := (t10 (M := M) (e3) (e4))
  let e7  : Prop := (t10 (M := M) (e1) (e4))
  have v0 := p342 (M := M) (e1) (e3) (e4)
  have v1 := p1966 (M := M) (a0) (a1)
  have v2 := b3 ((show Prop from (t10 (M := M) (e1) (e3)))) ((show Prop from (t0 (e6) (e7)))) (v0) (v1)
  have v3 := p827 (M := M) (a0) (e2)
  have v4 := b3 (e6) (e7) (v2) (v3)
  exact v4
-- Actual MMB 1968 pow12
theorem p1968 (a0 : M)  : (t10 (M := M) (t117 (M := M) (a0) (t30 (M := M))) (a0)) := by
  let e0  : M := (t30 (M := M))
  let e1  : M := (t117 (M := M) (a0) (e0))
  let e2  : M := (t28 (M := M))
  let e3  : M := (t117 (M := M) (a0) (e2))
  let e4  : M := (t45 (M := M) (a0) (e3))
  let e5  : Prop := (t10 (M := M) (e1) (e4))
  have v0 := p342 (M := M) (e1) (e4) (a0)
  have v1 := p1966 (M := M) (a0) (e2)
  have v2 : (e5) := (show (e5) from v1)
  have v3 := ((v0) (v2))
  have v4 := p342 (M := M) (e4) ((show M from (t45 (M := M) (a0) (e0)))) (a0)
  have v5 := p805 (M := M) (a0) (e3) (e0)
  have v6 := p1965 (M := M) (a0)
  have v7 := ((v5) (v6))
  have v8 := ((v4) (v7))
  have v9 := p828 (M := M) (a0)
  have v10 := ((v8) (v9))
  have v11 := ((v3) (v10))
  exact v11
-- Actual MMB 1969 pow22

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralRecursionBinaryCertificate (from ProofSources/ModelLiteralRecursionBinaryCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- The initial value and index are bound arguments; function parameters retain their original assignment. -/
def literalRecHistoryBinaryFormula (app : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 3 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 3) :> (![]))))) (app ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))))))
lemma literalRecHistoryBinaryFormula_eval {e : Nat → M} {A : M → Prop}
 (g : FunctionGraphCertificate e 1 (fun v=>t84 A (v 0))) (y n a0 : M) :
 (literalRecHistoryBinaryFormula g.formula).Eval ![y,n,a0] e ↔
 ∃s,t84 (t109 s) 0=a0 ∧ t84 (t109 s) n=y ∧
 ∀k,k<n → t84 (t109 s) (k+1)=t84 A (t84 (t109 s) k) := by
 have hg (z x : M) : g.formula.Eval ![z,x] e ↔ z=t84 A x := g.correct ![x] z
 simp [literalRecHistoryBinaryFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [literalPsetApplicationGraph_eval,hg,eq_comm]

/-- No recursion theorem is assumed: this is the literal unique-or-zero description graph. -/
def literalRecursionBinary_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 2 (fun v=>t110 (v 1) A (v 0)) := by
 let g := literalApply_certificate a
 let p : FormulaCertificate e 3 (fun v=>
  ∃s,t84 (t109 s) 0=v 2 ∧ t84 (t109 s) (v 1)=v 0 ∧
  ∀k,k<v 1 → t84 (t109 s) (k+1)=t84 A (t84 (t109 s) k)) := {
  formula := literalRecHistoryBinaryFormula g.formula
  correct := by
   intro v
   have hv : ![v 0,v 1,v 2]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
   rw [←hv]
   exact (literalRecHistoryBinaryFormula_eval g (v 0) (v 1) (v 2)).symm }
 let out := FunctionGraphCertificate.ofDescription p
 refine ⟨out.formula,?_⟩
 intro v y
 rw [out.correct]
 unfold t110 t40 t15
 classical
 simp [t9,t1,t8,t2,t0,t10,t28,t29,literalLt_order,and_assoc]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralExponentCertificate (from ProofSources/ModelLiteralExponentCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalExponentHistoryFormula : ArithmeticSemiformula Nat 3 :=
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.numeral 1) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPsetApplicationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 6), (Semiterm.bvar 1)])]))))))))))
lemma literalExponentHistoryFormula_eval (e : Nat → M) (y n b : M) :
 literalExponentHistoryFormula.Eval ![y,n,b] e ↔
 ∃s,t84 (t109 s) 0=1 ∧ t84 (t109 s) n=y ∧
 ∀k,k<n → t84 (t109 s) (k+1)=b*t84 (t109 s) k := by
 simp [literalExponentHistoryFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp [literalPsetApplicationGraph_eval,eq_comm]

def literalExponent_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t117 (v 1) (v 0)) := by
 let p : FormulaCertificate e 3 (fun v=>
  ∃s,t84 (t109 s) 0=1 ∧ t84 (t109 s) (v 1)=v 0 ∧
  ∀k,k<v 1 → t84 (t109 s) (k+1)=v 2*t84 (t109 s) k) := {
  formula := literalExponentHistoryFormula
  correct := by
   intro v
   have hv : ![v 0,v 1,v 2]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
   rw [←hv]
   exact (literalExponentHistoryFormula_eval e (v 0) (v 1) (v 2)).symm }
 let out := FunctionGraphCertificate.ofDescription p
 refine ⟨out.formula,?_⟩
 intro v y
 rw [out.correct]
 unfold t117 t110 t40 t15
 classical
 have happ (F : M → M) (x : M) : t84 (t82 F) x=F x := p1493 F x
 simp [t9,t1,t8,t2,t0,t10,t28,t29,t30,t45,literalLt_order,happ]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralPowerFunctionCertificate (from ProofSources/ModelLiteralPowerFunctionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalPowerFunction_certificate (e : Nat → M) (j : Nat) :
 FunctionGraphCertificate e 1 (fun v => t117 (e j) (v 0)) where
 formula := Rew.bind (L:=ℒₒᵣ) ![#0,#1,Semiterm.fvar j] Semiterm.fvar ▹ (literalExponent_certificate e).formula
 correct := by
   intro v y
   rw [Semiformula.eval_rew]
   have hm : (fun i => Semiterm.val (L:=ℒₒᵣ) (y :> v) e (![#0,#1,Semiterm.fvar j] i : ArithmeticSemiterm Nat 2)) = ![y,v 0,e j] := by
     funext i; exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.elim0 m) l) k) i
   change (literalExponent_certificate e).formula.Eval (fun i => Semiterm.val (L:=ℒₒᵣ) (y :> v) e (![#0,#1,Semiterm.fvar j] i : ArithmeticSemiterm Nat 2)) e ↔ _
   rw [hm]
   exact (literalExponent_certificate e).correct ![v 0,e j] y
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1974 (from ProofSources/ModelReplay1974.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1970 pow11
theorem p1971 (a0 : M) (a1 : M)  : (t0 (t48 (M := M) (t28 (M := M)) (a0)) (t48 (M := M) (t28 (M := M)) (t117 (M := M) (a0) (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1  : M := (t28 (M := M))
  let e2 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e3  : M := (t117 (M := M) (a0) (a1))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (e1))
  let e5  : M := (t117 (M := M) (a0) (e1))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e7 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e8 (u0 : M) : M := (t29 (M := M) u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e10 (u0 : M) : M := (t117 (M := M) (a0) (e8 u0))
  let e11  : M := (t30 (M := M))
  let e13  : Prop := (t48 (M := M) (e1) (e5))
  let e14  : Prop := (t48 (M := M) (e1) (e11))
  let e16  : Prop := (t48 (M := M) (e1) (a0))
  let e17 (u0 : M) : M := (t45 (M := M) (a0) (e7 u0))
  let e18 (u0 : M) : Prop := (t10 (M := M) (e10 u0) (e17 u0))
  let e19 (u0 : M) : Prop := (t48 (M := M) (e1) (e10 u0))
  let e20 (u0 : M) : Prop := (t48 (M := M) (e1) (e17 u0))
  let e21 (u0 : M) : Prop := (t3 (e19 u0) (e20 u0))
  let e22 (u0 : M) : Prop := (t48 (M := M) (e1) (e7 u0))
  let e23 (u0 : M) : Prop := (t2 (e16) (e22 u0))
  let e24 (u0 : M) : Prop := (t48 (M := M) (e1) (e2 u0))
  let e25  : Prop := (t48 (M := M) (e1) (e3))
  let ee : Nat → M := fun _ => a0
  let outputCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 2 (fun v => t48 (M := M) (t28 (M := M)) (v 0)) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 1), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]))
    correct := by
      intro v
      classical
      simp [t48,t47,t29,t28,t9,t1,t8,t10,t44]
  }
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e24 (v 0)) :=
    (literalPowerFunction_certificate ee 0).substitute outputCertificate
  let antecedentCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun _ => e16) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 1), (Semiterm.bvar 0)]), (Semiterm.fvar 0)]))
    correct := by
      intro v
      classical
      simp [e16,e1,t30,t31,t48,t47,t29,t28,t9,t1,t8,t10,t44,ee]
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p1963 (M := M) (e0 z0) (a0) z0 (a1) (v0 z0)
  have v2 := fun z0 : M => p890 (M := M) (e0 z0) (e1) (e2 z0) (e3) (v1 z0)
  have v3 := fun z0 : M => p8 (e4 z0)
  have v4 := fun z0 : M => p1963 (M := M) (e4 z0) (a0) z0 (e1) (v3 z0)
  have v5 := fun z0 : M => p890 (M := M) (e4 z0) (e1) (e2 z0) (e5) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p8 (e6 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p1963 (M := M) (e6 z0 z1) (a0) z0 z1 (v6 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p890 (M := M) (e6 z0 z1) (e1) (e2 z0) (e7 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p1963 (M := M) (e9 z0 z1) (a0) z0 (e8 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p890 (M := M) (e9 z0 z1) (e1) (e2 z0) (e10 z1) (v10 z0 z1)
  have v12 := p891 (M := M) (e1) (e5) (e11)
  have v13 := p1965 (M := M) (a0)
  have v14 := ((v12) (v13))
  have v15 := p918 (M := M)
  have v16 := p118 (e14) (e13) (v14) (v15)
  have v17 := p4 (e16) (e13) (v16)
  have v18 := fun z0 : M => p891 (M := M) (e1) (e10 z0) (e17 z0)
  have v19 := fun z0 : M => p1966 (M := M) (a0) z0
  have v20 := fun z0 : M => ((v18 z0) (v19 z0))
  have v21 := fun z0 : M => p960 (M := M) (a0) (e7 z0)
  have v22 := fun z0 : M => p109 (e20 z0) (e23 z0) (v21 z0)
  have v23 := fun z0 : M => p154 (e23 z0) (e20 z0) (e19 z0) (v20 z0) (v22 z0)
  have v24 := p742 (M := M) ee (e16) (fun w2 : M => (a1)) (fun w1 : M => (e24 w1)) (fun w2 : M => (e13)) (fun w2 : M => (e25)) (fun w2 : M => (e22 w2)) (fun w2 : M => (e19 w2)) antecedentCertificate inductionCertificate ((fun w1 : M => (fun w2 : M => v2 w1))) ((fun w1 : M => (fun w2 : M => v5 w1))) ((fun w1 : M => (fun w2 : M => v8 w1 w2))) ((fun w1 : M => (fun w2 : M => v11 w1 w2))) ((fun w2 : M => v17)) ((fun w2 : M => v23 w2)) 0
  exact v24
-- Actual MMB 1972 powne0
theorem p1972 (a0 : M) (a1 : M)  : (t0 (t13 (M := M) (a0) (t28 (M := M))) (t13 (M := M) (t117 (M := M) (a0) (a1)) (t28 (M := M)))) := by
  let e0  : M := (t117 (M := M) (a0) (a1))
  let e1  : M := (t28 (M := M))
  let e2  : Prop := (t48 (M := M) (e1) (a0))
  let e4  : Prop := (t13 (M := M) (e0) (e1))
  have v0 := p903 (M := M) (a0)
  have v1 := p903 (M := M) (e0)
  have v2 := p1971 (M := M) (a0) (a1)
  have v3 := p153 (e2) ((show Prop from (t48 (M := M) (e1) (e0)))) (e4) (v1) (v2)
  have v4 := p156 ((show Prop from (t13 (M := M) (a0) (e1)))) (e2) (e4) (v0) (v3)
  exact v4
-- Actual MMB 1973 pow2ne0
theorem p1973 (a0 : M)  : (t13 (M := M) (t117 (M := M) (t31 (M := M)) (a0)) (t28 (M := M))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t28 (M := M))
  have v0 := p1972 (M := M) (e0) (a0)
  have v1 := p738 (M := M)
  have v2 := b3 ((show Prop from (t13 (M := M) (e0) (e1)))) ((show Prop from (t13 (M := M) ((show M from (t117 (M := M) (e0) (a0)))) (e1)))) (v0) (v1)
  exact v2
-- Actual MMB 1974 powltid2
theorem p1974 (a0 : M) (a1 : M)  : (t0 (t48 (M := M) (t30 (M := M)) (a0)) (t48 (M := M) (a1) (t117 (M := M) (a0) (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e2  : M := (t117 (M := M) (a0) (a1))
  let e3  : M := (t28 (M := M))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (e3))
  let e5  : M := (t117 (M := M) (a0) (e3))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e7 (u0 : M) : M := (t117 (M := M) (a0) u0)
  let e8 (u0 : M) : M := (t29 (M := M) u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e10 (u0 : M) : M := (t117 (M := M) (a0) (e8 u0))
  let e11  : M := (t30 (M := M))
  let e13  : Prop := (t48 (M := M) (e3) (e5))
  let e14  : Prop := (t48 (M := M) (e3) (e11))
  let e16  : Prop := (t48 (M := M) (e11) (a0))
  let e17 (u0 : M) : Prop := (t48 (M := M) u0 (e7 u0))
  let e18 (u0 : M) : Prop := (t2 (e16) (e17 u0))
  let e19 (u0 : M) : Prop := (t47 (M := M) (e8 u0) (e7 u0))
  let e20 (u0 : M) : Prop := (t0 (e18 u0) (e19 u0))
  let e21 (u0 : M) : M := (t45 (M := M) (e11) (e7 u0))
  let e22 (u0 : M) : M := (t45 (M := M) (a0) (e7 u0))
  let e23 (u0 : M) : Prop := (t10 (M := M) (e21 u0) (e7 u0))
  let e24 (u0 : M) : Prop := (t10 (M := M) (e22 u0) (e10 u0))
  let e25 (u0 : M) : Prop := (t48 (M := M) (e21 u0) (e22 u0))
  let e26 (u0 : M) : Prop := (t48 (M := M) (e7 u0) (e10 u0))
  let e27 (u0 : M) : Prop := (t3 (e25 u0) (e26 u0))
  let e28 (u0 : M) : Prop := (t0 (e24 u0) (e27 u0))
  let e29 (u0 : M) : Prop := (t10 (M := M) (e10 u0) (e22 u0))
  let e30  : Prop := (t48 (M := M) (e3) (a0))
  let e32 (u0 : M) : Prop := (t48 (M := M) (e3) (e7 u0))
  let e33 (u0 : M) : Prop := (t3 (e16) (e25 u0))
  let e34 (u0 : M) : Prop := (t48 (M := M) u0 (e1 u0))
  let e35  : Prop := (t48 (M := M) (a1) (e2))
  let e36 (u0 : M) : Prop := (t48 (M := M) (e8 u0) (e10 u0))
  let ee : Nat → M := fun _ => a0
  let outputCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 2 (fun v => t48 (M := M) (v 1) (v 0)) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]))
    correct := by
      intro v
      classical
      simp [t48,t47,t29,t28,t9,t1,t8,t10,t44]
  }
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e34 (v 0)) :=
    (literalPowerFunction_certificate ee 0).substitute outputCertificate
  let antecedentCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun _ => e16) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 1), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.fvar 0)]))
    correct := by
      intro v
      classical
      simp [e16,e11,e3,t30,t31,t48,t47,t29,t28,t9,t1,t8,t10,t44,ee]
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p1963 (M := M) (e0 z0) (a0) z0 (a1) (v0 z0)
  have v2 := fun z0 : M => p886 (M := M) (e0 z0) z0 (a1) (e1 z0) (e2) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p8 (e4 z0)
  have v4 := fun z0 : M => p1963 (M := M) (e4 z0) (a0) z0 (e3) (v3 z0)
  have v5 := fun z0 : M => p886 (M := M) (e4 z0) z0 (e3) (e1 z0) (e5) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p8 (e6 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p1963 (M := M) (e6 z0 z1) (a0) z0 z1 (v6 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p886 (M := M) (e6 z0 z1) z0 z1 (e1 z0) (e7 z1) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p1963 (M := M) (e9 z0 z1) (a0) z0 (e8 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p886 (M := M) (e9 z0 z1) z0 (e8 z1) (e1 z0) (e10 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := p891 (M := M) (e3) (e5) (e11)
  have v13 := p1965 (M := M) (a0)
  have v14 := ((v12) (v13))
  have v15 := p918 (M := M)
  have v16 := p118 (e14) (e13) (v14) (v15)
  have v17 := p4 (e16) (e13) (v16)
  have v18 := fun z0 : M => p54 (e16) (e17 z0)
  have v19 : (∀ z0 : M, (e20 z0)) := (show (∀ z0 : M, (e20 z0)) from v18)
  have v20 := fun z0 : M => p887 (M := M) (e21 z0) (e7 z0) (e22 z0) (e10 z0)
  have v21 := fun z0 : M => p829 (M := M) (e7 z0)
  have v22 := fun z0 : M => ((v20 z0) (v21 z0))
  have v23 := fun z0 : M => p341 (M := M) (e10 z0) (e22 z0)
  have v24 := fun z0 : M => p1966 (M := M) (a0) z0
  have v25 := fun z0 : M => ((v23 z0) (v24 z0))
  have v26 := fun z0 : M => ((v22 z0) (v25 z0))
  have v27 := fun z0 : M => p953 (M := M) (e11) (a0) (e7 z0)
  have v28 := fun z0 : M => p1971 (M := M) (a0) z0
  have v29 := p899 (M := M) (e3) (e11) (a0)
  have v30 := ((v29) (v15))
  have v31 := fun z0 : M => p62 (e16) (e17 z0) (e30) (v30)
  have v32 := fun z0 : M => p10 (e18 z0) (e30) (e32 z0) (v28 z0) (v31 z0)
  have v33 := fun z0 : M => p10 (e18 z0) (e32 z0) (e33 z0) (v27 z0) (v32 z0)
  have v34 := fun z0 : M => p53 (e16) (e17 z0)
  have v35 := fun z0 : M => p119 (e18 z0) (e16) (e25 z0) (v33 z0) (v34 z0)
  have v36 := fun z0 : M => p153 (e18 z0) (e25 z0) (e26 z0) (v26 z0) (v35 z0)
  have v37 := fun z0 : M => p898 (M := M) (e18 z0) (e8 z0) (e7 z0) (e10 z0) (v19 z0) (v36 z0)
  have v38 := p742 (M := M) ee (e16) (fun w2 : M => (a1)) (fun w1 : M => (e34 w1)) (fun w2 : M => (e13)) (fun w2 : M => (e35)) (fun w2 : M => (e17 w2)) (fun w2 : M => (e36 w2)) antecedentCertificate inductionCertificate ((fun w1 : M => (fun w2 : M => v2 w1))) ((fun w1 : M => (fun w2 : M => v5 w1))) ((fun w1 : M => (fun w2 : M => v8 w1 w2))) ((fun w1 : M => (fun w2 : M => v11 w1 w2))) ((fun w2 : M => v17)) ((fun w2 : M => v37 w2)) 0
  exact v38

end ZF209.MM0ModelReplay
end


