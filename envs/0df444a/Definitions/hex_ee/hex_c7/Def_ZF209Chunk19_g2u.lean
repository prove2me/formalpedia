-- Prove2me | Definitions.hex_ee.hex_c7.Def_ZF209Chunk19_g2u
-- name    : ZF209Chunk19_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:14:48.189932+00:00
-- url     : https://prove2.me/theorems/eec7f340-840f-58c0-855f-d963e49367c7
-- title:
--   ZF209Chunk19_g2u
-- statement:
--   ZF209Chunk19_g2u is a chunk in the ZF209 development, following the published ZF209Chunk18_g2u chunk. It continues the ZF209 argument, importing only that published predecessor chunk.

module

public import Definitions.hex_52.hex_48.Def_ZF209Chunk18_g2u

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
/-! unit: ModelPsetFunctionEqualityCertificate (from ProofSources/ModelPsetFunctionEqualityCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def literalPsetAt_certificate (e : Nat → M) (j : Nat) :
 FormulaCertificate e 1 (fun v => t109 (e j) (v 0)) := by
 simpa only [Nat.zero_add] using
  (literalPsetMembership_certificate (fun i => e (i+j))).reindexParameters e (fun i => i+j) (fun _ => rfl)

noncomputable def literalPsetFunctionEquality_certificate (e : Nat → M) (i j : Nat) :
 FormulaCertificate e 1 (fun v => t84 (t109 (e i)) (v 0)=t84 (t109 (e j)) (v 0)) :=
 (literalApply_certificate (literalPsetAt_certificate e i)).equal
  (literalApply_certificate (literalPsetAt_certificate e j))
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1903 (from ProofSources/ModelReplay1903.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1903 reclem
theorem p1903 (a0 : Prop) (a1 : (M → Prop)) (a2 : M) (a3 : M) (a4 : M) (a5 : M) (h0 : (t0 (a0) (t10 (M := M) (t84 (M := M) (t109 (M := M) (a2)) (t28 (M := M))) (a5)))) (h1 : (t0 (a0) (t10 (M := M) (t84 (M := M) (t109 (M := M) (a2)) (a3)) (a4)))) (h2 : (t0 (a0) (t8 (M := M) (fun x1_0 : M => (t0 (t48 (M := M) x1_0 (a3)) (t10 (M := M) (t84 (M := M) (t109 (M := M) (a2)) (t29 (M := M) x1_0)) (t84 (M := M) (a1) (t84 (M := M) (t109 (M := M) (a2)) x1_0)))))))) : (t0 (a0) (t10 (M := M) (t110 (M := M) (a5) (a1) (a3)) (a4))) := by
  let e0 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e1  : M := (t28 (M := M))
  let e2 (u0 : M) : M := (t84 (M := M) (e0 u0) (e1))
  let e3 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a5))
  let e4 (u0 : M) : M := (t84 (M := M) (e0 u0) (a3))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e4 u0) u1)
  let e6 (u0 : M) : Prop := (t48 (M := M) u0 (a3))
  let e7 (u0 : M) : M := (t29 (M := M) u0)
  let e8 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) (e7 u1))
  let e9 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) u1)
  let e10 (u0 : M) (u1 : M) : M := (t84 (M := M) (a1) (e9 u0 u1))
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e8 u0 u1) (e10 u0 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e6 u1) (e11 u0 u1))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e14 (u0 : M) (u1 : M) : Prop := (t2 (e3 u0) (e5 u0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t2 (e14 u0 u1) (e13 u0))
  let e16 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e17  : (M → Prop) := (t109 (M := M) (a2))
  let e18 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) u1)
  let e19 (u0 : M) : M := (t84 (M := M) (e17) u0)
  let e20  : M := (t84 (M := M) (e17) (a3))
  let e21 (u0 : M) : Prop := (t10 (M := M) u0 (e1))
  let e22  : M := (t84 (M := M) (e17) (e1))
  let e23 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e24 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) u1)
  let e25 (u0 : M) : M := (t84 (M := M) (e17) u0)
  let e26 (u0 : M) : M := (t29 (M := M) u0)
  let e27 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e26 u1))
  let e28 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) (e26 u1))
  let e29 (u0 : M) : M := (t84 (M := M) (e17) (e26 u0))
  let e30  : Prop := (t10 (M := M) (e22) (a5))
  let e31 (u0 : M) (u1 : M) : Prop := (t2 (a0) (e15 u0 u1))
  let e32 (u0 : M) : Prop := (t48 (M := M) u0 (a3))
  let e33 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e24 u0 u1) (e25 u1))
  let e34 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e35 (u0 : M) (u1 : M) : M := (t84 (M := M) (a1) (e24 u0 u1))
  let e36 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e28 u0 u1) (e35 u0 u1))
  let e37 (u0 : M) (u1 : M) : Prop := (t0 (e32 u1) (e36 u0 u1))
  let e38 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e31 u0 u1) (e32 u2))
  let e39 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e38 u0 u1 u2) (e33 u0 u2))
  let e40 (u0 : M) : M := (t84 (M := M) (a1) (e25 u0))
  let e41 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e35 u0 u1) (e40 u1))
  let e42 (u0 : M) : M := (t84 (M := M) (e17) u0)
  let e43 (u0 : M) : M := (t84 (M := M) (e17) (e7 u0))
  let e44 (u0 : M) : M := (t84 (M := M) (a1) (e42 u0))
  let e45 (u0 : M) : Prop := (t10 (M := M) (e43 u0) (e44 u0))
  let e46 (u0 : M) : Prop := (t10 (M := M) (e29 u0) (e40 u0))
  let e47 (u0 : M) : Prop := (t0 (e6 u0) (e45 u0))
  let e48 (u0 : M) : Prop := (t0 (e32 u0) (e46 u0))
  let e49  : Prop := (t8 (M := M) (fun x0_0 : M => (e47 x0_0)))
  let e50 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e18 u0 u1) (e19 u1))
  let e51 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (e22))
  let e52 (u0 : M) : Prop := (t10 (M := M) (e4 u0) (e20))
  let e53 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e28 u0 u1) (e29 u1))
  let e54  : Prop := (t10 (M := M) (e20) (a4))
  let e55 (u0 : M) : Prop := (t10 (M := M) u0 (a4))
  let e56 (u0 : M) : Prop := (t2 (a0) (e55 u0))
  let e57 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e58 (u0 : M) : Prop := (t17 (M := M) (e0 u0) (e17))
  let e59 (u0 : M) (u1 : M) : Prop := (t2 (e56 u1) (e57 u0))
  let e60 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 x0_0 u0)))
  let e63  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t110 (M := M) (a5) (a1) (a3)))) (a4)))))
  let ep (s : M) : Nat → M := fun i => Nat.casesOn i s (fun i => Nat.casesOn i a2 (fun _ => 0))
  let ee (s y : M) : Nat → M := fun i => Nat.casesOn i (ZF209.MM0ModelPeano.truthParameter (M:=M) (e31 s y)) (ep s)
  let antecedentCertificate (s y : M) : ZF209.MM0ModelPeano.FormulaCertificate (ee s y) 1 (fun _ => e31 s y) :=
    ZF209.MM0ModelPeano.constantCertificate (ep s) (e31 s y) 1
  let equalityCertificate (s y : M) : ZF209.MM0ModelPeano.FormulaCertificate (ee s y) 1 (fun v => e50 s (v 0)) := {
    formula := (literalPsetFunctionEquality_certificate (ee s y) 1 2).formula
    correct := by
      intro v
      exact (literalPsetFunctionEquality_certificate (ee s y) 1 2).correct v
  }
  have v0 := fun z0 : M => fun z1 : M => p65 (e3 z0) (e5 z0 z1) (e13 z0)
  have v1 := fun z0 : M => fun z1 : M => p63 (a0) (e15 z0 z1) (e5 z0 z1) (v0 z0 z1)
  have v2 := fun z0 : M => p8 (e16 z0)
  have v3 := fun z0 : M => fun z1 : M => p1479 (M := M) (e16 z1) (e0 z0) z1 (a3) (v2 z1)
  have v4 := fun z0 : M => p1479 (M := M) (e16 z0) (e17) z0 (a3) (v2 z0)
  have v5 := fun z0 : M => fun z1 : M => p350 (M := M) (e16 z1) (e18 z0 z1) (e4 z0) (e19 z1) (e20) (v3 z0 z1) (v4 z1)
  have v6 := fun z0 : M => p8 (e21 z0)
  have v7 := fun z0 : M => fun z1 : M => p1479 (M := M) (e21 z1) (e0 z0) z1 (e1) (v6 z1)
  have v8 := fun z0 : M => p1479 (M := M) (e21 z0) (e17) z0 (e1) (v6 z0)
  have v9 := fun z0 : M => fun z1 : M => p350 (M := M) (e21 z1) (e18 z0 z1) (e2 z0) (e19 z1) (e22) (v7 z0 z1) (v8 z1)
  have v10 := fun z0 : M => fun z1 : M => p8 (e23 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e23 z1 z2) (e0 z0) z1 z2 (v10 z1 z2)
  have v12 := fun z0 : M => fun z1 : M => p1479 (M := M) (e23 z0 z1) (e17) z0 z1 (v10 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e23 z1 z2) (e18 z0 z1) (e24 z0 z2) (e19 z1) (e25 z2) (v11 z0 z1 z2) (v12 z1 z2)
  have v14 := fun z0 : M => fun z1 : M => p8 (e27 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e27 z1 z2) (e0 z0) z1 (e26 z2) (v14 z1 z2)
  have v16 := fun z0 : M => fun z1 : M => p1479 (M := M) (e27 z0 z1) (e17) z0 (e26 z1) (v14 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e27 z1 z2) (e18 z0 z1) (e28 z0 z2) (e19 z1) (e29 z2) (v15 z0 z1 z2) (v16 z1 z2)
  have v18 := fun z0 : M => fun z1 : M => p64 (e3 z0) (e5 z0 z1) (e13 z0)
  have v19 := fun z0 : M => fun z1 : M => p63 (a0) (e15 z0 z1) (e3 z0) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p62 (a0) (e15 z0 z1) (e30) (h0)
  have v21 := fun z0 : M => fun z1 : M => p359 (M := M) (e31 z0 z1) (e2 z0) (a5) (e22) (v19 z0 z1) (v20 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e31 z0 z1) (e32 z2) (e33 z0 z2)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p74 (a0) (e15 z0 z1) (e32 z2) (e33 z0 z2)
  have v24 := fun z0 : M => fun z1 : M => p889 (M := M) z1 z0 (a3)
  have v25 := fun z0 : M => fun z1 : M => p739 (M := M) z1 z0
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e34 z1 z2) (e0 z0) (e7 z2) (e26 z1) (v25 z1 z2)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => p1480 (M := M) (e0 z0) z2 z1
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e34 z1 z2) (a1) (e9 z0 z2) (e24 z0 z1) (v27 z0 z1 z2)
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e34 z1 z2) (e8 z0 z2) (e28 z0 z1) (e10 z0 z2) (e35 z0 z1) (v26 z0 z1 z2) (v28 z0 z1 z2)
  have v30 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e34 z1 z2) (e6 z2) (e32 z1) (e11 z0 z2) (e36 z0 z1) (v24 z1 z2) (v29 z0 z1 z2)
  have v31 := fun z0 : M => fun z1 : M => p440 (M := M) z1 (fun w0 : M => (e12 z0 w0)) (e37 z0 z1) ((fun w0 : M => v30 z0 z1 w0))
  have v32 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e14 z0 z1) (e13 z0) (e37 z0 z2) (v31 z0 z2)
  have v33 := fun z0 : M => fun z1 : M => fun z2 : M => p11 (e39 z0 z1 z2) (e15 z0 z1) (e37 z0 z2) (v23 z0 z1 z2) (v32 z0 z1 z2)
  have v34 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e39 z0 z1 z2) (e32 z2) (e36 z0 z2) (v22 z0 z1 z2) (v33 z0 z1 z2)
  have v35 := fun z0 : M => fun z1 : M => p1480 (M := M) (a1) (e24 z0 z1) (e25 z1)
  have v36 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e38 z0 z1 z2) (e33 z0 z2) (e41 z0 z2) (v35 z0 z2)
  have v37 := fun z0 : M => fun z1 : M => p1479 (M := M) (e34 z0 z1) (e17) (e7 z1) (e26 z0) (v25 z0 z1)
  have v38 := fun z0 : M => fun z1 : M => p1480 (M := M) (e17) z1 z0
  have v39 := fun z0 : M => fun z1 : M => p1479 (M := M) (e34 z0 z1) (a1) (e42 z1) (e25 z0) (v38 z0 z1)
  have v40 := fun z0 : M => fun z1 : M => p350 (M := M) (e34 z0 z1) (e43 z1) (e29 z0) (e44 z1) (e40 z0) (v37 z0 z1) (v39 z0 z1)
  have v41 := fun z0 : M => fun z1 : M => p188 (e34 z0 z1) (e6 z1) (e32 z0) (e45 z1) (e46 z0) (v24 z0 z1) (v40 z0 z1)
  have v42 := fun z0 : M => p440 (M := M) z0 (fun w0 : M => (e47 w0)) (e48 z0) ((fun w0 : M => v41 z0 w0))
  have v43 := fun z0 : M => p11 (a0) (e49) (e48 z0) (h2) (v42 z0)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p69 (a0) (e15 z0 z1) (e32 z2) (e33 z0 z2) (e48 z2) (v43 z2)
  have v45 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e39 z0 z1 z2) (e32 z2) (e46 z2) (v22 z0 z1 z2) (v44 z0 z1 z2)
  have v46 := fun z0 : M => fun z1 : M => fun z2 : M => p359 (M := M) (e39 z0 z1 z2) (e35 z0 z2) (e40 z2) (e29 z2) (v36 z0 z1 z2) (v45 z0 z1 z2)
  have v47 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e39 z0 z1 z2) (e28 z0 z2) (e35 z0 z2) (e29 z2) (v34 z0 z1 z2) (v46 z0 z1 z2)
  have v48 := fun z0 : M => fun z1 : M => p967 (M := M) (ee z0 z1) (e31 z0 z1) (a3) (fun w1 : M => (e50 z0 w1)) (fun w2 : M => (e51 z0)) (fun w2 : M => (e52 z0)) (fun w2 : M => (e33 z0 w2)) (fun w2 : M => (e53 z0 w2)) (antecedentCertificate z0 z1) (equalityCertificate z0 z1) ((fun w1 : M => (fun w2 : M => v5 z0 w1))) ((fun w1 : M => (fun w2 : M => v9 z0 w1))) ((fun w1 : M => (fun w2 : M => v13 z0 w1 w2))) ((fun w1 : M => (fun w2 : M => v17 z0 w1 w2))) ((fun w2 : M => v21 z0 z1)) ((fun w2 : M => v47 z0 z1 w2)) 0
  have v49 := fun z0 : M => fun z1 : M => p62 (a0) (e15 z0 z1) (e54) (h1)
  have v50 := fun z0 : M => fun z1 : M => p357 (M := M) (e31 z0 z1) (e4 z0) (e20) (a4) (v48 z0 z1) (v49 z0 z1)
  have v51 := fun z0 : M => fun z1 : M => p353 (M := M) (e31 z0 z1) z1 (e4 z0) (a4) (v1 z0 z1) (v50 z0 z1)
  have v52 := fun z0 : M => p425 (M := M) (a0) (fun w0 : M => (e15 w0 z0)) (e55 z0) ((fun w0 : M => v51 w0 z0))
  have v53 := fun z0 : M => p1885 (M := M) z0 (a2)
  have v54 := fun z0 : M => fun z1 : M => p63 (e56 z1) (e57 z0) (e58 z0) (v53 z0)
  have v55 := fun z0 : M => fun z1 : M => p1477 (M := M) (e59 z0 z1) (e0 z0) (e17) (e1) (v54 z0 z1)
  have v56 := fun z0 : M => fun z1 : M => p68 (a0) (e55 z1) (e57 z0) (e30) (h0)
  have v57 := fun z0 : M => fun z1 : M => p357 (M := M) (e59 z0 z1) (e2 z0) (e22) (a5) (v55 z0 z1) (v56 z0 z1)
  have v58 := fun z0 : M => fun z1 : M => p1477 (M := M) (e59 z0 z1) (e0 z0) (e17) (a3) (v54 z0 z1)
  have v59 := fun z0 : M => fun z1 : M => p68 (a0) (e55 z1) (e57 z0) (e54) (h1)
  have v60 := fun z0 : M => fun z1 : M => p65 (a0) (e55 z1) (e57 z0)
  have v61 := fun z0 : M => fun z1 : M => p359 (M := M) (e59 z0 z1) (e20) (a4) z1 (v59 z0 z1) (v60 z0 z1)
  have v62 := fun z0 : M => fun z1 : M => p357 (M := M) (e59 z0 z1) (e4 z0) (e20) z1 (v58 z0 z1) (v61 z0 z1)
  have v63 := fun z0 : M => fun z1 : M => p58 (e59 z0 z1) (e3 z0) (e5 z0 z1) (v57 z0 z1) (v62 z0 z1)
  have v64 := fun z0 : M => fun z1 : M => fun z2 : M => p1477 (M := M) (e59 z0 z1) (e0 z0) (e17) (e7 z2) (v54 z0 z1)
  have v65 := fun z0 : M => fun z1 : M => fun z2 : M => p1477 (M := M) (e59 z0 z1) (e0 z0) (e17) z2 (v54 z0 z1)
  have v66 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e59 z0 z1) (a1) (e9 z0 z2) (e42 z2) (v65 z0 z1 z2)
  have v67 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e59 z0 z1) (e8 z0 z2) (e43 z2) (e10 z0 z2) (e44 z2) (v64 z0 z1 z2) (v66 z0 z1 z2)
  have v68 := fun z0 : M => fun z1 : M => fun z2 : M => p192 (e59 z0 z1) (e6 z2) (e11 z0 z2) (e45 z2) (v67 z0 z1 z2)
  have v69 := fun z0 : M => fun z1 : M => p371 (M := M) (e59 z0 z1) (fun w1 : M => (e12 z0 w1)) (fun w1 : M => (e47 w1)) ((fun w1 : M => v68 z0 z1 w1))
  have v70 := fun z0 : M => fun z1 : M => p68 (a0) (e55 z1) (e57 z0) (e49) (h2)
  have v71 := fun z0 : M => fun z1 : M => p120 (e59 z0 z1) (e49) (e13 z0) (v69 z0 z1) (v70 z0 z1)
  have v72 := fun z0 : M => fun z1 : M => p58 (e59 z0 z1) (e14 z0 z1) (e13 z0) (v63 z0 z1) (v71 z0 z1)
  have v73 := fun z0 : M => p442 (M := M) (e56 z0) (a2) (fun w0 : M => (e15 w0 z0)) ((fun w0 : M => v72 w0 z0))
  have v74 := fun z0 : M => p84 (a0) (e55 z0) (e60 z0) (v73 z0)
  have v75 := fun z0 : M => p113 (a0) (e60 z0) (e55 z0) (v52 z0) (v74 z0)
  have v76 := p751 (M := M) (a0) (a4) (fun w2 : M => (e60 w2)) ((fun w2 : M => v75 w2))
  have v77 : (e63) := (show (e63) from v76)
  exact v77

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1904 (from ProofSources/ModelReplay1904.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1904 rec0
theorem p1904 (a0 : M) (a1 : (M → Prop))  : (t10 (M := M) (t110 (M := M) (a0) (a1) (t28 (M := M))) (a0)) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e3 (u0 : M) (u1 : M) : M := (t84 (M := M) (e1 u1) u0)
  let e4 (u0 : M) : M := (t84 (M := M) (e1 u0) (e0))
  let e5  : Prop := (t10 (M := M) (e0) (e0))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e3 u0 u1) (a0))
  let e7 (u0 : M) : Prop := (t10 (M := M) (e4 u0) (a0))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0) (e6 u0 u1))
  let e9 (u0 : M) : Prop := (t0 (e5) (e7 u0))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0 u0)))
  let e11 (u0 : M) : Prop := (t48 (M := M) u0 (e0))
  let e12 (u0 : M) : M := (t29 (M := M) u0)
  let e13 (u0 : M) (u1 : M) : M := (t84 (M := M) (e1 u0) (e12 u1))
  let e14 (u0 : M) (u1 : M) : M := (t84 (M := M) (e1 u0) u1)
  let e15 (u0 : M) (u1 : M) : M := (t84 (M := M) (a1) (e14 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e13 u0 u1) (e15 u0 u1))
  let e17 (u0 : M) : Prop := (t1 (e11 u0))
  let e18 (u0 : M) (u1 : M) : Prop := (t0 (e11 u1) (e16 u0 u1))
  let e19 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e18 u0 x0_0)))
  let e21  : Prop := (t10 (M := M) ((show M from (t110 (M := M) (a0) (a1) (e0)))) (a0))
  let e24  : Prop := (t9 (M := M) (fun x0_0 : M => (e10 x0_0)))
  let ee : Nat → M := fun _ => a0
  let domainCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e2 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])
    correct := by intro v; rfl
  }
  let functionCertificate : ZF209.MM0ModelPeano.FunctionGraphCertificate ee 1 (fun _ => a0) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.fvar 0)])
    correct := by intro v y; rfl
  }
  have v0 := p340 (M := M) (e0)
  have v1 := fun z0 : M => p346 (M := M) z0 (e0) (e0)
  have v2 := fun z0 : M => fun z1 : M => p1480 (M := M) (e1 z1) z0 (e0)
  have v3 := fun z0 : M => fun z1 : M => p348 (M := M) (e2 z0) (e3 z0 z1) (e4 z1) (a0) (v2 z0 z1)
  have v4 := fun z0 : M => fun z1 : M => p188 (e2 z0) (e2 z0) (e5) (e6 z0 z1) (e7 z1) (v1 z0) (v3 z0 z1)
  have v5 := fun z0 : M => p440 (M := M) (e0) (fun w0 : M => (e8 w0 z0)) (e9 z0) ((fun w0 : M => v4 w0 z0))
  have v6 := fun z0 : M => p7 (e10 z0) (e5) (e7 z0) (v0) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p22 (e11 z1) (e16 z0 z1)
  have v8 := fun z0 : M => p904 (M := M) z0
  have v9 := fun z0 : M => fun z1 : M => b3 (e17 z1) (e18 z0 z1) (v7 z0 z1) (v8 z1)
  have v10 := fun z0 : M => b325 (M := M) (fun w0 : M => (e18 z0 w0)) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => p4 (e10 z0) (e19 z0) (v10 z0)
  have v12 := fun z0 : M => p1903 (M := M) (e10 z0) (a1) z0 (e0) (a0) (a0) (v6 z0) (v6 z0) (v11 z0)
  have v13 := p339 (M := M) (fun w0 : M => (e10 w0)) (e21) ((fun w0 : M => v12 w0))
  have v14 := p1894 (M := M) ee (fun w1 : M => (e2 w1)) (fun w1 : M => (a0)) domainCertificate functionCertificate
  have v15 := p975 (M := M) (e0)
  have v16 := b3 ((show Prop from (t49 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0)))))))) (e24) (v14) (v15)
  have v17 := b3 (e24) (e21) (v13) (v16)
  exact v17

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralConditionalCertificate (from ProofSources/ModelLiteralConditionalCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalConditional_value (P : Prop) (a b : M) :
 t50 P a b = @ite M P (Classical.propDecidable _) a b := by
 apply ZF209.MM0ModelPeano.theid
 apply (ZF209.MM0ModelPeano.eqs_iff _ _).mpr
 intro y
 classical
 by_cases h : P <;> simp [t5,t4,t15,t2,t0,t1,t10,h]

def literalConditional_certificate {e : Nat → M} {P : M → Prop} {F G : M → M}
 (p : FormulaCertificate e 1 (fun v => P (v 0)))
 (f : FunctionGraphCertificate e 1 (fun v => F (v 0)))
 (g : FunctionGraphCertificate e 1 (fun v => G (v 0))) :
 FunctionGraphCertificate e 1 (fun v => t50 (P (v 0)) (F (v 0)) (G (v 0))) where
 formula := (FunctionGraphCertificate.ifThenElse p f g).formula
 correct := by
   intro v y
   rw [literalConditional_value]
   exact (FunctionGraphCertificate.ifThenElse p f g).correct v y
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralSourceCodeDefinitions (from ProofSources/LiteralSourceCodeDefinitions.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t180   : M := (t28 (M := M))
noncomputable def t32   : M := (t29 (M := M) (t31 (M := M)))
noncomputable def t33   : M := (t29 (M := M) (t32 (M := M)))
noncomputable def t34   : M := (t29 (M := M) (t33 (M := M)))
noncomputable def t35   : M := (t29 (M := M) (t34 (M := M)))
noncomputable def t36   : M := (t29 (M := M) (t35 (M := M)))
noncomputable def t37   : M := (t29 (M := M) (t36 (M := M)))
noncomputable def t189 (a0 : M)  : M := (t57 (M := M) (a0) (t37 (M := M)))
noncomputable def t190 (a0 : M)  : M := (t64 (M := M) (t56 (M := M) (a0) (t37 (M := M))))
noncomputable def t191 (a0 : M)  : M := (t65 (M := M) (t56 (M := M) (a0) (t37 (M := M))))
noncomputable def t247 (a0 : M) (a1 : M)  : M := (t63 (M := M) (t28 (M := M)) (t63 (M := M) (a0) (a1)))
noncomputable def t181 (a0 : M) (a1 : M) (a2 : M)  : M := (t44 (M := M) (t45 (M := M) (t37 (M := M)) (t63 (M := M) (a1) (a2))) (a0))
noncomputable def t186 (a0 : M) (a1 : M)  : M := (t181 (M := M) (t34 (M := M)) (a0) (a1))
noncomputable def t184 (a0 : M) (a1 : M)  : M := (t181 (M := M) (t32 (M := M)) (a0) (a1))
noncomputable def t185 (a0 : M) (a1 : M)  : M := (t181 (M := M) (t33 (M := M)) (a0) (a1))
noncomputable def t248 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : M := (t63 (M := M) (t30 (M := M)) (t63 (M := M) (a0) (t63 (M := M) (a1) (t63 (M := M) (a2) (a3)))))
noncomputable def t187 (a0 : M)  : M := (t181 (M := M) (t35 (M := M)) (a0) (t28 (M := M)))
noncomputable def t182 (a0 : M) (a1 : M)  : M := (t181 (M := M) (t30 (M := M)) (a0) (a1))
noncomputable def t183 (a0 : M) (a1 : M)  : M := (t181 (M := M) (t31 (M := M)) (a0) (a1))
noncomputable def t188 (a0 : M)  : M := (t181 (M := M) (t36 (M := M)) (a0) (t28 (M := M)))
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralSchemaCodeDefinitions (from ProofSources/LiteralSchemaCodeDefinitions.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t131 (a0 : M) (a1 : M)  : M := (t29 (M := M) (t63 (M := M) (a0) (a1)))
noncomputable def t196   : M := (t187 (M := M) (t183 (M := M) (t28 (M := M)) (t28 (M := M))))
noncomputable def t197   : M := (t187 (M := M) (t187 (M := M) (t186 (M := M) (t183 (M := M) (t30 (M := M)) (t28 (M := M))) (t183 (M := M) (t28 (M := M)) (t30 (M := M))))))
noncomputable def t198   : M := (t187 (M := M) (t187 (M := M) (t187 (M := M) (t186 (M := M) (t183 (M := M) (t31 (M := M)) (t30 (M := M))) (t186 (M := M) (t183 (M := M) (t30 (M := M)) (t28 (M := M))) (t183 (M := M) (t31 (M := M)) (t28 (M := M))))))))
noncomputable def t199   : M := (t187 (M := M) (t187 (M := M) (t187 (M := M) (t187 (M := M) (t186 (M := M) (t183 (M := M) (t32 (M := M)) (t30 (M := M))) (t186 (M := M) (t183 (M := M) (t31 (M := M)) (t28 (M := M))) (t186 (M := M) (t182 (M := M) (t32 (M := M)) (t31 (M := M))) (t182 (M := M) (t30 (M := M)) (t28 (M := M))))))))))
noncomputable def t200   : M := (t187 (M := M) (t187 (M := M) (t186 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t182 (M := M) (t28 (M := M)) (t30 (M := M))))) (t186 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t182 (M := M) (t28 (M := M)) (t31 (M := M))))) (t183 (M := M) (t30 (M := M)) (t28 (M := M)))))))
noncomputable def t201   : M := (t188 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t180 (M := M)))))
noncomputable def t202   : M := (t187 (M := M) (t187 (M := M) (t188 (M := M) (t187 (M := M) (t184 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t185 (M := M) (t183 (M := M) (t28 (M := M)) (t32 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M))))) (t186 (M := M) (t185 (M := M) (t183 (M := M) (t28 (M := M)) (t32 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M)))) (t182 (M := M) (t28 (M := M)) (t30 (M := M)))))))))
noncomputable def t203   : M := (t187 (M := M) (t188 (M := M) (t187 (M := M) (t184 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t188 (M := M) (t184 (M := M) (t182 (M := M) (t28 (M := M)) (t32 (M := M))) (t182 (M := M) (t30 (M := M)) (t28 (M := M)))))) (t186 (M := M) (t188 (M := M) (t184 (M := M) (t182 (M := M) (t28 (M := M)) (t32 (M := M))) (t182 (M := M) (t30 (M := M)) (t28 (M := M))))) (t182 (M := M) (t28 (M := M)) (t30 (M := M))))))))
noncomputable def t204   : M := (t187 (M := M) (t188 (M := M) (t187 (M := M) (t184 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t182 (M := M) (t28 (M := M)) (t32 (M := M)))))) (t186 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t182 (M := M) (t28 (M := M)) (t32 (M := M))))) (t182 (M := M) (t28 (M := M)) (t30 (M := M))))))))
noncomputable def t205   : M := (t188 (M := M) (t184 (M := M) (t184 (M := M) (t188 (M := M) (t184 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t180 (M := M)))) (t182 (M := M) (t28 (M := M)) (t30 (M := M))))) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t188 (M := M) (t184 (M := M) (t187 (M := M) (t184 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t185 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M))))) (t186 (M := M) (t185 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M)))) (t182 (M := M) (t28 (M := M)) (t30 (M := M)))))) (t182 (M := M) (t28 (M := M)) (t31 (M := M)))))))) (t187 (M := M) (t186 (M := M) (t184 (M := M) (t188 (M := M) (t184 (M := M) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t180 (M := M)))) (t182 (M := M) (t28 (M := M)) (t30 (M := M))))) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t188 (M := M) (t184 (M := M) (t187 (M := M) (t184 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t185 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M))))) (t186 (M := M) (t185 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t183 (M := M) (t28 (M := M)) (t31 (M := M)))) (t182 (M := M) (t28 (M := M)) (t30 (M := M)))))) (t182 (M := M) (t28 (M := M)) (t31 (M := M)))))))) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t182 (M := M) (t28 (M := M)) (t30 (M := M)))))))))
noncomputable def t295 (a0 : M)  : Prop := (t4 (t10 (M := M) (a0) (t196 (M := M))) (t4 (t10 (M := M) (a0) (t197 (M := M))) (t4 (t10 (M := M) (a0) (t198 (M := M))) (t4 (t10 (M := M) (a0) (t199 (M := M))) (t4 (t10 (M := M) (a0) (t200 (M := M))) (t4 (t10 (M := M) (a0) (t201 (M := M))) (t4 (t10 (M := M) (a0) (t202 (M := M))) (t4 (t10 (M := M) (a0) (t203 (M := M))) (t4 (t10 (M := M) (a0) (t204 (M := M))) (t10 (M := M) (a0) (t205 (M := M))))))))))))
noncomputable def t219 (a0 : M) (a1 : M)  : M := (t184 (M := M) (t186 (M := M) (a0) (a1)) (t186 (M := M) (a1) (a0)))
noncomputable def t220 (a0 : M)  : M := (t187 (M := M) (t188 (M := M) (t187 (M := M) (t219 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t184 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (a0))))))
noncomputable def t221 (a0 : M) (a1 : M)  : M := (t187 (M := M) (t187 (M := M) (t187 (M := M) (t186 (M := M) (a0) (t186 (M := M) (a1) (t183 (M := M) (t30 (M := M)) (t28 (M := M))))))))
noncomputable def t222 (a0 : M) (a1 : M) (a2 : M)  : M := (t186 (M := M) (t221 (M := M) (a0) (a1)) (t187 (M := M) (t188 (M := M) (t187 (M := M) (t219 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t188 (M := M) (t184 (M := M) (t182 (M := M) (t28 (M := M)) (t32 (M := M))) (a2))))))))
noncomputable def t206   : M := (t187 (M := M) (t186 (M := M) (t188 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M)))) (t188 (M := M) (t184 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t187 (M := M) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t30 (M := M))) (t186 (M := M) (t182 (M := M) (t28 (M := M)) (t31 (M := M))) (t180 (M := M)))))))))
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralSourcePredicateDefinitions (from ProofSources/LiteralSourcePredicateDefinitions.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t120 (a0 : M)  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t62 (M := M) (t119 (M := M) (a0) x0_0))))
noncomputable def t121 (a0 : (M → Prop))  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t17 (M := M) (t120 (M := M) x1_0) (a0)))))
noncomputable def t136 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t5 (t10 (M := M) x0_0 (a1)) (t10 (M := M) x1_0 (a2)) (t16 (M := M) (t63 (M := M) x0_0 x1_0) (a0)))))))
noncomputable def t137 (a0 : (M → Prop)) (a1 : M)  : M := (t112 (M := M) (t28 (M := M)) (t89 (M := M) (fun x1_0 : M => (t82 (M := M) (fun x2_0 : M => (t121 (M := M) (t136 (M := M) (t120 (M := M) x2_0) x1_0 (t84 (M := M) (a0) x2_0))))))) (a1))
noncomputable def t138 (a0 : (M → Prop)) (a1 : M)  : M := (t84 (M := M) (t120 (M := M) (t137 (M := M) (a0) (t29 (M := M) (a1)))) (a1))
noncomputable def t124 (a0 : M)  : M := (t46 (M := M) (t117 (M := M) (t31 (M := M)) (a0)) (t30 (M := M)))
noncomputable def t125 (a0 : (M → Prop))  : M := (t90 (M := M) (t15 (M := M) (fun x1_0 : M => (t18 (M := M) (a0) (t120 (M := M) (t124 (M := M) x1_0))))))
noncomputable def t142 (a0 : M) (a1 : (M → Prop)) (a2 : M)  : M := (t138 (M := M) (t82 (M := M) (fun x1_0 : M => (t43 (M := M) (t125 (M := M) (t76 (M := M) (t120 (M := M) x1_0))) (fun x2_1 : M => (t50 (M := M) (t10 (M := M) x2_1 (t28 (M := M))) (a0) (t84 (M := M) (a1) (t63 (M := M) (t64 (M := M) (t46 (M := M) x2_1 (t30 (M := M)))) (t63 (M := M) (t65 (M := M) (t46 (M := M) x2_1 (t30 (M := M)))) (t84 (M := M) (t120 (M := M) x1_0) (t65 (M := M) (t46 (M := M) x2_1 (t30 (M := M))))))))))))) (a2))
noncomputable def t123 (a0 : M) (a1 : M)  : M := (t121 (M := M) (t15 (M := M) (fun x1_0 : M => (t4 (t10 (M := M) x1_0 (a0)) (t16 (M := M) x1_0 (t120 (M := M) (a1)))))))
noncomputable def t143 (a0 : M)  : M := (t142 (M := M) (t28 (M := M)) (t89 (M := M) (fun x1_0 : M => (t89 (M := M) (fun x2_0 : M => (t82 (M := M) (fun x3_0 : M => (t123 (M := M) x1_0 x3_0))))))) (a0))
noncomputable def t144 (a0 : M) (a1 : M)  : Prop := (t16 (M := M) (a0) (t120 (M := M) (t143 (M := M) (a1))))
noncomputable def t145 (a0 : (M → Prop)) (a1 : M)  : Prop := (t18 (M := M) (t120 (M := M) (t143 (M := M) (a1))) (a0))
noncomputable def t139 (a0 : (M → Prop)) (a1 : M)  : M := (t138 (M := M) (t82 (M := M) (fun x1_0 : M => (t53 (M := M) (t16 (M := M) (t63 (M := M) (t125 (M := M) (t76 (M := M) (t120 (M := M) x1_0))) (t121 (M := M) (t15 (M := M) (fun x6_0 : M => (t51 (M := M) (t84 (M := M) (t120 (M := M) x1_0) x6_0)))))) (a0))))) (a1))
noncomputable def t140 (a0 : (M → Prop)) (a1 : M)  : Prop := (t51 (M := M) (t139 (M := M) (a0) (a1)))
noncomputable def t192 (a0 : M) (a1 : M)  : Prop := (t4 (t10 (M := M) (a0) (t28 (M := M))) (t4 (t4 (t10 (M := M) (t189 (M := M) (a0)) (t30 (M := M))) (t10 (M := M) (t189 (M := M) (a0)) (t31 (M := M)))) (t4 (t2 (t2 (t4 (t4 (t10 (M := M) (t189 (M := M) (a0)) (t32 (M := M))) (t10 (M := M) (t189 (M := M) (a0)) (t33 (M := M)))) (t10 (M := M) (t189 (M := M) (a0)) (t34 (M := M)))) (t16 (M := M) (t190 (M := M) (a0)) (t120 (M := M) (a1)))) (t16 (M := M) (t191 (M := M) (a0)) (t120 (M := M) (a1)))) (t2 (t2 (t4 (t10 (M := M) (t189 (M := M) (a0)) (t35 (M := M))) (t10 (M := M) (t189 (M := M) (a0)) (t36 (M := M)))) (t10 (M := M) (t191 (M := M) (a0)) (t28 (M := M)))) (t16 (M := M) (t190 (M := M) (a0)) (t120 (M := M) (a1)))))))
noncomputable def t193   : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t192 (M := M) x0_0 x1_0)))))
noncomputable def t194 (a0 : M)  : Prop := (t140 (M := M) (t193 (M := M)) (a0))
noncomputable def t244   : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t194 (M := M) x0_0)))
noncomputable def t245 (a0 : M)  : Prop := (t145 (M := M) (t244 (M := M)) (a0))
noncomputable def t249 (a0 : M)  : Prop := (t5 (t10 (M := M) (t64 (M := M) (a0)) (t28 (M := M))) (t2 (t245 (M := M) (t64 (M := M) (t65 (M := M) (a0)))) (t194 (M := M) (t65 (M := M) (t65 (M := M) (a0))))) (t2 (t10 (M := M) (t64 (M := M) (a0)) (t30 (M := M))) (t2 (t245 (M := M) (t64 (M := M) (t65 (M := M) (a0)))) (t2 (t194 (M := M) (t64 (M := M) (t65 (M := M) (t65 (M := M) (a0))))) (t2 (t194 (M := M) (t64 (M := M) (t65 (M := M) (t65 (M := M) (t65 (M := M) (a0)))))) (t194 (M := M) (t65 (M := M) (t65 (M := M) (t65 (M := M) (t65 (M := M) (a0)))))))))))
noncomputable def t257 (a0 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x1_0)) (t144 (M := M) x1_0 x0_0))))))
noncomputable def t258 (a0 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t10 (M := M) (a0) (t247 (M := M) x0_0 (t186 (M := M) (t186 (M := M) (t186 (M := M) x1_0 x2_0) x1_0) x1_0)))))))))
noncomputable def t270 (a0 : M)  : Prop := (t2 (t249 (M := M) (a0)) (t4 (t257 (M := M) (a0)) (t258 (M := M) (a0))))
noncomputable def t259 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t186 (M := M) x1_0 x2_0))) (t10 (M := M) (a1) (t247 (M := M) (t131 (M := M) x1_0 x0_0) x2_0)))))))))
noncomputable def t260 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x1_0)) (t10 (M := M) (a1) (t247 (M := M) x0_0 (t180 (M := M)))))))))
noncomputable def t261 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x1_0)) (t10 (M := M) (a1) (t247 (M := M) x0_0 (t184 (M := M) x1_0 x2_0))))))))))
noncomputable def t262 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x2_0)) (t10 (M := M) (a1) (t247 (M := M) x0_0 (t184 (M := M) x1_0 x2_0))))))))))
noncomputable def t263 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t185 (M := M) x1_0 x2_0))) (t10 (M := M) (a1) (t247 (M := M) x0_0 x1_0)))))))))
noncomputable def t264 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t185 (M := M) x1_0 x2_0))) (t10 (M := M) (a1) (t247 (M := M) x0_0 x2_0)))))))))
noncomputable def t246 (a0 : M) (a1 : M)  : Prop := (t18 (M := M) (t120 (M := M) (t143 (M := M) (a0))) (t120 (M := M) (t143 (M := M) (a1))))
noncomputable def t269 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x1_0 x2_0)) (t2 (t10 (M := M) (a1) (t247 (M := M) x0_0 x2_0)) (t246 (M := M) x0_0 x1_0)))))))))
noncomputable def t271 (a0 : M) (a1 : M)  : Prop := (t2 (t249 (M := M) (a0)) (t4 (t259 (M := M) (a0) (a1)) (t4 (t260 (M := M) (a0) (a1)) (t4 (t261 (M := M) (a0) (a1)) (t4 (t262 (M := M) (a0) (a1)) (t4 (t263 (M := M) (a0) (a1)) (t4 (t264 (M := M) (a0) (a1)) (t269 (M := M) (a0) (a1)))))))))
noncomputable def t265 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x2_0)) (t2 (t10 (M := M) (a1) (t247 (M := M) x0_0 (t186 (M := M) x1_0 x2_0))) (t10 (M := M) (a2) (t247 (M := M) x0_0 x1_0))))))))))
noncomputable def t266 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t184 (M := M) x1_0 x2_0))) (t2 (t10 (M := M) (a1) (t247 (M := M) x0_0 x1_0)) (t10 (M := M) (a2) (t247 (M := M) x0_0 x2_0))))))))))
noncomputable def t267 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t9 (M := M) (fun x3_0 : M => (t2 (t10 (M := M) (a0) (t248 (M := M) x0_0 x1_0 x2_0 x3_0)) (t2 (t10 (M := M) (a1) (t247 (M := M) (t131 (M := M) x1_0 x0_0) x3_0)) (t10 (M := M) (a2) (t247 (M := M) (t131 (M := M) x2_0 x0_0) x3_0))))))))))))
noncomputable def t268 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t9 (M := M) (fun x3_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x3_0)) (t2 (t10 (M := M) (a1) (t247 (M := M) x0_0 (t185 (M := M) x1_0 x2_0))) (t10 (M := M) (a2) (t248 (M := M) x0_0 x1_0 x2_0 x3_0))))))))))))
noncomputable def t272 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t2 (t249 (M := M) (a0)) (t4 (t265 (M := M) (a0) (a1) (a2)) (t4 (t266 (M := M) (a0) (a1) (a2)) (t4 (t267 (M := M) (a0) (a1) (a2)) (t268 (M := M) (a0) (a1) (a2))))))
noncomputable def t273   : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t4 (t270 (M := M) x0_0) (t4 (t9 (M := M) (fun x4_0 : M => (t2 (t144 (M := M) x4_0 x1_0) (t271 (M := M) x0_0 x4_0)))) (t9 (M := M) (fun x4_0 : M => (t9 (M := M) (fun x5_0 : M => (t2 (t144 (M := M) x4_0 x1_0) (t2 (t144 (M := M) x5_0 x1_0) (t272 (M := M) x0_0 x4_0 x5_0)))))))))))))
noncomputable def t158 (a0 : (M → Prop)) (a1 : M)  : M := (t142 (M := M) (t28 (M := M)) (t89 (M := M) (fun x1_0 : M => (t89 (M := M) (fun x2_0 : M => (t82 (M := M) (fun x3_0 : M => (t131 (M := M) (t84 (M := M) (a0) x1_0) x3_0))))))) (a1))
noncomputable def t209 (a0 : M) (a1 : M)  : M := (t50 (M := M) (t48 (M := M) (a1) (a0)) (a1) (t29 (M := M) (a1)))
noncomputable def t211 (a0 : M) (a1 : M) (a2 : M)  : M := (t50 (M := M) (t10 (M := M) (a1) (t28 (M := M))) (t28 (M := M)) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a1)) (t30 (M := M))) (t182 (M := M) (t209 (M := M) (a0) (t190 (M := M) (a1))) (t209 (M := M) (a0) (t191 (M := M) (a1)))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a1)) (t31 (M := M))) (t183 (M := M) (t209 (M := M) (a0) (t190 (M := M) (a1))) (t209 (M := M) (a0) (t191 (M := M) (a1)))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a1)) (t32 (M := M))) (t184 (M := M) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t190 (M := M) (a1)))) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t191 (M := M) (a1))))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a1)) (t33 (M := M))) (t185 (M := M) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t190 (M := M) (a1)))) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t191 (M := M) (a1))))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a1)) (t34 (M := M))) (t186 (M := M) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t190 (M := M) (a1)))) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (a0) (t191 (M := M) (a1))))) (t50 (M := M) (t2 (t10 (M := M) (t189 (M := M) (a1)) (t35 (M := M))) (t10 (M := M) (t191 (M := M) (a1)) (t28 (M := M)))) (t187 (M := M) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (t29 (M := M) (a0)) (t190 (M := M) (a1))))) (t50 (M := M) (t2 (t10 (M := M) (t189 (M := M) (a1)) (t36 (M := M))) (t10 (M := M) (t191 (M := M) (a1)) (t28 (M := M)))) (t188 (M := M) (t84 (M := M) (t120 (M := M) (a2)) (t63 (M := M) (t29 (M := M) (a0)) (t190 (M := M) (a1))))) (t28 (M := M))))))))))
noncomputable def t210 (a0 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t2 (t16 (M := M) x1_0 (t15 (M := M) (fun x4_0 : M => (t18 (M := M) (t76 (M := M) (t120 (M := M) (a0))) (t120 (M := M) (t124 (M := M) x4_0)))))) (t8 (M := M) (fun x3_0 : M => (t0 (t16 (M := M) x3_0 (t15 (M := M) (fun x6_0 : M => (t18 (M := M) (t76 (M := M) (t120 (M := M) (a0))) (t120 (M := M) (t124 (M := M) x6_0)))))) (t47 (M := M) x1_0 x3_0))))))))
noncomputable def t212   : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (t211 (M := M) (t64 (M := M) (t210 (M := M) x0_0)) (t65 (M := M) (t210 (M := M) x0_0)) x0_0)))
noncomputable def t213 (a0 : M) (a1 : M)  : M := (t138 (M := M) (t212 (M := M)) (t63 (M := M) (a0) (a1)))
noncomputable def t250   : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (t213 (M := M) (t28 (M := M)) x0_0)))
noncomputable def t251 (a0 : M)  : M := (t158 (M := M) (t250 (M := M)) (a0))
noncomputable def t276 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t187 (M := M) x1_0))) (t10 (M := M) (a1) (t247 (M := M) (t251 (M := M) x0_0) x1_0)))))))
noncomputable def t252 (a0 : M) (a1 : M) (a2 : M)  : M := (t50 (M := M) (t48 (M := M) (a2) (a0)) (a2) (t50 (M := M) (t10 (M := M) (a2) (a0)) (t44 (M := M) (a1) (a0)) (t46 (M := M) (a2) (t30 (M := M)))))
noncomputable def t253 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : M := (t50 (M := M) (t10 (M := M) (a2) (t28 (M := M))) (t28 (M := M)) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a2)) (t30 (M := M))) (t182 (M := M) (t252 (M := M) (a0) (a1) (t190 (M := M) (a2))) (t252 (M := M) (a0) (a1) (t191 (M := M) (a2)))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a2)) (t31 (M := M))) (t183 (M := M) (t252 (M := M) (a0) (a1) (t190 (M := M) (a2))) (t252 (M := M) (a0) (a1) (t191 (M := M) (a2)))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a2)) (t32 (M := M))) (t184 (M := M) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t190 (M := M) (a2)))) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t191 (M := M) (a2))))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a2)) (t33 (M := M))) (t185 (M := M) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t190 (M := M) (a2)))) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t191 (M := M) (a2))))) (t50 (M := M) (t10 (M := M) (t189 (M := M) (a2)) (t34 (M := M))) (t186 (M := M) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t190 (M := M) (a2)))) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (a0) (t191 (M := M) (a2))))) (t50 (M := M) (t2 (t10 (M := M) (t189 (M := M) (a2)) (t35 (M := M))) (t10 (M := M) (t191 (M := M) (a2)) (t28 (M := M)))) (t187 (M := M) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (t29 (M := M) (a0)) (t190 (M := M) (a2))))) (t50 (M := M) (t2 (t10 (M := M) (t189 (M := M) (a2)) (t36 (M := M))) (t10 (M := M) (t191 (M := M) (a2)) (t28 (M := M)))) (t188 (M := M) (t84 (M := M) (t120 (M := M) (a3)) (t63 (M := M) (t29 (M := M) (a0)) (t190 (M := M) (a2))))) (t28 (M := M))))))))))
noncomputable def t254 (a0 : M)  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (t253 (M := M) (t64 (M := M) (t210 (M := M) x0_0)) (a0) (t65 (M := M) (t210 (M := M) x0_0)) x0_0)))
noncomputable def t255 (a0 : M) (a1 : M) (a2 : M)  : M := (t138 (M := M) (t254 (M := M) (a1)) (t63 (M := M) (a0) (a2)))
noncomputable def t277 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t255 (M := M) (t28 (M := M)) x2_0 x1_0))) (t10 (M := M) (a1) (t247 (M := M) x0_0 (t187 (M := M) x1_0))))))))))
noncomputable def t278 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 (t188 (M := M) x1_0))) (t10 (M := M) (a1) (t247 (M := M) x0_0 (t255 (M := M) (t28 (M := M)) x2_0 x1_0))))))))))
noncomputable def t280 (a0 : M) (a1 : M)  : Prop := (t2 (t249 (M := M) (a0)) (t4 (t276 (M := M) (a0) (a1)) (t4 (t277 (M := M) (a0) (a1)) (t278 (M := M) (a0) (a1)))))
noncomputable def t279 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t10 (M := M) (a0) (t247 (M := M) x0_0 x2_0)) (t2 (t10 (M := M) (a1) (t247 (M := M) x0_0 (t188 (M := M) x1_0))) (t10 (M := M) (a2) (t247 (M := M) (t131 (M := M) x1_0 (t251 (M := M) x0_0)) (t213 (M := M) (t28 (M := M)) x2_0)))))))))))
noncomputable def t281 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t2 (t249 (M := M) (a0)) (t279 (M := M) (a0) (a1) (a2)))
noncomputable def t282   : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t4 (t9 (M := M) (fun x3_0 : M => (t2 (t144 (M := M) x3_0 x1_0) (t280 (M := M) x0_0 x3_0)))) (t9 (M := M) (fun x3_0 : M => (t9 (M := M) (fun x4_0 : M => (t2 (t144 (M := M) x3_0 x1_0) (t2 (t144 (M := M) x4_0 x1_0) (t281 (M := M) x0_0 x3_0 x4_0))))))))))))
noncomputable def t283   : (M → Prop) := (t20 (M := M) (t273 (M := M)) (t282 (M := M)))
end ZF209.MM0ModelReplay
end

section
/-! unit: ExactSourceDescent (from ProofSources/ExactSourceDescent.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelCantor_sum_le_double (a b : M) : 2*(a+b)≤2*modelCantor a b := by
 by_cases hs : a+b=0
 · rw [hs]; simp
 · have hp : 0<a+b := pos_iff_ne_zero.mpr hs
   have h1 : 1≤a+b := one_le_of_zero_lt _ hp
   have h2 : 2≤(a+b)+1 := by
     simpa only [one_add_one_eq_two] using (_root_.add_le_add h1 (_root_.le_refl (1:M)))
   calc
    2*(a+b) ≤ ((a+b)+1)*(a+b) := mul_le_mul_of_nonneg_right h2 (by simp)
    _ = (a+b)*((a+b)+1) := mul_comm _ _
    _ ≤ (a+b)*((a+b)+1)+2*b := by simp
    _ = 2*modelCantor a b := (modelCantor_equation a b).symm

lemma modelCantor_sum_le (a b : M) : a+b≤modelCantor a b := by
 by_contra hn
 have hlt : modelCantor a b<a+b := _root_.lt_of_not_ge hn
 have hh := mul_lt_mul_of_pos_left hlt (by simp : (0:M)<2)
 exact (_root_.not_lt_of_ge (modelCantor_sum_le_double a b)) hh

lemma modelCantor_left_le (a b : M) : a≤modelCantor a b :=
 le_trans (by simp : a≤a+b) (modelCantor_sum_le a b)
lemma modelCantor_right_le (a b : M) : b≤modelCantor a b :=
 le_trans (by simp : b≤a+b) (modelCantor_sum_le a b)

lemma model_one_lt_eight : (1:M)<8 := by
 have h : (1:M)≤7 := by
   have hh := add_le_add_right (show (0:M)≤6 by simp) (1:M)
   change (1:M)≤(6:M)+1
   simpa only [add_zero,zero_add,add_comm] using hh
 exact lt_of_le_of_lt h (lt_add_one (7:M))

lemma modelSourceNode_payload_lt (t a b : M) (hn : 0<modelSourceNode t a b) :
 modelCantor a b<modelSourceNode t a b := by
 by_cases hq : modelCantor a b=0
 · rw [hq]; exact hn
 · have hp : 0<modelCantor a b := pos_iff_ne_zero.mpr hq
   have hh := mul_lt_mul_of_pos_right (model_one_lt_eight (M := M)) hp
   have hh' : modelCantor a b<8*modelCantor a b := by simpa only [one_mul] using hh
   exact lt_of_lt_of_le hh' (by simp [modelSourceNode])

lemma modelSourceNode_left_lt (t a b : M) (hn : 0<modelSourceNode t a b) :
 a<modelSourceNode t a b := lt_of_le_of_lt (modelCantor_left_le a b) (modelSourceNode_payload_lt t a b hn)
lemma modelSourceNode_right_lt (t a b : M) (hn : 0<modelSourceNode t a b) :
 b<modelSourceNode t a b := lt_of_le_of_lt (modelCantor_right_le a b) (modelSourceNode_payload_lt t a b hn)


end ZFR.ArithmeticRepresentation
end

section
/-! unit: UniformGraphSyntax (from ProofSources/UniformGraphSyntax.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Move a graph's bound arguments to free variables to assemble composition. -/
def freeGraph {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) : ArithmeticFormula (Fin (n+1)) :=
 Rew.bind (L := ℒₒᵣ) (&·) Empty.elim ▹ φ.val

lemma freeGraph_sigma {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) :
 ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (freeGraph φ) := φ.sigma_prop.rew _

def compositionFree {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) : ArithmeticFormula (Fin (m+1)) :=
 exsClosure ((Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n+1)) ![] (&0 :> (#·)) ▹ freeGraph φ) ⋏
  Matrix.conj (fun i => Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m+1)) ![]
   (#i :> (&·.succ)) ▹ freeGraph (ψ i)))

def compositionGraph {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) : 𝚺ᴬ₁.Semisentence (m+1) :=
 .mkSigma (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m+1)) ![] (#·) ▹ compositionFree φ ψ) (by
  apply Bounding.Hierarchy.rew
  apply Bounding.Hierarchy.exsClosure
  simp [compositionFree,freeGraph_sigma])

variable {M : Type*} [ORingStructure M]

lemma compositionGraph_eval {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) (y : M) (v : Fin m → M) :
 (compositionGraph φ ψ).val.Evalb (y :> v) ↔
 ∃ w : Fin n → M, φ.val.Evalb (y :> w) ∧ ∀ i, (ψ i).val.Evalb (w i :> v) := by
 simp [compositionGraph,compositionFree,freeGraph,Semiformula.eval_rew,
   Matrix.empty_eq,Empty.eq_elim,Function.comp_def,Matrix.comp_vecCons']

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem compositionGraph_total {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1))
 (hφ : GraphTotalIn (M := M) φ) (hψ : ∀ i, GraphTotalIn (M := M) (ψ i)) :
 GraphTotalIn (M := M) (compositionGraph φ ψ) := by
 intro v
 choose w hw hwu using fun i => hψ i v
 obtain ⟨y,hy,hyu⟩ := hφ w
 refine ⟨y,(compositionGraph_eval φ ψ y v).mpr ⟨w,hy,hw⟩,?_⟩
 intro z hz
 obtain ⟨w',hz,hw'⟩ := (compositionGraph_eval φ ψ z v).mp hz
 have he : w'=w := funext (fun i => hwu i (w' i) (hw' i))
 subst w'
 exact hyu z hz
end ZFR.ArithmeticRepresentation
end

section
/-! unit: UnaryGraphComposition (from ProofSources/UnaryGraphComposition.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M]
lemma unaryCompositionGraph_eval (φ ψ : 𝚺ᴬ₁.Semisentence 2) (y x : M) :
 (compositionGraph φ (fun _ : Fin 1 => ψ)).val.Evalb ![y,x] ↔
 ∃z : M, φ.val.Evalb ![y,z] ∧ ψ.val.Evalb ![z,x] := by
 rw [compositionGraph_eval]
 constructor
 · rintro ⟨w,hy,hw⟩
   have hv : w=![w 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
   exact ⟨w 0,by rw [hv] at hy; exact hy,hw 0⟩
 · rintro ⟨z,hy,hz⟩
   refine ⟨![z],hy,?_⟩
   intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact hz
end ZFR.ArithmeticRepresentation
end


