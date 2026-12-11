-- Prove2me | Definitions.hex_fe.hex_cf.Def_ZF209Chunk13_g2u
-- name    : ZF209Chunk13_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T06:46:49.60964+00:00
-- url     : https://prove2.me/theorems/fecf32c7-3370-59c6-9712-d5dd3fee6e57
-- title:
--   ZF209Chunk13_g2u
-- statement:
--   ZF209Chunk13_g2u is a chunk in the ZF209 development, following the published ZF209Chunk12_g2u chunk. It continues the model replay argument, importing only that published predecessor chunk.

module

public import Definitions.hex_6c.hex_4b.Def_ZF209Chunk12_g2u

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
@[expose] public section

section
/-! unit: ModelReplay1448 (from ProofSources/ModelReplay1448.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1271 expr
theorem p1271 (a0 : M)  : (t9 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t10 (M := M) (a0) (t63 (M := M) x0_0 x1_0)))))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (a0) (e1 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 u1 x0_0)))
  let e5 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e6  : M := (t28 (M := M))
  let e7 (u0 : M) : Prop := (t10 (M := M) u0 (e6))
  let e8 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e6) (e1 u0 u1))
  let e9 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e8 u0 x0_0)))
  let e10 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e11 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e12 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e11 u0 u1 x0_0)))
  let e13 (u0 : M) : M := (t29 (M := M) u0)
  let e14 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e13 u1))
  let e15 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e13 u0) (e1 u1 u2))
  let e16 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 u0 u1 x0_0)))
  let e17 (u0 : M) : Prop := (t10 (M := M) u0 (e6))
  let e18 (u0 : M) : Prop := (t10 (M := M) u0 (e6))
  let e19  : M := (t63 (M := M) (e6) (e6))
  let e20 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e1 u0 u1) (e19))
  let e21 (u0 : M) (u1 : M) : Prop := (t2 (e17 u0) (e18 u1))
  let e22 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e23 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e24 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e22 u0 u2) (e23 u1 u3))
  let e25 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e13 u0) (e25 u1 u2))
  let e27 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e26 u0 u1 x0_0)))
  let e28 (u0 : M) : M := (t29 (M := M) u0)
  let e29 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e28 u1))
  let e30 (u0 : M) : Prop := (t10 (M := M) u0 (e6))
  let e31 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e11 u0 u1 u2) (e17 u1))
  let e32 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e31 u0 u2 u3) (e29 u1 u3))
  let e33 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t2 (e32 u0 u1 u3 u4) (e30 u2))
  let e34 (u0 : M) (u1 : M) : M := (t44 (M := M) u0 u1)
  let e35 (u0 : M) (u1 : M) : M := (t29 (M := M) (e34 u0 u1))
  let e36 (u0 : M) (u1 : M) : M := (t45 (M := M) (e34 u0 u1) (e35 u0 u1))
  let e37  : M := (t31 (M := M))
  let e38 (u0 : M) (u1 : M) : M := (t56 (M := M) (e36 u0 u1) (e37))
  let e39 (u0 : M) (u1 : M) : M := (t44 (M := M) (e38 u0 u1) (e28 u1))
  let e40 (u0 : M) (u1 : M) : M := (t29 (M := M) (e1 u0 u1))
  let e41 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e39 u0 u1) (e40 u0 u1))
  let e42 (u0 : M) : M := (t29 (M := M) (e28 u0))
  let e43 (u0 : M) : M := (t45 (M := M) (e28 u0) (e42 u0))
  let e44 (u0 : M) : M := (t56 (M := M) (e43 u0) (e37))
  let e45  : Prop := (t13 (M := M) (e37) (e6))
  let e46 (u0 : M) (u1 : M) : M := (t45 (M := M) (e37) (e39 u0 u1))
  let e47 (u0 : M) : M := (t45 (M := M) (e37) (e44 u0))
  let e48 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e46 u0 u1) (e47 u1))
  let e49 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e39 u0 u1) (e44 u1))
  let e50 (u0 : M) (u1 : M) : Prop := (t3 (e48 u0 u1) (e49 u0 u1))
  let e51 (u0 : M) : M := (t45 (M := M) (e42 u0) (e28 u0))
  let e52 (u0 : M) : Prop := (t58 (M := M) (e37) (e43 u0))
  let e53 (u0 : M) : Prop := (t10 (M := M) (e47 u0) (e43 u0))
  let e54 (u0 : M) : Prop := (t10 (M := M) (e43 u0) (e51 u0))
  let e55 (u0 : M) : Prop := (t10 (M := M) (e47 u0) (e51 u0))
  let e56 (u0 : M) : Prop := (t0 (e54 u0) (e55 u0))
  let e57 (u0 : M) (u1 : M) : Prop := (t58 (M := M) (e37) (e36 u0 u1))
  let e58 (u0 : M) (u1 : M) : M := (t45 (M := M) (e37) (e38 u0 u1))
  let e59 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e58 u0 u1) (e36 u0 u1))
  let e60 (u0 : M) : M := (t44 (M := M) (e6) u0)
  let e61 (u0 : M) : M := (t45 (M := M) u0 (e28 u0))
  let e62 (u0 : M) : M := (t45 (M := M) (e37) (e28 u0))
  let e63 (u0 : M) : M := (t44 (M := M) u0 (e37))
  let e64  : M := (t30 (M := M))
  let e65 (u0 : M) : M := (t44 (M := M) u0 (e64))
  let e66 (u0 : M) : M := (t29 (M := M) (e65 u0))
  let e67 (u0 : M) : Prop := (t10 (M := M) (e63 u0) (e66 u0))
  let e68 (u0 : M) : Prop := (t10 (M := M) (e66 u0) (e42 u0))
  let e69 (u0 : M) : Prop := (t10 (M := M) (e63 u0) (e42 u0))
  let e70 (u0 : M) : Prop := (t0 (e68 u0) (e69 u0))
  let e71 (u0 : M) : Prop := (t10 (M := M) (e65 u0) (e28 u0))
  let e72 (u0 : M) : M := (t45 (M := M) (e63 u0) (e28 u0))
  let e73 (u0 : M) : Prop := (t10 (M := M) (e72 u0) (e51 u0))
  let e74 (u0 : M) : M := (t44 (M := M) (e61 u0) (e62 u0))
  let e75 (u0 : M) (u1 : M) : M := (t44 (M := M) (e58 u0 u1) (e62 u1))
  let e76 (u0 : M) (u1 : M) : M := (t44 (M := M) u0 u1)
  let e77 (u0 : M) : M := (t44 (M := M) (e28 u0) (e6))
  let e78 (u0 : M) (u1 : M) : M := (t29 (M := M) (e76 u0 u1))
  let e79 (u0 : M) (u1 : M) : M := (t45 (M := M) (e76 u0 u1) (e78 u0 u1))
  let e80 (u0 : M) (u1 : M) : M := (t56 (M := M) (e79 u0 u1) (e37))
  let e81 (u0 : M) : M := (t44 (M := M) (e44 u0) (e6))
  let e82 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e25 u0 u1) (e81 u2))
  let e83 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t0 (e33 u0 u1 u2 u3 u4) (e82 u1 u2 u4))
  let e84 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e27 u0 x0_0)))
  let e85 (u0 : M) : Prop := (t1 (e17 u0))
  let e86 (u0 : M) : M := (t29 (M := M) u0)
  let e87 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e86 u0))
  let e88 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e87 x0_0 u0)))
  let e89 (u0 : M) : Prop := (t3 (e85 u0) (e88 u0))
  let e90 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e91 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e28 u1))
  let e92 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e13 u0) (e40 u1 u2))
  let e93 (u0 : M) (u1 : M) : M := (t44 (M := M) (e86 u0) u1)
  let e94 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e34 u1 u2) (e93 u0 u2))
  let e95 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e11 u0 u2 u3) (e87 u1 u2))
  let e96 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t2 (e95 u0 u2 u3 u4) (e90 u1 u2))
  let e97 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) (u5 : M) : Prop := (t2 (e96 u0 u1 u3 u4 u5) (e91 u2 u5))
  let e98 (u0 : M) (u1 : M) : M := (t44 (M := M) u0 (e28 u1))
  let e99 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t10 (M := M) (e39 u2 u3) (e25 u0 u1))
  let e100 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) (u5 : M) : Prop := (t0 (e97 u0 u1 u2 u3 u4 u5) (e99 u1 u2 u4 u5))
  let e101 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e102 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e16 u0 x0_0)))
  let e103 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e104  : Prop := (t9 (M := M) (fun x0_0 : M => (e9 x0_0)))
  let e105  : Prop := (t9 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => (0:M)) 1 (fun v => e103 (v 0)) := {
    formula := (literalPairExists_certificate (fun _ : Nat => (0:M))).formula
    correct := by
      intro v
      classical
      simpa [e103,e4,e2,e1,t9,t1,t8,t10] using (literalPairExists_certificate (fun _ : Nat => (0:M))).correct v
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p348 (M := M) (e0 z0) z0 (a0) (e1 z1 z2) (v0 z0)
  have v2 := fun z0 : M => fun z1 : M => p379 (M := M) (e0 z0) (fun w1 : M => (e2 z0 z1 w1)) (fun w1 : M => (e3 z1 w1)) ((fun w1 : M => v1 z0 z1 w1))
  have v3 := fun z0 : M => p379 (M := M) (e0 z0) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v2 z0 w1))
  have v4 := fun z0 : M => p8 (e7 z0)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p348 (M := M) (e7 z0) z0 (e6) (e1 z1 z2) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p379 (M := M) (e7 z0) (fun w1 : M => (e2 z0 z1 w1)) (fun w1 : M => (e8 z1 w1)) ((fun w1 : M => v5 z0 z1 w1))
  have v7 := fun z0 : M => p379 (M := M) (e7 z0) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v6 z0 w1))
  have v8 := fun z0 : M => fun z1 : M => p8 (e10 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p348 (M := M) (e10 z0 z1) z0 z1 (e1 z2 z3) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e10 z0 z1) (fun w1 : M => (e2 z0 z2 w1)) (fun w1 : M => (e11 z1 z2 w1)) ((fun w1 : M => v9 z0 z1 z2 w1))
  have v11 := fun z0 : M => fun z1 : M => p379 (M := M) (e10 z0 z1) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e12 z1 w1)) ((fun w1 : M => v10 z0 z1 w1))
  have v12 := fun z0 : M => fun z1 : M => p8 (e14 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p348 (M := M) (e14 z0 z1) z0 (e13 z1) (e1 z2 z3) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e14 z0 z1) (fun w1 : M => (e2 z0 z2 w1)) (fun w1 : M => (e15 z1 z2 w1)) ((fun w1 : M => v13 z0 z1 z2 w1))
  have v15 := fun z0 : M => fun z1 : M => p379 (M := M) (e14 z0 z1) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e16 z1 w1)) ((fun w1 : M => v14 z0 z1 w1))
  have v16 := p1270 (M := M)
  have v17 := fun z0 : M => fun z1 : M => p1244 (M := M) z0 (e6) z1 (e6)
  have v18 := fun z0 : M => fun z1 : M => p83 (e17 z0) (e18 z1) (e20 z0 z1) (v17 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p356 (M := M) (e21 z0 z1) (e1 z0 z1) (e19) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p361 (M := M) (e21 z0 z1) (e6) (e19) (e1 z0 z1) (v16) (v19 z0 z1)
  have v21 := fun z0 : M => p442 (M := M) (e17 z0) (e6) (fun w0 : M => (e8 z0 w0)) ((fun w0 : M => v20 z0 w0))
  have v22 := p444 (M := M) (e6) (fun w0 : M => (e9 w0)) ((fun w0 : M => v21 w0))
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p53 (e22 z0 z2) (e23 z1 z3)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p54 (e22 z0 z2) (e23 z1 z3)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p1243 (M := M) (e24 z0 z1 z2 z3) z0 z2 z1 z3 (v23 z0 z1 z2 z3) (v24 z0 z1 z2 z3)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p349 (M := M) (e24 z1 z2 z3 z4) (e13 z0) (e25 z1 z2) (e1 z3 z4) (v25 z1 z2 z3 z4)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => p550 (M := M) (e22 z1 z2) (fun w0 : M => (e26 z0 z1 w0)) (fun w1 : M => (e15 z0 z2 w1)) ((fun w0 : M => (fun w1 : M => v26 z0 z1 w0 z2 w1)))
  have v28 := fun z0 : M => p483 (M := M) (fun w0 : M => (e27 z0 w0)) (fun w1 : M => (e16 z0 w1)) ((fun w0 : M => (fun w1 : M => v27 z0 w0 w1)))
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p75 (e11 z0 z3 z4) (e17 z3) (e29 z1 z4) (e30 z2)
  have v30 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p740 (M := M) (e33 z0 z1 z2 z3 z4) z0 (e1 z3 z4) (v29 z0 z1 z2 z3 z4)
  have v31 := fun z0 : M => fun z1 : M => b793 (M := M) (e38 z0 z1) z1
  have v32 : (∀ z0 : M, (∀ z1 : M, (e41 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e41 z0 z1))) from v31)
  have v33 := fun z0 : M => fun z1 : M => p959 (M := M) (e37) (e39 z0 z1) (e44 z1)
  have v34 := p738 (M := M)
  have v35 := fun z0 : M => fun z1 : M => b3 (e45) (e50 z0 z1) (v33 z0 z1) (v34)
  have v36 := fun z0 : M => fun z1 : M => p832 (M := M) (e37) (e38 z0 z1) (e28 z1)
  have v37 := fun z0 : M => p342 (M := M) (e47 z0) (e43 z0) (e51 z0)
  have v38 := fun z0 : M => p1127 (M := M) (e43 z0) (e37)
  have v39 := fun z0 : M => p1251 (M := M) (e28 z0)
  have v40 := fun z0 : M => b3 (e52 z0) (e53 z0) (v38 z0) (v39 z0)
  have v41 := fun z0 : M => b3 (e53 z0) (e56 z0) (v37 z0) (v40 z0)
  have v42 := fun z0 : M => p827 (M := M) (e28 z0) (e42 z0)
  have v43 := fun z0 : M => b3 (e54 z0) (e55 z0) (v41 z0) (v42 z0)
  have v44 := fun z0 : M => fun z1 : M => p1127 (M := M) (e36 z0 z1) (e37)
  have v45 := fun z0 : M => fun z1 : M => p1251 (M := M) (e34 z0 z1)
  have v46 := fun z0 : M => fun z1 : M => b3 (e57 z0 z1) (e59 z0 z1) (v44 z0 z1) (v45 z0 z1)
  have v47 := fun z0 : M => p809 (M := M) z0
  have v48 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e11 z0 z1 z2) (e17 z1)
  have v49 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p68 (e31 z0 z3 z4) (e29 z1 z4) (e30 z2) (e17 z3) (v48 z0 z3 z4)
  have v50 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p798 (M := M) (e33 z0 z1 z2 z3 z4) z3 (e6) z4 (v49 z0 z1 z2 z3 z4)
  have v51 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p362 (M := M) (e33 z0 z1 z2 z3 z4) (e34 z3 z4) (e60 z4) z4 (v47 z4) (v50 z0 z1 z2 z3 z4)
  have v52 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p740 (M := M) (e33 z0 z1 z2 z3 z4) (e34 z3 z4) z4 (v51 z0 z1 z2 z3 z4)
  have v53 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p797 (M := M) (e33 z0 z1 z2 z3 z4) (e34 z3 z4) z4 (e35 z3 z4) (e28 z4) (v51 z0 z1 z2 z3 z4) (v52 z0 z1 z2 z3 z4)
  have v54 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p360 (M := M) (e33 z0 z1 z2 z3 z4) (e58 z3 z4) (e36 z3 z4) (e61 z4) (v46 z3 z4) (v53 z0 z1 z2 z3 z4)
  have v55 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p798 (M := M) (e33 z0 z1 z2 z3 z4) (e58 z3 z4) (e61 z4) (e62 z4) (v54 z0 z1 z2 z3 z4)
  have v56 := fun z0 : M => p833 (M := M) z0 (e37) (e28 z0)
  have v57 := fun z0 : M => p803 (M := M) (e63 z0) (e42 z0) (e28 z0)
  have v58 := fun z0 : M => p342 (M := M) (e63 z0) (e66 z0) (e42 z0)
  have v59 := fun z0 : M => b793 (M := M) z0 (e64)
  have v60 : (∀ z0 : M, (e67 z0)) := (show (∀ z0 : M, (e67 z0)) from v59)
  have v61 := fun z0 : M => b3 (e67 z0) (e70 z0) (v58 z0) (v60 z0)
  have v62 := fun z0 : M => p739 (M := M) (e65 z0) (e28 z0)
  have v63 := fun z0 : M => p813 (M := M) z0
  have v64 := fun z0 : M => b3 (e71 z0) (e68 z0) (v62 z0) (v63 z0)
  have v65 := fun z0 : M => b3 (e68 z0) (e69 z0) (v61 z0) (v64 z0)
  have v66 := fun z0 : M => b3 (e69 z0) (e73 z0) (v57 z0) (v65 z0)
  have v67 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p4 (e33 z0 z1 z2 z3 z4) (e73 z4) (v66 z4)
  have v68 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p361 (M := M) (e33 z0 z1 z2 z3 z4) (e74 z4) (e72 z4) (e51 z4) (v56 z4) (v67 z0 z1 z2 z3 z4)
  have v69 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p357 (M := M) (e33 z0 z1 z2 z3 z4) (e75 z3 z4) (e74 z4) (e51 z4) (v55 z0 z1 z2 z3 z4) (v68 z0 z1 z2 z3 z4)
  have v70 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p363 (M := M) (e33 z0 z1 z2 z3 z4) (e75 z3 z4) (e51 z4) (e47 z4) (v43 z4) (v69 z0 z1 z2 z3 z4)
  have v71 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p360 (M := M) (e33 z0 z1 z2 z3 z4) (e46 z3 z4) (e75 z3 z4) (e47 z4) (v36 z3 z4) (v70 z0 z1 z2 z3 z4)
  have v72 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p153 (e33 z0 z1 z2 z3 z4) (e48 z3 z4) (e49 z3 z4) (v35 z3 z4) (v71 z0 z1 z2 z3 z4)
  have v73 := fun z0 : M => b792 (M := M) (e44 z0)
  have v74 := fun z0 : M => b792 (M := M) (e28 z0)
  have v75 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p65 (e31 z0 z3 z4) (e29 z1 z4) (e30 z2)
  have v76 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p54 (e32 z0 z1 z3 z4) (e30 z2)
  have v77 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p796 (M := M) (e33 z0 z1 z2 z3 z4) z1 (e28 z4) z2 (e6) (v75 z0 z1 z2 z3 z4) (v76 z0 z1 z2 z3 z4)
  have v78 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p362 (M := M) (e33 z0 z1 z2 z3 z4) (e76 z1 z2) (e77 z4) (e28 z4) (v74 z4) (v77 z0 z1 z2 z3 z4)
  have v79 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p740 (M := M) (e33 z0 z1 z2 z3 z4) (e76 z1 z2) (e28 z4) (v78 z0 z1 z2 z3 z4)
  have v80 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p797 (M := M) (e33 z0 z1 z2 z3 z4) (e76 z1 z2) (e28 z4) (e78 z1 z2) (e42 z4) (v78 z0 z1 z2 z3 z4) (v79 z0 z1 z2 z3 z4)
  have v81 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p1061 (M := M) (e33 z0 z1 z2 z3 z4) (e79 z1 z2) (e43 z4) (e37) (v80 z0 z1 z2 z3 z4)
  have v82 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p796 (M := M) (e33 z0 z1 z2 z3 z4) (e80 z1 z2) (e44 z4) z2 (e6) (v81 z0 z1 z2 z3 z4) (v76 z0 z1 z2 z3 z4)
  have v83 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (e83 z0 z1 z2 z3 z4)))))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (e83 z0 z1 z2 z3 z4)))))) from v82)
  have v84 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p362 (M := M) (e33 z0 z1 z2 z3 z4) (e25 z1 z2) (e81 z4) (e44 z4) (v73 z4) (v83 z0 z1 z2 z3 z4)
  have v85 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p359 (M := M) (e33 z0 z1 z2 z3 z4) (e39 z3 z4) (e44 z4) (e25 z1 z2) (v72 z0 z1 z2 z3 z4) (v84 z0 z1 z2 z3 z4)
  have v86 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p361 (M := M) (e33 z0 z1 z2 z3 z4) (e40 z3 z4) (e39 z3 z4) (e25 z1 z2) (v32 z3 z4) (v85 z0 z1 z2 z3 z4)
  have v87 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p357 (M := M) (e33 z0 z1 z2 z3 z4) (e13 z0) (e40 z3 z4) (e25 z1 z2) (v30 z0 z1 z2 z3 z4) (v86 z0 z1 z2 z3 z4)
  have v88 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p442 (M := M) (e32 z0 z1 z2 z3) (e6) (fun w0 : M => (e26 z0 z1 w0)) ((fun w0 : M => v87 z0 z1 w0 z2 z3))
  have v89 := fun z0 : M => fun z1 : M => fun z2 : M => p442 (M := M) (e31 z0 z1 z2) (e28 z2) (fun w0 : M => (e27 z0 w0)) ((fun w0 : M => v88 z0 w0 z1 z2))
  have v90 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e11 z0 z1 z2) (e17 z1) (e84 z0) (v89 z0 z1 z2)
  have v91 := fun z0 : M => p744 (M := M) z0
  have v92 : (∀ z0 : M, (e89 z0)) := (show (∀ z0 : M, (e89 z0)) from v91)
  have v93 := fun z0 : M => fun z1 : M => fun z2 : M => p739 (M := M) z0 (e1 z1 z2)
  have v94 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p69 (e11 z0 z4 z5) (e87 z3 z4) (e90 z1 z3) (e91 z2 z5) (e92 z0 z4 z5) (v93 z0 z4 z5)
  have v95 := fun z0 : M => fun z1 : M => p812 (M := M) z0 z1
  have v96 := fun z0 : M => fun z1 : M => fun z2 : M => p799 (M := M) z1 (e86 z0) z2
  have v97 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p63 (e11 z0 z2 z3) (e87 z1 z2) (e94 z1 z2 z3) (v96 z1 z2 z3)
  have v98 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p68 (e95 z0 z3 z4 z5) (e90 z1 z3) (e91 z2 z5) (e94 z3 z4 z5) (v97 z0 z3 z4 z5)
  have v99 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p362 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e34 z4 z5) (e93 z3 z5) (e98 z3 z5) (v95 z3 z5) (v98 z0 z1 z2 z3 z4 z5)
  have v100 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p65 (e95 z0 z3 z4 z5) (e90 z1 z3) (e91 z2 z5)
  have v101 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p54 (e96 z0 z1 z3 z4 z5) (e91 z2 z5)
  have v102 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p796 (M := M) (e97 z0 z1 z2 z3 z4 z5) z1 z3 z2 (e28 z5) (v100 z0 z1 z2 z3 z4 z5) (v101 z0 z1 z2 z3 z4 z5)
  have v103 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p359 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e34 z4 z5) (e98 z3 z5) (e76 z1 z2) (v99 z0 z1 z2 z3 z4 z5) (v102 z0 z1 z2 z3 z4 z5)
  have v104 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p740 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e34 z4 z5) (e76 z1 z2) (v103 z0 z1 z2 z3 z4 z5)
  have v105 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p797 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e34 z4 z5) (e76 z1 z2) (e35 z4 z5) (e78 z1 z2) (v103 z0 z1 z2 z3 z4 z5) (v104 z0 z1 z2 z3 z4 z5)
  have v106 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p1061 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e36 z4 z5) (e79 z1 z2) (e37) (v105 z0 z1 z2 z3 z4 z5)
  have v107 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p356 (M := M) (e97 z0 z1 z2 z3 z4 z5) z2 (e28 z5) (v101 z0 z1 z2 z3 z4 z5)
  have v108 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p796 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e38 z4 z5) (e80 z1 z2) (e28 z5) z2 (v106 z0 z1 z2 z3 z4 z5) (v107 z0 z1 z2 z3 z4 z5)
  have v109 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (∀ z5 : M, (e100 z0 z1 z2 z3 z4 z5))))))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (∀ z5 : M, (e100 z0 z1 z2 z3 z4 z5))))))) from v108)
  have v110 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p361 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e40 z4 z5) (e39 z4 z5) (e25 z1 z2) (v32 z4 z5) (v109 z0 z1 z2 z3 z4 z5)
  have v111 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => fun z5 : M => p357 (M := M) (e97 z0 z1 z2 z3 z4 z5) (e13 z0) (e40 z4 z5) (e25 z1 z2) (v94 z0 z1 z2 z3 z4 z5) (v110 z0 z1 z2 z3 z4 z5)
  have v112 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p442 (M := M) (e96 z0 z1 z2 z3 z4) (e28 z4) (fun w0 : M => (e26 z0 z1 w0)) ((fun w0 : M => v111 z0 z1 w0 z2 z3 z4))
  have v113 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p442 (M := M) (e95 z0 z1 z2 z3) z1 (fun w0 : M => (e27 z0 w0)) ((fun w0 : M => v112 z0 w0 z1 z2 z3))
  have v114 := fun z0 : M => fun z1 : M => fun z2 : M => p425 (M := M) (e11 z0 z1 z2) (fun w0 : M => (e87 w0 z1)) (e84 z0) ((fun w0 : M => v113 z0 w0 z1 z2))
  have v115 := fun z0 : M => fun z1 : M => fun z2 : M => p161 (e11 z0 z1 z2) (e85 z1) (e88 z1) (e84 z0) (v92 z1) (v114 z0 z1 z2)
  have v116 := fun z0 : M => fun z1 : M => fun z2 : M => p43 (e11 z0 z1 z2) (e17 z1) (e84 z0) (v90 z0 z1 z2) (v115 z0 z1 z2)
  have v117 := fun z0 : M => fun z1 : M => p339 (M := M) (fun w0 : M => (e11 z0 z1 w0)) (e84 z0) ((fun w0 : M => v116 z0 z1 w0))
  have v118 := fun z0 : M => p339 (M := M) (fun w0 : M => (e12 z0 w0)) (e84 z0) ((fun w0 : M => v117 z0 w0))
  have v119 := fun z0 : M => p153 (e101 z0) (e84 z0) (e102 z0) (v28 z0) (v118 z0)
  have v120 := p741 (M := M) (fun _ : Nat => (0:M)) (fun w1 : M => (a0)) (fun w0 : M => (e103 w0)) (fun w1 : M => (e104)) (fun w1 : M => (e105)) (fun w1 : M => (e101 w1)) (fun w1 : M => (e102 w1)) certificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v22)) ((fun w1 : M => v119 w1)) 0
  exact v120
-- Actual MMB 1272 splitpr
theorem p1277 (a0 : M) (a1 : M)  : (t10 (M := M) (t64 (M := M) (t63 (M := M) (a0) (a1))) (a0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a0) u0)
  let e1 (u0 : M) : Prop := (t10 (M := M) (a1) u0)
  let e2 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0) (e1 u1))
  let e3  : M := (t63 (M := M) (a0) (a1))
  let e4 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e3) (e4 u0 u1))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e7 (u0 : M) : M := (t63 (M := M) u0 (a1))
  let e8 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e9 (u0 : M) : Prop := (t10 (M := M) (e3) (e7 u0))
  let e10 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e5 u0 x0_0)))
  let e11  : Prop := (t6)
  let e12 (u0 : M) : Prop := (t3 (e10 u0) (e6 u0))
  let e14  : Prop := (t10 (M := M) ((show M from (t64 (M := M) (e3)))) (a0))
  let e15  : Prop := (t0 (e11) (e14))
  have v0 := fun z0 : M => fun z1 : M => p1253 (M := M) (a0) z0 (a1) z1
  have v1 := fun z0 : M => fun z1 : M => p53 (e0 z0) (e1 z1)
  have v2 := fun z0 : M => fun z1 : M => p356 (M := M) (e2 z0 z1) (a0) z0 (v1 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p155 (e5 z0 z1) (e2 z0 z1) (e6 z0) (v0 z0 z1) (v2 z0 z1)
  have v4 := fun z0 : M => p339 (M := M) (fun w0 : M => (e5 z0 w0)) (e6 z0) ((fun w0 : M => v3 z0 w0))
  have v5 := fun z0 : M => p1246 (M := M) z0 (a0) (a1)
  have v6 := fun z0 : M => p356 (M := M) (e6 z0) (e7 z0) (e3) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p1248 (M := M) z0 z1 (a1)
  have v8 := fun z0 : M => fun z1 : M => p349 (M := M) (e8 z1) (e3) (e4 z0 z1) (e7 z0) (v7 z0 z1)
  have v9 := fun z0 : M => p445 (M := M) (a1) (fun w0 : M => (e5 z0 w0)) (e9 z0) ((fun w0 : M => v8 z0 w0))
  have v10 := fun z0 : M => p11 (e6 z0) (e9 z0) (e10 z0) (v6 z0) (v9 z0)
  have v11 := fun z0 : M => p112 (e10 z0) (e6 z0) (v4 z0) (v10 z0)
  have v12 := fun z0 : M => p4 (e11) (e12 z0) (v11 z0)
  have v13 := p751 (M := M) (e11) (a0) (fun w2 : M => (e10 w2)) ((fun w2 : M => v12 w2))
  have v14 : (e15) := (show (e15) from v13)
  have v15 := p318 (e14) (v14)
  exact v15
-- Actual MMB 1278 sndpr
theorem p1278 (a0 : M) (a1 : M)  : (t10 (M := M) (t65 (M := M) (t63 (M := M) (a0) (a1))) (a1)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a0) u0)
  let e1 (u0 : M) : Prop := (t10 (M := M) (a1) u0)
  let e2 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0) (e1 u1))
  let e3  : M := (t63 (M := M) (a0) (a1))
  let e4 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e3) (e4 u0 u1))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e7 (u0 : M) : M := (t63 (M := M) (a0) u0)
  let e8 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e9 (u0 : M) : Prop := (t10 (M := M) (e3) (e7 u0))
  let e10 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e5 x0_0 u0)))
  let e11  : Prop := (t6)
  let e12 (u0 : M) : Prop := (t3 (e10 u0) (e6 u0))
  let e14  : Prop := (t10 (M := M) ((show M from (t65 (M := M) (e3)))) (a1))
  let e15  : Prop := (t0 (e11) (e14))
  have v0 := fun z0 : M => fun z1 : M => p1253 (M := M) (a0) z0 (a1) z1
  have v1 := fun z0 : M => fun z1 : M => p54 (e0 z0) (e1 z1)
  have v2 := fun z0 : M => fun z1 : M => p356 (M := M) (e2 z0 z1) (a1) z1 (v1 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p155 (e5 z0 z1) (e2 z0 z1) (e6 z1) (v0 z0 z1) (v2 z0 z1)
  have v4 := fun z0 : M => p339 (M := M) (fun w0 : M => (e5 w0 z0)) (e6 z0) ((fun w0 : M => v3 w0 z0))
  have v5 := fun z0 : M => p1248 (M := M) (a0) z0 (a1)
  have v6 := fun z0 : M => p356 (M := M) (e6 z0) (e7 z0) (e3) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p1246 (M := M) z0 (a0) z1
  have v8 := fun z0 : M => fun z1 : M => p349 (M := M) (e8 z0) (e3) (e4 z0 z1) (e7 z1) (v7 z0 z1)
  have v9 := fun z0 : M => p445 (M := M) (a0) (fun w0 : M => (e5 w0 z0)) (e9 z0) ((fun w0 : M => v8 w0 z0))
  have v10 := fun z0 : M => p11 (e6 z0) (e9 z0) (e10 z0) (v6 z0) (v9 z0)
  have v11 := fun z0 : M => p112 (e10 z0) (e6 z0) (v4 z0) (v10 z0)
  have v12 := fun z0 : M => p4 (e11) (e12 z0) (v11 z0)
  have v13 := p751 (M := M) (e11) (a1) (fun w2 : M => (e10 w2)) ((fun w2 : M => v12 w2))
  have v14 : (e15) := (show (e15) from v13)
  have v15 := p318 (e14) (v14)
  exact v15
-- Actual MMB 1279 fstsnd
theorem p1279 (a0 : M)  : (t10 (M := M) (t63 (M := M) (t64 (M := M) (a0)) (t65 (M := M) (a0))) (a0)) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (a0) (e0 u0 u1))
  let e2  : M := (t64 (M := M) (a0))
  let e3 (u0 : M) (u1 : M) : M := (t64 (M := M) (e0 u0 u1))
  let e4  : M := (t65 (M := M) (a0))
  let e5 (u0 : M) (u1 : M) : M := (t65 (M := M) (e0 u0 u1))
  let e6  : M := (t63 (M := M) (e2) (e4))
  let e7  : Prop := (t10 (M := M) (e6) (a0))
  let e8 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  have v0 := fun z0 : M => fun z1 : M => p1277 (M := M) z0 z1
  have v1 := fun z0 : M => fun z1 : M => p1267 (M := M) (a0) (e0 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => p362 (M := M) (e1 z0 z1) (e2) (e3 z0 z1) z0 (v0 z0 z1) (v1 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p1278 (M := M) z0 z1
  have v4 := fun z0 : M => fun z1 : M => p1269 (M := M) (a0) (e0 z0 z1)
  have v5 := fun z0 : M => fun z1 : M => p362 (M := M) (e1 z0 z1) (e4) (e5 z0 z1) z1 (v3 z0 z1) (v4 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => p1243 (M := M) (e1 z0 z1) (e2) z0 (e4) z1 (v2 z0 z1) (v5 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p8 (e1 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p359 (M := M) (e1 z0 z1) (e6) (e0 z0 z1) (a0) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => p339 (M := M) (fun w0 : M => (e1 z0 w0)) (e7) ((fun w0 : M => v8 z0 w0))
  have v10 := p339 (M := M) (fun w0 : M => (e8 w0)) (e7) ((fun w0 : M => v9 w0))
  have v11 := p1271 (M := M) (a0)
  have v12 := b3 ((show Prop from (t9 (M := M) (fun x0_0 : M => (e8 x0_0))))) (e7) (v10) (v11)
  exact v12
-- Actual MMB 1280 fstleid
theorem p1282 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t3 (t17 (M := M) (a0) (a1)) (t8 (M := M) (fun x1_0 : M => (t8 (M := M) (fun x2_0 : M => (t3 (t16 (M := M) (t63 (M := M) x1_0 x2_0) (a0)) (t16 (M := M) (t63 (M := M) x1_0 x2_0) (a1)))))))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e5 (u0 : M) : Prop := (t3 (e3 u0) (e4 u0))
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u1 u2) (e5 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0)))
  let e10 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a0))
  let e11 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a1))
  let e12 (u0 : M) (u1 : M) : Prop := (t3 (e10 u0 u1) (e11 u0 u1))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e14  : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 u1 x0_0)))
  let e16 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 u0 x0_0)))
  let e17 (u0 : M) : Prop := (t0 (e16 u0) (e5 u0))
  let e18 (u0 : M) : Prop := (t3 (e17 u0) (e5 u0))
  let e19 (u0 : M) : Prop := (t3 (e17 u0) (e8 u0))
  let e20 (u0 : M) : Prop := (t3 (e5 u0) (e8 u0))
  let e21 (u0 : M) : Prop := (t0 (e19 u0) (e20 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (e5 u0))
  let e23 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e22 u0 x0_0)))
  let e24 (u0 : M) : Prop := (t3 (e17 u0) (e23 u0))
  let e25 (u0 : M) : Prop := (t3 (e23 u0) (e8 u0))
  let e26 (u0 : M) : Prop := (t0 (e25 u0) (e19 u0))
  let e27  : Prop := (t3 (e0) (e9))
  let e31 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e36 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0 u0 u1)))
  let e37 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e36 u0 x0_0)))
  let e38 (u0 : M) : Prop := (t3 (e31 u0) (e37 u0))
  let e39 (u0 : M) : Prop := (t3 (e37 u0) (e13 u0))
  let e40 (u0 : M) : Prop := (t3 (e31 u0) (e13 u0))
  let e41 (u0 : M) : Prop := (t0 (e39 u0) (e40 u0))
  have v0 := p149 (e0) (e9) (e14)
  have v1 := fun z0 : M => p151 (e5 z0) (e17 z0) (e8 z0)
  have v2 := fun z0 : M => p287 (e16 z0) (e5 z0)
  have v3 := fun z0 : M => p1271 (M := M) z0
  have v4 := fun z0 : M => ((v2 z0) (v3 z0))
  have v5 := fun z0 : M => ((v1 z0) (v4 z0))
  have v6 := fun z0 : M => p149 (e17 z0) (e23 z0) (e8 z0)
  have v7 := fun z0 : M => p426 (M := M) (fun w0 : M => (e15 z0 w0)) (e5 z0)
  have v8 := fun z0 : M => ((v6 z0) (v7 z0))
  have v9 := fun z0 : M => fun z1 : M => p426 (M := M) (fun w0 : M => (e2 z0 z1 w0)) (e5 z0)
  have v10 := fun z0 : M => p367 (M := M) (fun w0 : M => (e22 z0 w0)) (fun w0 : M => (e7 z0 w0)) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => ((v8 z0) (v10 z0))
  have v12 := fun z0 : M => ((v5 z0) (v11 z0))
  have v13 := p367 (M := M) (fun w0 : M => (e5 w0)) (fun w0 : M => (e8 w0)) ((fun w0 : M => v12 w0))
  have v14 : (e27) := (show (e27) from v13)
  have v15 := ((v0) (v14))
  have v16 := p149 (e9) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e31 x0_0))))) (e14)
  have v17 := p373 (M := M) (fun w0 : M => (fun w1 : M => (e7 w0 w1)))
  have v18 := ((v16) (v17))
  have v19 := fun z0 : M => p149 (e31 z0) (e37 z0) (e13 z0)
  have v20 := fun z0 : M => p373 (M := M) (fun w0 : M => (fun w1 : M => (e6 w0 z0 w1)))
  have v21 := fun z0 : M => ((v19 z0) (v20 z0))
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a0) z0 (e1 z1 z2)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a1) z0 (e1 z1 z2)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => p233 (e2 z0 z1 z2) (e3 z0) (e10 z1 z2) (e4 z0) (e11 z1 z2) (v22 z0 z1 z2) (v23 z0 z1 z2)
  have v25 := fun z0 : M => fun z1 : M => p541 (M := M) (e1 z0 z1) (fun w0 : M => (e5 w0)) (e12 z0 z1) ((fun w0 : M => v24 w0 z0 z1))
  have v26 := fun z0 : M => p367 (M := M) (fun w0 : M => (e36 z0 w0)) (fun w0 : M => (e12 z0 w0)) ((fun w0 : M => v25 z0 w0))
  have v27 := fun z0 : M => ((v21 z0) (v26 z0))
  have v28 := p367 (M := M) (fun w0 : M => (e31 w0)) (fun w0 : M => (e13 w0)) ((fun w0 : M => v27 w0))
  have v29 := ((v18) (v28))
  have v30 := ((v15) (v29))
  exact v30
-- Actual MMB 1283 eqrd2
theorem p1283 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (t0 (a2) (t3 (t16 (M := M) (t63 (M := M) z0 z1) (a0)) (t16 (M := M) (t63 (M := M) z0 z1) (a1))))))) : (t0 (a2) (t17 (M := M) (a0) (a1))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a0))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u0 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  have v0 := p1282 (M := M) (a0) (a1)
  have v1 := fun z0 : M => p338 (M := M) (a2) (fun w0 : M => (e3 z0 w0)) ((fun w0 : M => h0 z0 w0))
  have v2 := p338 (M := M) (a2) (fun w0 : M => (e4 w0)) ((fun w0 : M => v1 w0))
  have v3 := p154 (a2) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e4 x0_0))))) ((show Prop from (t17 (M := M) (a0) (a1)))) (v0) (v2)
  exact v3
-- Actual MMB 1284 eqri2
theorem p1285 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t3 (t18 (M := M) (a0) (a1)) (t8 (M := M) (fun x1_0 : M => (t8 (M := M) (fun x2_0 : M => (t0 (t16 (M := M) (t63 (M := M) x1_0 x2_0) (a0)) (t16 (M := M) (t63 (M := M) x1_0 x2_0) (a1)))))))) := by
  let e0  : Prop := (t18 (M := M) (a0) (a1))
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e5 (u0 : M) : Prop := (t0 (e3 u0) (e4 u0))
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u1 u2) (e5 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0)))
  let e10 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a0))
  let e11 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e10 u0 u1) (e11 u0 u1))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e14  : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 u1 x0_0)))
  let e16 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 u0 x0_0)))
  let e17 (u0 : M) : Prop := (t0 (e16 u0) (e5 u0))
  let e18 (u0 : M) : Prop := (t3 (e17 u0) (e5 u0))
  let e19 (u0 : M) : Prop := (t3 (e17 u0) (e8 u0))
  let e20 (u0 : M) : Prop := (t3 (e5 u0) (e8 u0))
  let e21 (u0 : M) : Prop := (t0 (e19 u0) (e20 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (e5 u0))
  let e23 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e22 u0 x0_0)))
  let e24 (u0 : M) : Prop := (t3 (e17 u0) (e23 u0))
  let e25 (u0 : M) : Prop := (t3 (e23 u0) (e8 u0))
  let e26 (u0 : M) : Prop := (t0 (e25 u0) (e19 u0))
  let e27  : Prop := (t3 (e0) (e9))
  let e31 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e36 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0 u0 u1)))
  let e37 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e36 u0 x0_0)))
  let e38 (u0 : M) : Prop := (t3 (e31 u0) (e37 u0))
  let e39 (u0 : M) : Prop := (t3 (e37 u0) (e13 u0))
  let e40 (u0 : M) : Prop := (t3 (e31 u0) (e13 u0))
  let e41 (u0 : M) : Prop := (t0 (e39 u0) (e40 u0))
  have v0 := p149 (e0) (e9) (e14)
  have v1 := fun z0 : M => p151 (e5 z0) (e17 z0) (e8 z0)
  have v2 := fun z0 : M => p287 (e16 z0) (e5 z0)
  have v3 := fun z0 : M => p1271 (M := M) z0
  have v4 := fun z0 : M => ((v2 z0) (v3 z0))
  have v5 := fun z0 : M => ((v1 z0) (v4 z0))
  have v6 := fun z0 : M => p149 (e17 z0) (e23 z0) (e8 z0)
  have v7 := fun z0 : M => p426 (M := M) (fun w0 : M => (e15 z0 w0)) (e5 z0)
  have v8 := fun z0 : M => ((v6 z0) (v7 z0))
  have v9 := fun z0 : M => fun z1 : M => p426 (M := M) (fun w0 : M => (e2 z0 z1 w0)) (e5 z0)
  have v10 := fun z0 : M => p367 (M := M) (fun w0 : M => (e22 z0 w0)) (fun w0 : M => (e7 z0 w0)) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => ((v8 z0) (v10 z0))
  have v12 := fun z0 : M => ((v5 z0) (v11 z0))
  have v13 := p367 (M := M) (fun w0 : M => (e5 w0)) (fun w0 : M => (e8 w0)) ((fun w0 : M => v12 w0))
  have v14 : (e27) := (show (e27) from v13)
  have v15 := ((v0) (v14))
  have v16 := p149 (e9) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e31 x0_0))))) (e14)
  have v17 := p373 (M := M) (fun w0 : M => (fun w1 : M => (e7 w0 w1)))
  have v18 := ((v16) (v17))
  have v19 := fun z0 : M => p149 (e31 z0) (e37 z0) (e13 z0)
  have v20 := fun z0 : M => p373 (M := M) (fun w0 : M => (fun w1 : M => (e6 w0 z0 w1)))
  have v21 := fun z0 : M => ((v19 z0) (v20 z0))
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a0) z0 (e1 z1 z2)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a1) z0 (e1 z1 z2)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e2 z0 z1 z2) (e3 z0) (e10 z1 z2) (e4 z0) (e11 z1 z2) (v22 z0 z1 z2) (v23 z0 z1 z2)
  have v25 := fun z0 : M => fun z1 : M => p541 (M := M) (e1 z0 z1) (fun w0 : M => (e5 w0)) (e12 z0 z1) ((fun w0 : M => v24 w0 z0 z1))
  have v26 := fun z0 : M => p367 (M := M) (fun w0 : M => (e36 z0 w0)) (fun w0 : M => (e12 z0 w0)) ((fun w0 : M => v25 z0 w0))
  have v27 := fun z0 : M => ((v21 z0) (v26 z0))
  have v28 := p367 (M := M) (fun w0 : M => (e31 w0)) (fun w0 : M => (e13 w0)) ((fun w0 : M => v27 w0))
  have v29 := ((v18) (v28))
  have v30 := ((v15) (v29))
  exact v30
-- Actual MMB 1286 ssrd2
theorem p1294 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t68 (M := M) (a1)) (t68 (M := M) (a2)))) := by
  let e5  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t68 (M := M) (a1)))) ((show M from (t68 (M := M) (a2))))))))
  have v0 := p1268 (M := M) (a0) (a1) (a2) (h0)
  have v1 := p1266 (M := M) (a0) ((show M from (t65 (M := M) (a1)))) ((show M from (t65 (M := M) (a2)))) (v0)
  have v2 : (e5) := (show (e5) from v1)
  exact v2
-- Actual MMB 1295 pi21eq
theorem p1296 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t69 (M := M) (a1)) (t69 (M := M) (a2)))) := by
  let e5  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t69 (M := M) (a1)))) ((show M from (t69 (M := M) (a2))))))))
  have v0 := p1268 (M := M) (a0) (a1) (a2) (h0)
  have v1 := p1268 (M := M) (a0) ((show M from (t65 (M := M) (a1)))) ((show M from (t65 (M := M) (a2)))) (v0)
  have v2 : (e5) := (show (e5) from v1)
  exact v2
-- Actual MMB 1297 pi22eq
theorem p1304 (a0 : M) (a1 : M) (a2 : M)  : (t10 (M := M) (t68 (M := M) (t63 (M := M) (a0) (t63 (M := M) (a1) (a2)))) (a1)) := by
  let e0  : M := (t63 (M := M) (a1) (a2))
  let e1  : M := (t63 (M := M) (a0) (e0))
  let e2  : M := (t68 (M := M) (e1))
  let e3  : M := (t64 (M := M) (e0))
  let e4  : M := (t65 (M := M) (e1))
  let e7  : Prop := (t0 ((show Prop from (t10 (M := M) (e4) (e0)))) ((show Prop from (t10 (M := M) (e2) (e3)))))
  have v0 := p342 (M := M) (e2) (e3) (a1)
  have v1 := p1267 (M := M) (e4) (e0)
  have v2 : (e7) := (show (e7) from v1)
  have v3 := p1278 (M := M) (a0) (e0)
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1277 (M := M) (a1) (a2)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 1305 pi22pr
theorem p1305 (a0 : M) (a1 : M) (a2 : M)  : (t10 (M := M) (t69 (M := M) (t63 (M := M) (a0) (t63 (M := M) (a1) (a2)))) (a2)) := by
  let e0  : M := (t63 (M := M) (a1) (a2))
  let e1  : M := (t63 (M := M) (a0) (e0))
  let e2  : M := (t69 (M := M) (e1))
  let e3  : M := (t65 (M := M) (e0))
  let e4  : M := (t65 (M := M) (e1))
  let e7  : Prop := (t0 ((show Prop from (t10 (M := M) (e4) (e0)))) ((show Prop from (t10 (M := M) (e2) (e3)))))
  have v0 := p342 (M := M) (e2) (e3) (a2)
  have v1 := p1269 (M := M) (e4) (e0)
  have v2 : (e7) := (show (e7) from v1)
  have v3 := p1278 (M := M) (a0) (e0)
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1278 (M := M) (a1) (a2)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 1306 pi221pr
theorem p1308 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t3 (t72 (M := M) (a1)) (t72 (M := M) (a2)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a1))
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a2))
  let e4 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1))
  let e6 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a2))
  let e7 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u2) (e4 u1 u2))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e3 u0 u2) (e4 u1 u2))
  let e9 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e5 u0 u1) (e7 u0 u1 u2))
  let e10 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e6 u0 u1) (e8 u0 u1 u2))
  let e11 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e9 u0 u1 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e10 u0 u1 x0_0)))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e11 u0 x0_0)))
  let e14 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e18  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t72 (M := M) (a1)))) ((show Prop from (t72 (M := M) (a2))))))))
  have v0 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e0 z0 z1) (a1) (a2) (h0)
  have v1 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e1 z0 z1) (a1) (a2) (h0)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (a0) (e2 z0 z2) (e3 z0 z2) (e4 z1 z2) (v1 z0 z2)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (a0) (e5 z0 z1) (e6 z0 z1) (e7 z0 z1 z2) (e8 z0 z1 z2) (v0 z0 z1) (v2 z0 z1 z2)
  have v4 := fun z0 : M => fun z1 : M => p371 (M := M) (a0) (fun w1 : M => (e9 z0 z1 w1)) (fun w1 : M => (e10 z0 z1 w1)) ((fun w1 : M => v3 z0 z1 w1))
  have v5 := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e11 z0 w1)) (fun w1 : M => (e12 z0 w1)) ((fun w1 : M => v4 z0 w1))
  have v6 := p371 (M := M) (a0) (fun w1 : M => (e13 w1)) (fun w1 : M => (e14 w1)) ((fun w1 : M => v5 w1))
  have v7 : (e18) := (show (e18) from v6)
  exact v7
-- Actual MMB 1309 isfeq
theorem p1309 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t17 (M := M) (a0) (a1)) (t3 (t72 (M := M) (a0)) (t72 (M := M) (a1)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1308 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 1310 nfisf
theorem p1311 (a0 : (M → Prop)) (a1 : Prop) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a1) (t72 (M := M) (a0)))) (h1 : (t0 (a1) (t16 (M := M) (t63 (M := M) (a2) (a3)) (a0)))) (h2 : (t0 (a1) (t16 (M := M) (t63 (M := M) (a2) (a4)) (a0)))) : (t0 (a1) (t10 (M := M) (a3) (a4))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a4))
  let e3 (u0 : M) : Prop := (t2 (a1) (e0 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t2 (e3 u0) (e1 u1))
  let e5 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e4 u0 u1) (e2 u2))
  let e6 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e7  : M := (t63 (M := M) (a2) (a3))
  let e8 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e9  : M := (t63 (M := M) (a2) (a4))
  let e10 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e8 u0 u1) (a0))
  let e11  : Prop := (t16 (M := M) (e9) (a0))
  let e12 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e13  : Prop := (t10 (M := M) (a3) (a4))
  let e14 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e6 u0 u1) (a0))
  let e15  : Prop := (t16 (M := M) (e7) (a0))
  let e16 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e10 u0 u2) (e12 u1 u2))
  let e17  : Prop := (t0 (e11) (e13))
  let e18 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e14 u0 u1) (e16 u0 u1 u2))
  let e19  : Prop := (t0 (e15) (e17))
  let e20 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e18 u0 u1 x0_0)))
  let e21 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e20 u0 x0_0)))
  let e22  : Prop := (t72 (M := M) (a0))
  let e24  : Prop := (t0 (a1) ((show Prop from (t0 (e22) (e19)))))
  have v0 := fun z0 : M => fun z1 : M => fun z2 : M => p74 (a1) (e0 z0) (e1 z1) (e2 z2)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e3 z0) (e1 z1) (e2 z2)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => p1243 (M := M) (e5 z0 z1 z2) z0 (a2) z1 (a3) (v0 z0 z1 z2) (v1 z0 z1 z2)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p574 (M := M) (e5 z0 z1 z2) (e6 z0 z1) (e7) (a0) (v2 z0 z1 z2)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e4 z0 z1) (e2 z2)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p1243 (M := M) (e5 z0 z1 z2) z0 (a2) z2 (a4) (v0 z0 z1 z2) (v4 z0 z1 z2)
  have v6 := fun z0 : M => fun z1 : M => fun z2 : M => p574 (M := M) (e5 z0 z1 z2) (e8 z0 z2) (e9) (a0) (v5 z0 z1 z2)
  have v7 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (e5 z0 z1 z2) z1 (a3) z2 (a4) (v1 z0 z1 z2) (v4 z0 z1 z2)
  have v8 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e5 z0 z1 z2) (e10 z0 z2) (e11) (e12 z1 z2) (e13) (v6 z0 z1 z2) (v7 z0 z1 z2)
  have v9 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e5 z0 z1 z2) (e14 z0 z1) (e15) (e16 z0 z1 z2) (e17) (v3 z0 z1 z2) (v8 z0 z1 z2)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => p106 (e5 z0 z1 z2) (e18 z0 z1 z2) (e19) (v9 z0 z1 z2)
  have v11 := fun z0 : M => fun z1 : M => p448 (M := M) (e19) (e4 z0 z1) (a4) (fun w1 : M => (e18 z0 z1 w1)) ((fun w1 : M => v10 z0 z1 w1))
  have v12 := fun z0 : M => p448 (M := M) (e19) (e3 z0) (a3) (fun w1 : M => (e20 z0 w1)) ((fun w1 : M => v11 z0 w1))
  have v13 := p448 (M := M) (e19) (a1) (a2) (fun w1 : M => (e21 w1)) ((fun w1 : M => v12 w1))
  have v14 : (e24) := (show (e24) from v13)
  have v15 := p6 (a1) (e22) (e19) (h0) (v14)
  have v16 := p6 (a1) (e15) (e17) (h1) (v15)
  have v17 := p6 (a1) (e11) (e13) (h2) (v16)
  exact v17
-- Actual MMB 1312 isfbd
theorem p1312 (a0 : (M → Prop)) (a1 : Prop) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a1) (t72 (M := M) (a0)))) (h1 : (t0 (a1) (t16 (M := M) (t63 (M := M) (a2) (a3)) (a0)))) : (t0 (a1) (t3 (t16 (M := M) (t63 (M := M) (a2) (a4)) (a0)) (t10 (M := M) (a3) (a4)))) := by
  let e0  : M := (t63 (M := M) (a2) (a4))
  let e1  : Prop := (t16 (M := M) (e0) (a0))
  let e3  : M := (t63 (M := M) (a2) (a3))
  let e4  : Prop := (t16 (M := M) (e3) (a0))
  let e6  : Prop := (t10 (M := M) (a3) (a4))
  let e8  : Prop := (t2 (a1) (e6))
  have v0 := p62 (a1) (e1) ((show Prop from (t72 (M := M) (a0)))) (h0)
  have v1 := p62 (a1) (e1) (e4) (h1)
  have v2 := p54 (a1) (e1)
  have v3 := p1311 (M := M) (a0) ((show Prop from (t2 (a1) (e1)))) (a2) (a3) (a4) (v0) (v1) (v2)
  have v4 := p1248 (M := M) (a2) (a3) (a4)
  have v5 := p63 (a1) (e6) ((show Prop from (t10 (M := M) (e3) (e0)))) (v4)
  have v6 := p574 (M := M) (e8) (e3) (e0) (a0) (v5)
  have v7 := p62 (a1) (e6) (e4) (h1)
  have v8 := p119 (e8) (e4) (e1) (v6) (v7)
  have v9 := p114 (a1) (e1) (e6) (v3) (v8)
  exact v9
-- Actual MMB 1313 isfss
theorem p1313 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t18 (M := M) (a0) (a1)) (t0 (t72 (M := M) (a1)) (t72 (M := M) (a0)))) := by
  let e0  : Prop := (t18 (M := M) (a0) (a1))
  let e1  : Prop := (t72 (M := M) (a1))
  let e2 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (a0))
  let e4 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e4 u0 u1) (a0))
  let e6  : Prop := (t2 (e0) (e1))
  let e7 (u0 : M) (u1 : M) : Prop := (t2 (e6) (e3 u0 u1))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e7 u0 u1) (e5 u0 u2))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e10 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e5 u0 u2) (e9 u1 u2))
  let e11 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e3 u0 u1) (e10 u0 u1 u2))
  let e12 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e11 u0 u1 x0_0)))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e14  : Prop := (t72 (M := M) (a0))
  let e15  : Prop := (t0 (e6) (e14))
  have v0 := fun z0 : M => fun z1 : M => fun z2 : M => p74 (e0) (e1) (e3 z0 z1) (e5 z0 z2)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p75 (e0) (e1) (e3 z0 z1) (e5 z0 z2)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e6) (e3 z0 z1) (e5 z0 z2)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p608 (M := M) (a0) (a1) (e8 z0 z1 z2) (e2 z0 z1) (v1 z0 z1 z2) (v2 z0 z1 z2)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e7 z0 z1) (e5 z0 z2)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p608 (M := M) (a0) (a1) (e8 z0 z1 z2) (e4 z0 z2) (v1 z0 z1 z2) (v4 z0 z1 z2)
  have v6 := fun z0 : M => fun z1 : M => fun z2 : M => p1311 (M := M) (a1) (e8 z0 z1 z2) z0 z1 z2 (v0 z0 z1 z2) (v3 z0 z1 z2) (v5 z0 z1 z2)
  have v7 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e7 z0 z1) (e5 z0 z2) (e9 z1 z2) (v6 z0 z1 z2)
  have v8 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e6) (e3 z0 z1) (e10 z0 z1 z2) (v7 z0 z1 z2)
  have v9 := fun z0 : M => fun z1 : M => p338 (M := M) (e6) (fun w0 : M => (e11 z0 z1 w0)) ((fun w0 : M => v8 z0 z1 w0))
  have v10 := fun z0 : M => p338 (M := M) (e6) (fun w0 : M => (e12 z0 w0)) ((fun w0 : M => v9 z0 w0))
  have v11 := p338 (M := M) (e6) (fun w0 : M => (e13 w0)) ((fun w0 : M => v10 w0))
  have v12 : (e15) := (show (e15) from v11)
  have v13 := p84 (e0) (e1) (e14) (v12)
  exact v13
-- Actual MMB 1314 sabeqd
theorem p1314 (a0 : Prop) (a2 : M → (M → Prop)) (a3 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (a0) (t17 (M := M) (a2 z0) (a3 z0))))) : (t0 (a0) (t17 (M := M) (t73 (M := M) (fun x2_0 : M => (a2 x2_0))) (t73 (M := M) (fun x2_0 : M => (a3 x2_0))))) := by
  let e0 (u0 : M) : M := (t64 (M := M) u0)
  let e1 (u0 : M) : M := (t65 (M := M) u0)
  let e2 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a2 x0_1)))
  let e3 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a3 x0_1)))
  let e4 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e2 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e3 u0))
  let e9  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t73 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show (M → Prop) from (t73 (M := M) (fun x0_0 : M => (a3 x0_0)))))))))
  have v0 := fun z0 : M => p710 (M := M) (a0) (fun w1 : M => (e0 z0)) (fun w1 : M => (a2 w1)) (fun w1 : M => (a3 w1)) ((fun w1 : M => h0 w1)) 0
  have v1 := fun z0 : M => p575 (M := M) (a0) (e1 z0) (e2 z0) (e3 z0) (v0 z0)
  have v2 := p584 (M := M) (a0) (fun w1 : M => (e4 w1)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v1 w1))
  have v3 : (e9) := (show (e9) from v2)
  exact v3
-- Actual MMB 1315 nfsab
theorem p1321 (a0 : M) (a1 : M) (a3 : M → (M → Prop))  : (t3 (t16 (M := M) (t63 (M := M) (a0) (a1)) (t73 (M := M) (fun x2_0 : M => (a3 x2_0)))) (t16 (M := M) (a1) (t25 (M := M) (a0) (fun x2_1 : M => (a3 x2_1))))) := by
  let e0  : M := (t63 (M := M) (a0) (a1))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e2 (u0 : M) : M := (t65 (M := M) u0)
  let e4 (u0 : M) : M := (t64 (M := M) u0)
  let e6 (u0 : M) : (M → Prop) := (t25 (M := M) (e4 u0) (fun x0_1 : M => (a3 x0_1)))
  let e7  : (M → Prop) := (t25 (M := M) (a0) (fun x0_1 : M => (a3 x0_1)))
  let e8 (u0 : M) : Prop := (t16 (M := M) (e2 u0) (e6 u0))
  let e9  : Prop := (t16 (M := M) (a1) (e7))
  let e12  : Prop := (t3 ((show Prop from (t16 (M := M) (e0) ((show (M → Prop) from (t73 (M := M) (fun x0_0 : M => (a3 x0_0)))))))) (e9))
  have v0 := p1278 (M := M) (a0) (a1)
  have v1 := fun z0 : M => p1269 (M := M) z0 (e0)
  have v2 := fun z0 : M => p362 (M := M) (e1 z0) (e2 z0) ((show M from (t65 (M := M) (e0)))) (a1) (v0) (v1 z0)
  have v3 := p1277 (M := M) (a0) (a1)
  have v4 := fun z0 : M => p1267 (M := M) z0 (e0)
  have v5 := fun z0 : M => p362 (M := M) (e1 z0) (e4 z0) ((show M from (t64 (M := M) (e0)))) (a0) (v3) (v4 z0)
  have v6 := fun z0 : M => p709 (M := M) (e1 z0) (e4 z0) (a0) (fun w1 : M => (a3 w1)) (v5 z0)
  have v7 := fun z0 : M => p576 (M := M) (e1 z0) (e2 z0) (a1) (e6 z0) (e7) (v2 z0) (v6 z0)
  have v8 := p593 (M := M) (e0) (fun w0 : M => (e8 w0)) (e9) ((fun w0 : M => v7 w0))
  have v9 : (e12) := (show (e12) from v8)
  exact v9
-- Actual MMB 1322 elsab
theorem p1323 (a0 : Prop) (a1 : M) (a2 : M) (a3 : Prop) (a5 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (t2 (a0) (t10 (M := M) z0 (a1))) (t3 (t16 (M := M) (a2) (a5 z0)) (a3))))) : (t0 (a0) (t3 (t16 (M := M) (t63 (M := M) (a1) (a2)) (t73 (M := M) (fun x3_0 : M => (a5 x3_0)))) (a3))) := by
  let e0  : (M → Prop) := (t25 (M := M) (a1) (fun x0_1 : M => (a5 x0_1)))
  let e1  : Prop := (t16 (M := M) (a2) (e0))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t17 (M := M) (a5 u0) (e0))
  let e4 (u0 : M) : Prop := (t2 (a0) (e2 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) (a2) (a5 u0))
  let e6  : Prop := (t3 (e1) (a3))
  have v0 := p1321 (M := M) (a1) (a2) (fun w2 : M => (a5 w2))
  have v1 := b330 (M := M) (a1)
  have v2 := p405 (M := M) (a0)
  have v3 := p706 (M := M) (a1) (fun w0 : M => (a5 w0))
  have v4 := p677 (M := M) (a2) (fun w0 : M => (e0)) (v3)
  have v5 := p405 (M := M) (a3)
  have v6 := p415 (M := M) (fun w0 : M => (e1)) (fun w0 : M => (a3)) (v4) (v5)
  have v7 := fun z0 : M => p704 (M := M) (a1) (fun w0 : M => (a5 w0)) z0
  have v8 := fun z0 : M => p63 (a0) (e2 z0) (e3 z0) (v7 z0)
  have v9 := fun z0 : M => p575 (M := M) (e4 z0) (a2) (a5 z0) (e0) (v8 z0)
  have v10 := fun z0 : M => p147 (e4 z0) (e1) (e5 z0) (a3) (v9 z0) (h0 z0)
  have v11 := fun z0 : M => p84 (a0) (e2 z0) (e6) (v10 z0)
  have v12 := p421 (M := M) (fun w0 : M => (a0)) (fun w0 : M => (e2 w0)) (fun w0 : M => (e6)) (v2) (v6) ((fun w0 : M => v11 w0)) 0
  have v13 := p7 (a0) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e2 x0_0))))) (e6) (v1) (v12)
  have v14 := p157 (a0) ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a1) (a2)))) ((show (M → Prop) from (t73 (M := M) (fun x0_0 : M => (a5 x0_0)))))))) (e1) (a3) (v0) (v13)
  exact v14
-- Actual MMB 1324 elsabe
theorem p1324 (a0 : M) (a1 : M) (a2 : Prop) (a4 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a0)) (t3 (t16 (M := M) (a1) (a4 z0)) (a2))))) : (t3 (t16 (M := M) (t63 (M := M) (a0) (a1)) (t73 (M := M) (fun x2_0 : M => (a4 x2_0)))) (a2)) := by
  let e0  : Prop := (t6)
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e2 (u0 : M) : Prop := (t16 (M := M) (a1) (a4 u0))
  let e3 (u0 : M) : Prop := (t3 (e2 u0) (a2))
  have v0 := fun z0 : M => p63 (e0) (e1 z0) (e3 z0) (h0 z0)
  have v1 := p1323 (M := M) (e0) (a0) (a1) (a2) (fun w4 : M => (a4 w4)) ((fun w4 : M => v0 w4))
  have v2 := p318 ((show Prop from (t3 ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a0) (a1)))) ((show (M → Prop) from (t73 (M := M) (fun x0_0 : M => (a4 x0_0)))))))) (a2)))) (v1)
  exact v2
-- Actual MMB 1325 eexsabd
theorem p1329 (a0 : Prop) (a2 : M → (M → Prop)) (a3 : M → (M → Prop)) (a4 : M → (M → Prop)) (a5 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (a0) (t17 (M := M) (a2 z0) (a3 z0))))) (h1 : (∀ z0 : M, (t0 (a0) (t17 (M := M) (a4 z0) (a5 z0))))) : (∀ z0 : M, (t0 (a0) (t17 (M := M) (t74 (M := M) (a2 z0) (fun x2_0 : M => (a4 x2_0))) (t74 (M := M) (a3 z0) (fun x2_0 : M => (a5 x2_0)))))) := by
  let e0 (u0 : M) : M := (t64 (M := M) u0)
  let e1 (u0 : M) : M := (t65 (M := M) u0)
  let e2 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a4 x0_1)))
  let e3 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a5 x0_1)))
  let e4 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0) (a2 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0) (a3 u1))
  let e6 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e2 u0))
  let e7 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e3 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t2 (e4 u0 u1) (e6 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t2 (e5 u0 u1) (e7 u0))
  let e10 (u0 : M) : (M → Prop) := (t74 (M := M) (a2 u0) (fun x0_0 : M => (a4 x0_0)))
  let e11 (u0 : M) : (M → Prop) := (t74 (M := M) (a3 u0) (fun x0_0 : M => (a5 x0_0)))
  let e12 (u0 : M) : Prop := (t17 (M := M) (e10 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t0 (a0) (e12 u0))
  have v0 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e0 z0) (a2 z1) (a3 z1) (h0 z1)
  have v1 := fun z0 : M => p710 (M := M) (a0) (fun w1 : M => (e0 z0)) (fun w1 : M => (a4 w1)) (fun w1 : M => (a5 w1)) ((fun w1 : M => h1 w1)) 0
  have v2 := fun z0 : M => p575 (M := M) (a0) (e1 z0) (e2 z0) (e3 z0) (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p196 (a0) (e4 z0 z1) (e5 z0 z1) (e6 z0) (e7 z0) (v0 z0 z1) (v2 z0)
  have v4 := fun z0 : M => p584 (M := M) (a0) (fun w1 : M => (e8 w1 z0)) (fun w1 : M => (e9 w1 z0)) ((fun w1 : M => v3 w1 z0))
  have v5 : (∀ z0 : M, (e13 z0)) := (show (∀ z0 : M, (e13 z0)) from v4)
  exact v5
-- Actual MMB 1330 xabeq1d
theorem p1332 (a2 : M → M → (M → Prop)) (a3 : M → M → (M → Prop)) (h0 : (∀ z0 : M, (t23 (M := M) (fun x0_0 : M => (a2 z0 x0_0))))) (h1 : (∀ z0 : M, (t23 (M := M) (fun x0_0 : M => (a3 z0 x0_0))))) : (∀ z0 : M, (t23 (M := M) (fun x0_0 : M => (t74 (M := M) (a2 z0 x0_0) (fun x1_0 : M => (a3 x1_0 x0_0)))))) := by
  let e0 (u0 : M) : M := (t64 (M := M) u0)
  let e1 (u0 : M) : M := (t65 (M := M) u0)
  let e2 (u0 : M) (u1 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a3 x0_1 u1)))
  let e3 (u0 : M) (u1 : M) (u2 : M) : Prop := (t16 (M := M) (e0 u0) (a2 u1 u2))
  let e4 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0) (e2 u0 u1))
  let e5 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e3 u0 u1 u2) (e4 u0 u2))
  let e6 (u0 : M) (u1 : M) : (M → Prop) := (t74 (M := M) (a2 u0 u1) (fun x0_0 : M => (a3 x0_0 u1)))
  let e7 (u0 : M) : Prop := (t23 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  have v0 := fun z0 : M => fun z1 : M => p677 (M := M) (e0 z0) (fun w0 : M => (a2 z1 w0)) (h0 z1)
  have v1 := fun z0 : M => p708 (M := M) (e0 z0) (fun w0 : M => (fun w1 : M => (a3 w1 w0))) ((fun w1 : M => h1 w1))
  have v2 := fun z0 : M => p677 (M := M) (e1 z0) (fun w0 : M => (e2 z0 w0)) (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p413 (M := M) (fun w0 : M => (e3 z0 z1 w0)) (fun w0 : M => (e4 z0 w0)) (v0 z0 z1) (v2 z0)
  have v4 := fun z0 : M => p685 (M := M) (fun w0 : M => (fun w1 : M => (e5 w1 z0 w0))) ((fun w1 : M => v3 w1 z0))
  have v5 : (∀ z0 : M, (e7 z0)) := (show (∀ z0 : M, (e7 z0)) from v4)
  exact v5
-- Actual MMB 1333 nfxab1
theorem p1336 (a0 : (M → Prop)) (a1 : M) (a2 : M) (a4 : M → (M → Prop))  : (t3 (t16 (M := M) (t63 (M := M) (a1) (a2)) (t74 (M := M) (a0) (fun x2_0 : M => (a4 x2_0)))) (t2 (t16 (M := M) (a1) (a0)) (t16 (M := M) (a2) (t25 (M := M) (a1) (fun x3_1 : M => (a4 x3_1)))))) := by
  let e0  : M := (t63 (M := M) (a1) (a2))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e2 (u0 : M) : M := (t64 (M := M) u0)
  let e4 (u0 : M) : M := (t65 (M := M) u0)
  let e6 (u0 : M) : (M → Prop) := (t25 (M := M) (e2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e7  : (M → Prop) := (t25 (M := M) (a1) (fun x0_1 : M => (a4 x0_1)))
  let e8 (u0 : M) : Prop := (t16 (M := M) (e2 u0) (a0))
  let e9  : Prop := (t16 (M := M) (a1) (a0))
  let e10 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e6 u0))
  let e11  : Prop := (t16 (M := M) (a2) (e7))
  let e12 (u0 : M) : Prop := (t2 (e8 u0) (e10 u0))
  let e13  : Prop := (t2 (e9) (e11))
  let e16  : Prop := (t3 ((show Prop from (t16 (M := M) (e0) ((show (M → Prop) from (t74 (M := M) (a0) (fun x0_0 : M => (a4 x0_0)))))))) (e13))
  have v0 := p1277 (M := M) (a1) (a2)
  have v1 := fun z0 : M => p1267 (M := M) z0 (e0)
  have v2 := fun z0 : M => p362 (M := M) (e1 z0) (e2 z0) ((show M from (t64 (M := M) (e0)))) (a1) (v0) (v1 z0)
  have v3 := fun z0 : M => p574 (M := M) (e1 z0) (e2 z0) (a1) (a0) (v2 z0)
  have v4 := p1278 (M := M) (a1) (a2)
  have v5 := fun z0 : M => p1269 (M := M) z0 (e0)
  have v6 := fun z0 : M => p362 (M := M) (e1 z0) (e4 z0) ((show M from (t65 (M := M) (e0)))) (a2) (v4) (v5 z0)
  have v7 := fun z0 : M => p709 (M := M) (e1 z0) (e2 z0) (a1) (fun w1 : M => (a4 w1)) (v2 z0)
  have v8 := fun z0 : M => p576 (M := M) (e1 z0) (e4 z0) (a2) (e6 z0) (e7) (v6 z0) (v7 z0)
  have v9 := fun z0 : M => p196 (e1 z0) (e8 z0) (e9) (e10 z0) (e11) (v3 z0) (v8 z0)
  have v10 := p593 (M := M) (e0) (fun w0 : M => (e12 w0)) (e13) ((fun w0 : M => v9 w0))
  have v11 : (e16) := (show (e16) from v10)
  exact v11
-- Actual MMB 1337 elxab
theorem p1337 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M) (a3 : M) (a5 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a2)) (t17 (M := M) (a5 z0) (a1))))) : (t3 (t16 (M := M) (t63 (M := M) (a2) (a3)) (t74 (M := M) (a0) (fun x2_0 : M => (a5 x2_0)))) (t2 (t16 (M := M) (a2) (a0)) (t16 (M := M) (a3) (a1)))) := by
  let e3  : Prop := (t16 (M := M) (a2) (a0))
  let e4  : (M → Prop) := (t25 (M := M) (a2) (fun x0_1 : M => (a5 x0_1)))
  let e5  : Prop := (t16 (M := M) (a3) (e4))
  let e7  : Prop := (t16 (M := M) (a3) (a1))
  have v0 := p149 ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a2) (a3)))) ((show (M → Prop) from (t74 (M := M) (a0) (fun x0_0 : M => (a5 x0_0)))))))) ((show Prop from (t2 (e3) (e5)))) ((show Prop from (t2 (e3) (e7))))
  have v1 := p1336 (M := M) (a0) (a2) (a3) (fun w3 : M => (a5 w3))
  have v2 := ((v0) (v1))
  have v3 := p573 (M := M) (e4) (a1) (a3)
  have v4 := p716 (M := M) (a2) (fun w0 : M => (a5 w0)) (a1) ((fun w0 : M => h0 w0))
  have v5 := ((v3) (v4))
  have v6 := p204 (e3) (e5) (e7) (v5)
  have v7 := ((v2) (v6))
  exact v7
-- Actual MMB 1338 elxabed
theorem p1343 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) : (t0 (a0) (t17 (M := M) (t75 (M := M) (a1) (a3)) (t75 (M := M) (a2) (a4)))) := by
  let e3  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t75 (M := M) (a1) (a3)))) ((show (M → Prop) from (t75 (M := M) (a2) (a4))))))))
  have v0 := p1329 (M := M) (a0) (fun w1 : M => (a1)) (fun w1 : M => (a2)) (fun w1 : M => (a3)) (fun w1 : M => (a4)) ((fun w1 : M => h0)) ((fun w1 : M => h1)) 0
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 1344 xpeq
theorem p1345 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t17 (M := M) (t75 (M := M) (a1) (a3)) (t75 (M := M) (a2) (a3)))) := by
  have v0 := p562 (M := M) (a0) (a3)
  have v1 := p1343 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1346 xpeq1
theorem p1349 (a1 : M → (M → Prop)) (a2 : M → (M → Prop)) (h0 : (t23 (M := M) (fun x0_0 : M => (a1 x0_0)))) (h1 : (t23 (M := M) (fun x0_0 : M => (a2 x0_0)))) : (t23 (M := M) (fun x0_0 : M => (t75 (M := M) (a1 x0_0) (a2 x0_0)))) := by
  let e0 (u0 : M) : (M → Prop) := (t75 (M := M) (a1 u0) (a2 u0))
  let e1  : Prop := (t23 (M := M) (fun x0_0 : M => (e0 x0_0)))
  have v0 := p1332 (M := M) (fun w0 : M => (fun w1 : M => (a1 w1))) (fun w0 : M => (fun w1 : M => (a2 w1))) ((fun w0 : M => h0)) ((fun w0 : M => h1)) 0
  have v1 : (e1) := (show (e1) from v0)
  exact v1
-- Actual MMB 1350 prelxp
theorem p1350 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M) (a3 : M)  : (t3 (t16 (M := M) (t63 (M := M) (a2) (a3)) (t75 (M := M) (a0) (a1))) (t2 (t16 (M := M) (a2) (a0)) (t16 (M := M) (a3) (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e7  : Prop := (t3 ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (a2) (a3)))) ((show (M → Prop) from (t75 (M := M) (a0) (a1))))))) ((show Prop from (t2 ((show Prop from (t16 (M := M) (a2) (a0)))) ((show Prop from (t16 (M := M) (a3) (a1))))))))
  have v0 := fun z0 : M => p562 (M := M) (e0 z0) (a1)
  have v1 := p1337 (M := M) (a0) (a1) (a2) (a3) (fun w4 : M => (a1)) ((fun w4 : M => v0 w4))
  have v2 : (e7) := (show (e7) from v1)
  exact v2
-- Actual MMB 1351 elxp
theorem p1351 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t3 (t16 (M := M) (a2) (t75 (M := M) (a0) (a1))) (t2 (t16 (M := M) (t64 (M := M) (a2)) (a0)) (t16 (M := M) (t65 (M := M) (a2)) (a1)))) := by
  let e0  : (M → Prop) := (t75 (M := M) (a0) (a1))
  let e2  : M := (t64 (M := M) (a2))
  let e3  : M := (t65 (M := M) (a2))
  let e4  : M := (t63 (M := M) (e2) (e3))
  have v0 := p151 ((show Prop from (t16 (M := M) (a2) (e0)))) ((show Prop from (t16 (M := M) (e4) (e0)))) ((show Prop from (t2 ((show Prop from (t16 (M := M) (e2) (a0)))) ((show Prop from (t16 (M := M) (e3) (a1)))))))
  have v1 := p572 (M := M) (e0) (e4) (a2)
  have v2 := p1279 (M := M) (a2)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p1350 (M := M) (a0) (a1) (e2) (e3)
  have v6 := ((v4) (v5))
  exact v6
-- Actual MMB 1352 xpvv
theorem p1361 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t0 (t16 (M := M) (a2) (t75 (M := M) (a0) (a1))) (t16 (M := M) (t64 (M := M) (a2)) (a0))) := by
  let e1  : Prop := (t16 (M := M) ((show M from (t64 (M := M) (a2)))) (a0))
  let e3  : Prop := (t16 (M := M) ((show M from (t65 (M := M) (a2)))) (a1))
  have v0 := p1351 (M := M) (a0) (a1) (a2)
  have v1 := p53 (e1) (e3)
  have v2 := p155 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t75 (M := M) (a0) (a1))))))) ((show Prop from (t2 (e1) (e3)))) (e1) (v0) (v1)
  exact v2
-- Actual MMB 1362 xpsnd
theorem p1376 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t17 (M := M) (t76 (M := M) (a1)) (t76 (M := M) (a2)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a2))
  let e3 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e4 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e8  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t76 (M := M) (a1)))) ((show (M → Prop) from (t76 (M := M) (a2))))))))
  have v0 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e0 z0 z1) (a1) (a2) (h0)
  have v1 := fun z0 : M => p379 (M := M) (a0) (fun w1 : M => (e1 z0 w1)) (fun w1 : M => (e2 z0 w1)) ((fun w1 : M => v0 z0 w1))
  have v2 := p584 (M := M) (a0) (fun w1 : M => (e3 w1)) (fun w1 : M => (e4 w1)) ((fun w1 : M => v1 w1))
  have v3 : (e8) := (show (e8) from v2)
  exact v3
-- Actual MMB 1377 dmeq
theorem p1377 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t17 (M := M) (a0) (a1)) (t17 (M := M) (t76 (M := M) (a0)) (t76 (M := M) (a1)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1376 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 1378 rneqd
theorem p1388 (a0 : (M → Prop)) (a1 : M)  : (t3 (t16 (M := M) (a1) (t76 (M := M) (a0))) (t9 (M := M) (fun x1_0 : M => (t16 (M := M) (t63 (M := M) (a1) x1_0) (a0))))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a0))
  let e4 (u0 : M) : Prop := (t16 (M := M) (e2 u0) (a0))
  let e5 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e6  : Prop := (t9 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e9  : Prop := (t3 ((show Prop from (t16 (M := M) (a1) ((show (M → Prop) from (t76 (M := M) (a0))))))) (e6))
  have v0 := fun z0 : M => fun z1 : M => p1246 (M := M) z0 (a1) z1
  have v1 := fun z0 : M => fun z1 : M => p574 (M := M) (e0 z0) (e1 z0 z1) (e2 z1) (a0) (v0 z0 z1)
  have v2 := fun z0 : M => p379 (M := M) (e0 z0) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e4 w1)) ((fun w1 : M => v1 z0 w1))
  have v3 := p593 (M := M) (a1) (fun w0 : M => (e5 w0)) (e6) ((fun w0 : M => v2 w0))
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 1389 elrn
theorem p1390 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t0 (t16 (M := M) (t63 (M := M) (a1) (a2)) (a0)) (t16 (M := M) (a1) (t76 (M := M) (a0)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e2  : M := (t63 (M := M) (a1) (a2))
  let e3 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (a0))
  let e4  : Prop := (t16 (M := M) (e2) (a0))
  have v0 := p1388 (M := M) (a0) (a1)
  have v1 := fun z0 : M => p1248 (M := M) (a1) z0 (a2)
  have v2 := fun z0 : M => p574 (M := M) (e0 z0) (e1 z0) (e2) (a0) (v1 z0)
  have v3 := p445 (M := M) (a2) (fun w0 : M => (e3 w0)) (e4) ((fun w0 : M => v2 w0))
  have v4 := p154 (e4) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e3 x0_0))))) ((show Prop from (t16 (M := M) (a1) ((show (M → Prop) from (t76 (M := M) (a0))))))) (v0) (v3)
  exact v4
-- Actual MMB 1391 prelrn
theorem p1398 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t3 (t18 (M := M) (t76 (M := M) (a1)) (a0)) (t18 (M := M) (a1) (t75 (M := M) (a0) (t22 (M := M))))) := by
  let e0  : (M → Prop) := (t76 (M := M) (a1))
  let e1  : Prop := (t18 (M := M) (e0) (a0))
  let e2 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (a1))
  let e4  : (M → Prop) := (t22 (M := M))
  let e5  : (M → Prop) := (t75 (M := M) (a0) (e4))
  let e6 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (e5))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0 u1) (e6 u0 u1))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0)))
  let e11 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e12 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e13 (u0 : M) : Prop := (t0 (e11 u0) (e12 u0))
  let e14 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e15 (u0 : M) : Prop := (t0 (e14 u0) (e12 u0))
  let e16 (u0 : M) : Prop := (t3 (e13 u0) (e15 u0))
  let e17 (u0 : M) : Prop := (t3 (e15 u0) (e8 u0))
  let e18 (u0 : M) : Prop := (t3 (e13 u0) (e8 u0))
  let e19 (u0 : M) : Prop := (t0 (e17 u0) (e18 u0))
  let e20 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0 u1) (e12 u0))
  let e21 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e20 u0 x0_0)))
  let e22 (u0 : M) : Prop := (t3 (e15 u0) (e21 u0))
  let e23 (u0 : M) : Prop := (t3 (e8 u0) (e21 u0))
  let e24 (u0 : M) : Prop := (t0 (e23 u0) (e17 u0))
  let e25 (u0 : M) : Prop := (t16 (M := M) u0 (e4))
  let e26 (u0 : M) (u1 : M) : Prop := (t2 (e12 u0) (e25 u1))
  let e27 (u0 : M) (u1 : M) : Prop := (t3 (e6 u0 u1) (e26 u0 u1))
  let e28 (u0 : M) (u1 : M) : Prop := (t3 (e26 u0 u1) (e12 u0))
  let e29 (u0 : M) (u1 : M) : Prop := (t3 (e6 u0 u1) (e12 u0))
  let e30 (u0 : M) (u1 : M) : Prop := (t0 (e28 u0 u1) (e29 u0 u1))
  let e31  : Prop := (t3 (e1) (e9))
  have v0 := p152 (e1) (e9) ((show Prop from (t18 (M := M) (a1) (e5))))
  have v1 := fun z0 : M => p149 (e13 z0) (e15 z0) (e8 z0)
  have v2 := fun z0 : M => p1388 (M := M) (a1) z0
  have v3 := fun z0 : M => p193 (e11 z0) (e14 z0) (e12 z0) (v2 z0)
  have v4 := fun z0 : M => ((v1 z0) (v3 z0))
  have v5 := fun z0 : M => p152 (e15 z0) (e21 z0) (e8 z0)
  have v6 := fun z0 : M => p426 (M := M) (fun w0 : M => (e3 z0 w0)) (e12 z0)
  have v7 := fun z0 : M => ((v5 z0) (v6 z0))
  have v8 := fun z0 : M => fun z1 : M => p149 (e6 z0 z1) (e26 z0 z1) (e12 z0)
  have v9 := fun z0 : M => fun z1 : M => p1350 (M := M) (a0) (e4) z0 z1
  have v10 := fun z0 : M => fun z1 : M => ((v8 z0 z1) (v9 z0 z1))
  have v11 := fun z0 : M => fun z1 : M => p182 (e12 z0) (e25 z1)
  have v12 := fun z0 : M => p663 (M := M) z0
  have v13 := fun z0 : M => fun z1 : M => ((v11 z0 z1) (v12 z1))
  have v14 := fun z0 : M => fun z1 : M => ((v10 z0 z1) (v13 z0 z1))
  have v15 := fun z0 : M => fun z1 : M => p194 (e3 z0 z1) (e6 z0 z1) (e12 z0) (v14 z0 z1)
  have v16 := fun z0 : M => p367 (M := M) (fun w0 : M => (e7 z0 w0)) (fun w0 : M => (e20 z0 w0)) ((fun w0 : M => v15 z0 w0))
  have v17 := fun z0 : M => ((v7 z0) (v16 z0))
  have v18 := fun z0 : M => ((v4 z0) (v17 z0))
  have v19 := p367 (M := M) (fun w0 : M => (e13 w0)) (fun w0 : M => (e8 w0)) ((fun w0 : M => v18 w0))
  have v20 : (e31) := (show (e31) from v19)
  have v21 := ((v0) (v20))
  have v22 := p1285 (M := M) (a1) (e5)
  have v23 := ((v21) (v22))
  exact v23
-- Actual MMB 1399 ssrn
theorem p1416 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) : (t0 (a0) (t17 (M := M) (t81 (M := M) (a1) (a3)) (t81 (M := M) (a2) (a4)))) := by
  let e0  : (M → Prop) := (t22 (M := M))
  let e6  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t81 (M := M) (a1) (a3)))) ((show (M → Prop) from (t81 (M := M) (a2) (a4))))))))
  have v0 := p1345 (M := M) (a0) (a3) (a4) (e0) (h1)
  have v1 := p616 (M := M) (a0) (a1) (a2) ((show (M → Prop) from (t75 (M := M) (a3) (e0)))) ((show (M → Prop) from (t75 (M := M) (a4) (e0)))) (h0) (v0)
  have v2 : (e6) := (show (e6) from v1)
  exact v2
-- Actual MMB 1417 reseq
theorem p1418 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t17 (M := M) (t81 (M := M) (a1) (a3)) (t81 (M := M) (a2) (a3)))) := by
  have v0 := p562 (M := M) (a0) (a3)
  have v1 := p1416 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1419 reseq1
theorem p1419 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (t0 (t17 (M := M) (a0) (a1)) (t17 (M := M) (t81 (M := M) (a0) (a2)) (t81 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1418 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1420 reseq2d
theorem p1420 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a2) (a3)))) : (t0 (a0) (t17 (M := M) (t81 (M := M) (a1) (a2)) (t81 (M := M) (a1) (a3)))) := by
  have v0 := p562 (M := M) (a0) (a1)
  have v1 := p1416 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1421 reseq2
theorem p1421 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (t0 (t17 (M := M) (a1) (a2)) (t17 (M := M) (t81 (M := M) (a0) (a1)) (t81 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t17 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p1420 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1422 nfres
theorem p1422 (a1 : M → (M → Prop)) (a2 : M → (M → Prop)) (h0 : (t23 (M := M) (fun x0_0 : M => (a1 x0_0)))) (h1 : (t23 (M := M) (fun x0_0 : M => (a2 x0_0)))) : (t23 (M := M) (fun x0_0 : M => (t81 (M := M) (a1 x0_0) (a2 x0_0)))) := by
  let e0  : (M → Prop) := (t22 (M := M))
  let e1 (u0 : M) : (M → Prop) := (t75 (M := M) (a2 u0) (e0))
  let e2 (u0 : M) : (M → Prop) := (t81 (M := M) (a1 u0) (a2 u0))
  let e3  : Prop := (t23 (M := M) (fun x0_0 : M => (e2 x0_0)))
  have v0 := p673 (M := M) (e0)
  have v1 := p1349 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (e0)) (h1) (v0)
  have v2 := p688 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e1 w0)) (h0) (v1)
  have v3 : (e3) := (show (e3) from v2)
  exact v3
-- Actual MMB 1423 elres
theorem p1423 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t3 (t16 (M := M) (a2) (t81 (M := M) (a0) (a1))) (t2 (t16 (M := M) (a2) (a0)) (t16 (M := M) (t64 (M := M) (a2)) (a1)))) := by
  let e1  : Prop := (t16 (M := M) (a2) ((show (M → Prop) from (t81 (M := M) (a0) (a1)))))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e3  : (M → Prop) := (t22 (M := M))
  let e4  : (M → Prop) := (t75 (M := M) (a1) (e3))
  let e5  : Prop := (t16 (M := M) (a2) (e4))
  let e6  : Prop := (t2 (e2) (e5))
  let e8  : Prop := (t16 (M := M) ((show M from (t64 (M := M) (a2)))) (a1))
  let e10  : Prop := (t3 (e1) (e6))
  let e14  : M := (t65 (M := M) (a2))
  let e15  : Prop := (t16 (M := M) (e14) (e3))
  have v0 := p149 (e1) (e6) ((show Prop from (t2 (e2) (e8))))
  have v1 := p622 (M := M) (a0) (e4) (a2)
  have v2 : (e10) := (show (e10) from v1)
  have v3 := ((v0) (v2))
  have v4 := p149 (e5) ((show Prop from (t2 (e8) (e15)))) (e8)
  have v5 := p1351 (M := M) (a1) (e3) (a2)
  have v6 := ((v4) (v5))
  have v7 := p182 (e8) (e15)
  have v8 := p663 (M := M) (e14)
  have v9 := ((v7) (v8))
  have v10 := ((v6) (v9))
  have v11 := p204 (e2) (e5) (e8) (v10)
  have v12 := ((v3) (v11))
  exact v12
-- Actual MMB 1424 prelres
theorem p1424 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M) (a3 : M)  : (t3 (t16 (M := M) (t63 (M := M) (a2) (a3)) (t81 (M := M) (a0) (a1))) (t2 (t16 (M := M) (t63 (M := M) (a2) (a3)) (a0)) (t16 (M := M) (a2) (a1)))) := by
  let e0  : M := (t63 (M := M) (a2) (a3))
  let e3  : Prop := (t16 (M := M) (e0) (a0))
  let e4  : M := (t64 (M := M) (e0))
  let e5  : Prop := (t16 (M := M) (e4) (a1))
  let e7  : Prop := (t16 (M := M) (a2) (a1))
  have v0 := p149 ((show Prop from (t16 (M := M) (e0) ((show (M → Prop) from (t81 (M := M) (a0) (a1))))))) ((show Prop from (t2 (e3) (e5)))) ((show Prop from (t2 (e3) (e7))))
  have v1 := p1423 (M := M) (a0) (a1) (e0)
  have v2 := ((v0) (v1))
  have v3 := p572 (M := M) (a1) (e4) (a2)
  have v4 := p1277 (M := M) (a2) (a3)
  have v5 := ((v3) (v4))
  have v6 := p204 (e3) (e5) (e7) (v5)
  have v7 := ((v2) (v6))
  exact v7
-- Actual MMB 1425 resss
theorem p1425 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t18 (M := M) (t81 (M := M) (a0) (a1)) (a0)) := by
  let e3  : Prop := (t18 (M := M) ((show (M → Prop) from (t81 (M := M) (a0) (a1)))) (a0))
  have v0 := p625 (M := M) (a0) ((show (M → Prop) from (t75 (M := M) (a1) ((show (M → Prop) from (t22 (M := M)))))))
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 1426 resv
theorem p1427 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t49 (M := M) (a1)) (t49 (M := M) (t81 (M := M) (a1) (a0)))) := by
  let e0  : (M → Prop) := (t81 (M := M) (a1) (a0))
  have v0 := p972 (M := M) (e0) (a1)
  have v1 := p1425 (M := M) (a1) (a0)
  have v2 := b3 ((show Prop from (t18 (M := M) (e0) (a1)))) ((show Prop from (t0 ((show Prop from (t49 (M := M) (a1)))) ((show Prop from (t49 (M := M) (e0))))))) (v0) (v1)
  exact v2
-- Actual MMB 1428 resisf
theorem p1428 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t72 (M := M) (a1)) (t72 (M := M) (t81 (M := M) (a1) (a0)))) := by
  let e0  : (M → Prop) := (t81 (M := M) (a1) (a0))
  have v0 := p1313 (M := M) (e0) (a1)
  have v1 := p1425 (M := M) (a1) (a0)
  have v2 := b3 ((show Prop from (t18 (M := M) (e0) (a1)))) ((show Prop from (t0 ((show Prop from (t72 (M := M) (a1)))) ((show Prop from (t72 (M := M) (e0))))))) (v0) (v1)
  exact v2
-- Actual MMB 1429 dmres
theorem p1429 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t17 (M := M) (t76 (M := M) (t81 (M := M) (a1) (a0))) (t19 (M := M) (t76 (M := M) (a1)) (a0))) := by
  let e0  : (M → Prop) := (t81 (M := M) (a1) (a0))
  let e1  : (M → Prop) := (t76 (M := M) (e0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e3 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e4 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e3 u0 u1) (e0))
  let e5 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e6  : (M → Prop) := (t76 (M := M) (a1))
  let e7  : (M → Prop) := (t19 (M := M) (e6) (a0))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (e7))
  let e9 (u0 : M) : Prop := (t3 (e2 u0) (e5 u0))
  let e10 (u0 : M) : Prop := (t3 (e5 u0) (e8 u0))
  let e11 (u0 : M) : Prop := (t3 (e2 u0) (e8 u0))
  let e12 (u0 : M) : Prop := (t0 (e10 u0) (e11 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e3 u0 u1) (a1))
  let e14 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e15 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e14 u0))
  let e16 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 u0 x0_0)))
  let e17 (u0 : M) : Prop := (t3 (e5 u0) (e16 u0))
  let e18 (u0 : M) : Prop := (t3 (e8 u0) (e16 u0))
  let e19 (u0 : M) : Prop := (t0 (e18 u0) (e10 u0))
  let e20 (u0 : M) : Prop := (t16 (M := M) u0 (e6))
  let e21 (u0 : M) : Prop := (t2 (e20 u0) (e14 u0))
  let e22 (u0 : M) : Prop := (t3 (e8 u0) (e21 u0))
  let e23 (u0 : M) : Prop := (t3 (e21 u0) (e16 u0))
  let e24 (u0 : M) : Prop := (t0 (e23 u0) (e18 u0))
  let e25 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e13 u0 x0_0)))
  let e26 (u0 : M) : Prop := (t2 (e25 u0) (e14 u0))
  let e27 (u0 : M) : Prop := (t3 (e21 u0) (e26 u0))
  let e28 (u0 : M) : Prop := (t3 (e16 u0) (e26 u0))
  let e29 (u0 : M) : Prop := (t0 (e28 u0) (e23 u0))
  have v0 := fun z0 : M => p149 (e2 z0) (e5 z0) (e8 z0)
  have v1 := fun z0 : M => p1388 (M := M) (e0) z0
  have v2 := fun z0 : M => b3 (e9 z0) (e12 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p152 (e5 z0) (e16 z0) (e8 z0)
  have v4 := fun z0 : M => fun z1 : M => p1424 (M := M) (a1) (a0) z0 z1
  have v5 := fun z0 : M => p380 (M := M) (fun w0 : M => (e4 z0 w0)) (fun w0 : M => (e15 z0 w0)) ((fun w0 : M => v4 z0 w0))
  have v6 := fun z0 : M => b3 (e17 z0) (e19 z0) (v3 z0) (v5 z0)
  have v7 := fun z0 : M => p149 (e8 z0) (e21 z0) (e16 z0)
  have v8 := fun z0 : M => p622 (M := M) (e6) (a0) z0
  have v9 := fun z0 : M => b3 (e22 z0) (e24 z0) (v7 z0) (v8 z0)
  have v10 := fun z0 : M => p152 (e21 z0) (e26 z0) (e16 z0)
  have v11 := fun z0 : M => p1388 (M := M) (a1) z0
  have v12 := fun z0 : M => p203 (e20 z0) (e25 z0) (e14 z0) (v11 z0)
  have v13 := fun z0 : M => b3 (e27 z0) (e29 z0) (v10 z0) (v12 z0)
  have v14 := fun z0 : M => p451 (M := M) (fun w0 : M => (e13 z0 w0)) (e14 z0)
  have v15 := fun z0 : M => b3 (e28 z0) (e23 z0) (v13 z0) (v14 z0)
  have v16 := fun z0 : M => b3 (e23 z0) (e18 z0) (v9 z0) (v15 z0)
  have v17 := fun z0 : M => b3 (e18 z0) (e10 z0) (v6 z0) (v16 z0)
  have v18 := fun z0 : M => b3 (e10 z0) (e11 z0) (v2 z0) (v17 z0)
  have v19 := p586 (M := M) (e1) (e7) ((fun w2 : M => v18 w2))
  exact v19
-- Actual MMB 1430 rnres
theorem p1436 (a0 : Prop) (a2 : M → M) (a3 : M → M) (h0 : (∀ z0 : M, (t0 (a0) (t10 (M := M) (a2 z0) (a3 z0))))) : (t0 (a0) (t17 (M := M) (t82 (M := M) (fun x2_0 : M => (a2 x2_0))) (t82 (M := M) (fun x2_0 : M => (a3 x2_0))))) := by
  let e0 (u0 : M) : M := (t63 (M := M) u0 (a2 u0))
  let e1 (u0 : M) : M := (t63 (M := M) u0 (a3 u0))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e0 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e1 u1))
  let e4 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e9  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a3 x0_0)))))))))
  have v0 := fun z0 : M => p1247 (M := M) (a0) z0 (a2 z0) (a3 z0) (h0 z0)
  have v1 := fun z0 : M => fun z1 : M => p349 (M := M) (a0) z0 (e0 z1) (e1 z1) (v0 z1)
  have v2 := fun z0 : M => p379 (M := M) (a0) (fun w1 : M => (e2 z0 w1)) (fun w1 : M => (e3 z0 w1)) ((fun w1 : M => v1 z0 w1))
  have v3 := p584 (M := M) (a0) (fun w1 : M => (e4 w1)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 1437 ellam
theorem p1437 (a0 : M) (a2 : M → M)  : (t3 (t16 (M := M) (a0) (t82 (M := M) (fun x2_0 : M => (a2 x2_0)))) (t9 (M := M) (fun x1_0 : M => (t10 (M := M) (a0) (t63 (M := M) x1_0 (a2 x1_0)))))) := by
  let e0 (u0 : M) : M := (t63 (M := M) u0 (a2 u0))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e0 u1))
  let e3 (u0 : M) : Prop := (t10 (M := M) (a0) (e0 u0))
  let e4 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e5  : Prop := (t9 (M := M) (fun x0_0 : M => (e3 x0_0)))
  let e8  : Prop := (t3 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a2 x0_0)))))))) (e5))
  have v0 := fun z0 : M => fun z1 : M => p346 (M := M) z0 (a0) (e0 z1)
  have v1 := fun z0 : M => p379 (M := M) (e1 z0) (fun w1 : M => (e2 z0 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v0 z0 w1))
  have v2 := p593 (M := M) (a0) (fun w0 : M => (e4 w0)) (e5) ((fun w0 : M => v1 w0))
  have v3 : (e8) := (show (e8) from v2)
  exact v3
-- Actual MMB 1438 prellams
theorem p1442 (a1 : M → M)  : (t23 (M := M) (fun x0_0 : M => (t82 (M := M) (fun x1_0 : M => (a1 x1_0))))) := by
  let e0 (u0 : M) : M := (t63 (M := M) u0 (a1 u0))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e0 u1))
  let e2 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e4  : Prop := (t23 (M := M) (fun x0_0 : M => ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a1 x0_0)))))))
  have v0 := fun z0 : M => p416 (M := M) (fun w0 : M => (e1 z0 w0))
  have v1 := p685 (M := M) (fun w0 : M => (fun w1 : M => (e2 w1))) ((fun w1 : M => v0 w1))
  have v2 : (e4) := (show (e4) from v1)
  exact v2
-- Actual MMB 1443 nflam
theorem p1443 (a2 : M → M → M) (h0 : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (a2 x0_0 z0))))) : (t23 (M := M) (fun x0_0 : M => (t82 (M := M) (fun x1_0 : M => (a2 x0_0 x1_0))))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u1 (a2 u0 u1))
  let e1 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e0 u1 u2))
  let e2 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e1 u0 u1 x0_0)))
  let e3 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a2 u0 x0_0)))
  let e4  : Prop := (t23 (M := M) (fun x0_0 : M => (e3 x0_0)))
  have v0 := fun z0 : M => p674 (M := M) z0
  have v1 := fun z0 : M => p674 (M := M) z0
  have v2 := fun z0 : M => p1249 (M := M) (fun w0 : M => z0) (fun w0 : M => (a2 w0 z0)) (v1 z0) (h0 z0)
  have v3 := fun z0 : M => fun z1 : M => p679 (M := M) (fun w0 : M => z0) (fun w0 : M => (e0 w0 z1)) (v0 z0) (v2 z1)
  have v4 := fun z0 : M => p417 (M := M) (fun w0 : M => (fun w1 : M => (e1 z0 w0 w1))) ((fun w1 : M => v3 z0 w1))
  have v5 := p685 (M := M) (fun w0 : M => (fun w1 : M => (e2 w1 w0))) ((fun w1 : M => v4 w1))
  have v6 : (e4) := (show (e4) from v5)
  exact v6
-- Actual MMB 1444 cbvlamh
theorem p1444 (a2 : M → M → M) (a3 : M → M → M) (h0 : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (a2 z0 x0_0))))) (h1 : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (a3 x0_0 z0))))) (h2 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 (M := M) z0 z1) (t10 (M := M) (a2 z0 z1) (a3 z0 z1)))))) : (∀ z0 : M, (∀ z1 : M, (t17 (M := M) (t82 (M := M) (fun x1_0 : M => (a2 x1_0 z1))) (t82 (M := M) (fun x1_0 : M => (a3 z0 x1_0)))))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 (a2 u0 u1))
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u1 (a3 u0 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e3 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e0 u1 u2))
  let e4 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e1 u1 u2))
  let e7 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e3 u0 x0_0 u1)))
  let e8 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e4 u0 u1 x0_0)))
  let e9 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e10 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a2 x0_0 u0)))
  let e11 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a3 u0 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e10 u1) (e11 u0))
  have v0 := fun z0 : M => p674 (M := M) z0
  have v1 := fun z0 : M => p1249 (M := M) (fun w0 : M => z0) (fun w0 : M => (a2 z0 w0)) (v0 z0) (h0 z0)
  have v2 := fun z0 : M => fun z1 : M => p680 (M := M) z0 (fun w1 : M => (e0 z1 w1)) (v1 z1)
  have v3 := fun z0 : M => p674 (M := M) z0
  have v4 := fun z0 : M => p1249 (M := M) (fun w0 : M => z0) (fun w0 : M => (a3 w0 z0)) (v3 z0) (h1 z0)
  have v5 := fun z0 : M => fun z1 : M => p680 (M := M) z0 (fun w1 : M => (e1 w1 z1)) (v4 z1)
  have v6 := fun z0 : M => fun z1 : M => p8 (e2 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p1243 (M := M) (e2 z0 z1) z0 z1 (a2 z0 z1) (a3 z0 z1) (v6 z0 z1) (h2 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => fun z2 : M => p349 (M := M) (e2 z1 z2) z0 (e0 z1 z2) (e1 z1 z2) (v7 z1 z2)
  have v9 := fun z0 : M => fun z1 : M => fun z2 : M => p482 (M := M) (fun w0 : M => (fun w1 : M => (e3 z0 w0 w1))) (fun w0 : M => (fun w1 : M => (e4 z0 w0 w1))) ((fun w0 : M => v2 z0 w0)) ((fun w1 : M => v5 z0 w1)) ((fun w0 : M => (fun w1 : M => v8 z0 w0 w1))) z1 z2
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p346 (M := M) z0 z1 (e1 z2 z3)
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e5 z0 z1) (fun w1 : M => (e4 z0 z2 w1)) (fun w1 : M => (e6 z1 z2 w1)) ((fun w1 : M => v10 z0 z1 z2 w1))
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p157 (e5 z0 z1) (e7 z0 z3) (e8 z0 z2) (e9 z1 z2) (v9 z0 z2 z3) (v11 z0 z1 z2)
  have v13 := fun z0 : M => fun z1 : M => p589 (M := M) (fun w0 : M => (e7 w0 z1)) (fun w1 : M => (e9 w1 z0)) ((fun w0 : M => (fun w1 : M => v12 w0 w1 z0 z1)))
  have v14 : (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) from v13)
  exact v14
-- Actual MMB 1445 cbvlam
theorem p1446 (a2 : M → M)  : (t17 (M := M) (t82 (M := M) (fun x1_0 : M => (a2 x1_0))) (t82 (M := M) (fun x1_0 : M => (t43 (M := M) x1_0 (fun x2_1 : M => (a2 x2_1)))))) := by
  let e0 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  have v0 := fun z0 : M => p674 (M := M) (a2 z0)
  have v1 := fun z0 : M => p775 (M := M) z0 (fun w0 : M => (a2 w0))
  have v2 := fun z0 : M => fun z1 : M => p773 (M := M) z1 (fun w0 : M => (a2 w0)) z0
  have v3 := p1444 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (e0 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => v2 w0 w1))) 0 0
  exact v3
-- Actual MMB 1447 cbvlamd
theorem p1448 (a1 : M → M)  : (t72 (M := M) (t82 (M := M) (fun x1_0 : M => (a1 x1_0)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e2  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e4 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (e2))
  let e5 (u0 : M) : M := (t63 (M := M) u0 (a1 u0))
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e1 u0 u1) (e5 u2))
  let e7 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e8 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e9 (u0 : M) : M := (t63 (M := M) u0 (e8 u0))
  let e10 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e1 u0 u1) (e9 u2))
  let e11 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e10 u0 u1 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e7 u0 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t3 (e7 u0 u1) (e11 u0 u1))
  let e14 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e11 u0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t0 (e13 u0 u1) (e14 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e17 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e21 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e19 u0 u2) (e20 u1 u2))
  let e22 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e17 u0 u2) (e18 u1 u2))
  let e23 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t2 (e22 u0 u1 u4) (e21 u0 u2 u3))
  let e24 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (a1 u1) (e8 u0))
  let e25 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e0 u0 u1) (e5 u2))
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e4 u0 u2) (e3 u1 u2))
  let e27 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (e2))
  let e28 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e25 u0 u1 x0_0)))
  let e29 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e27 u0 u1) (e26 u0 u1 u2))
  let e30 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e29 u0 u1 x0_0)))
  let e31 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e30 u0 x0_0)))
  let e32  : Prop := (t72 (M := M) (e2))
  have v0 := fun z0 : M => fun z1 : M => p1437 (M := M) (e0 z0 z1) (fun w1 : M => (a1 w1))
  have v1 := p1442 (M := M) (fun w0 : M => (a1 w0))
  have v2 := fun z0 : M => fun z1 : M => p677 (M := M) (e1 z0 z1) (fun w0 : M => (e2)) (v1)
  have v3 := fun z0 : M => fun z1 : M => p405 (M := M) (e3 z0 z1)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p412 (M := M) (fun w0 : M => (e4 z0 z2)) (fun w0 : M => (e3 z1 z2)) (v2 z0 z2) (v3 z1 z2)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p1253 (M := M) z0 z2 z1 (a1 z2)
  have v6 := fun z0 : M => fun z1 : M => p149 (e4 z0 z1) (e7 z0 z1) (e11 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p1437 (M := M) (e1 z0 z1) (fun w1 : M => (a1 w1))
  have v8 := fun z0 : M => fun z1 : M => b3 (e12 z0 z1) (e15 z0 z1) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => fun z2 : M => p405 (M := M) (e6 z0 z1 z2)
  have v10 := fun z0 : M => p674 (M := M) z0
  have v11 := fun z0 : M => p775 (M := M) z0 (fun w0 : M => (a1 w0))
  have v12 := fun z0 : M => p1249 (M := M) (fun w0 : M => z0) (fun w0 : M => (e8 z0)) (v10 z0) (v11 z0)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => p680 (M := M) (e1 z0 z1) (fun w1 : M => (e9 z2)) (v12 z2)
  have v14 := fun z0 : M => fun z1 : M => p8 (e16 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p773 (M := M) z0 (fun w0 : M => (a1 w0)) z1
  have v16 := fun z0 : M => fun z1 : M => p1243 (M := M) (e16 z0 z1) z1 z0 (a1 z1) (e8 z0) (v14 z0 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p349 (M := M) (e16 z2 z3) (e1 z0 z1) (e5 z3) (e9 z2) (v16 z2 z3)
  have v18 := fun z0 : M => fun z1 : M => p482 (M := M) (fun w0 : M => (fun w1 : M => (e6 z0 z1 w0))) (fun w0 : M => (fun w1 : M => (e10 z0 z1 w1))) ((fun w0 : M => v9 z0 z1 w0)) ((fun w1 : M => v13 z0 z1 w1)) ((fun w0 : M => (fun w1 : M => v17 z0 z1 w1 w0))) 0 0
  have v19 := fun z0 : M => fun z1 : M => b3 (e13 z0 z1) (e14 z0 z1) (v8 z0 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => fun z2 : M => p1253 (M := M) z0 z2 z1 (e8 z2)
  have v21 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p65 (e17 z0 z4) (e18 z1 z4) (e21 z0 z2 z3)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p67 (e22 z0 z1 z4) (e19 z0 z3) (e20 z2 z3)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p64 (e17 z0 z4) (e18 z1 z4) (e21 z0 z2 z3)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p66 (e22 z0 z1 z4) (e19 z0 z3) (e20 z2 z3)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p353 (M := M) (e23 z0 z1 z2 z3 z4) z4 z0 z3 (v23 z0 z1 z2 z3 z4) (v24 z0 z1 z2 z3 z4)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p10 (e23 z0 z1 z2 z3 z4) (e16 z3 z4) (e24 z3 z4) (v15 z3 z4) (v25 z0 z1 z2 z3 z4)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p359 (M := M) (e23 z0 z1 z2 z3 z4) z2 (e8 z3) (a1 z4) (v22 z0 z1 z2 z3 z4) (v26 z0 z1 z2 z3 z4)
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p359 (M := M) (e23 z0 z1 z2 z3 z4) z1 (a1 z4) z2 (v21 z0 z1 z2 z3 z4) (v27 z0 z1 z2 z3 z4)
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p84 (e22 z0 z1 z4) (e21 z0 z2 z3) (e3 z1 z2) (v28 z0 z1 z2 z3 z4)
  have v30 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p161 (e22 z0 z1 z4) (e10 z0 z2 z3) (e21 z0 z2 z3) (e3 z1 z2) (v20 z0 z2 z3) (v29 z0 z1 z2 z3 z4)
  have v31 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p424 (M := M) (e22 z0 z1 z3) (fun w0 : M => (e10 z0 z2 w0)) (e3 z1 z2) ((fun w0 : M => v30 z0 z1 z2 w0 z3))
  have v32 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p161 (e22 z0 z1 z3) (e4 z0 z2) (e11 z0 z2) (e3 z1 z2) (v19 z0 z2) (v31 z0 z1 z2 z3)
  have v33 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p155 (e25 z0 z1 z3) (e22 z0 z1 z3) (e26 z0 z1 z2) (v5 z0 z1 z3) (v32 z0 z1 z2 z3)
  have v34 := fun z0 : M => fun z1 : M => fun z2 : M => p420 (M := M) (fun w0 : M => (e25 z0 z1 w0)) (fun w0 : M => (e26 z0 z1 z2)) (v4 z0 z1 z2) ((fun w0 : M => v33 z0 z1 z2 w0)) 0
  have v35 := fun z0 : M => fun z1 : M => fun z2 : M => p155 (e27 z0 z1) (e28 z0 z1) (e26 z0 z1 z2) (v0 z0 z1) (v34 z0 z1 z2)
  have v36 := fun z0 : M => fun z1 : M => b325 (M := M) (fun w0 : M => (e29 z0 z1 w0)) ((fun w0 : M => v35 z0 z1 w0))
  have v37 := fun z0 : M => b325 (M := M) (fun w0 : M => (e30 z0 w0)) ((fun w0 : M => v36 z0 w0))
  have v38 := b325 (M := M) (fun w0 : M => (e31 w0)) ((fun w0 : M => v37 w0))
  have v39 : (e32) := (show (e32) from v38)
  exact v39
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelBoundedGraphCertificates (from ProofSources/ModelBoundedGraphCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def boundedGraphImageFormula (g : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 1 :=
 ∃¹ ∀¹ (((∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 3)]))) 🡒
   ∃¹ ((Rew.bind (L := ℒₒᵣ) ![#0,#1] Semiterm.fvar ▹ g) ⋏ (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 3)]))))

def FunctionGraphCertificate.boundedImage {e : Nat → M} {F : M → M}
 (g : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FormulaCertificate e 1 (fun v => ∃b,∀x,(∃q,(x+1)+q=v 0) → ∃q,(F x+1)+q=b) where
 formula := boundedGraphImageFormula g.formula
 correct := by
   intro v
   simp [boundedGraphImageFormula,Semiformula.eval_rew,Function.comp_def]
   have hmap (w : Fin 4 → M) : (fun i => Semiterm.val w e (![#0,#1] i : ArithmeticSemiterm Nat 4)) = ![w 0,w 1] := by
     funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
   simp only [hmap]
   change (∃b,∀x q,(x+1)+q=v 0 → ∃q,(F x+1)+q=b) ↔
     ∃b,∀x q,(x+1)+q=v 0 → ∃z,g.formula.Eval ![z,x] e ∧ ∃q,(z+1)+q=b
   have hg (z x : M) : g.formula.Eval ![z,x] e ↔ z=F x := g.correct ![x] z
   simp only [hg]
   constructor
   · rintro ⟨b,hb⟩; refine ⟨b,?_⟩
     intro x q h; exact ⟨F x,rfl,hb x q h⟩
   · rintro ⟨b,hb⟩; refine ⟨b,?_⟩
     intro x q h; obtain ⟨z,rfl,hz⟩ := hb x q h; exact hz
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelPairedFunctionCertificate (from ProofSources/ModelPairedFunctionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
open ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def pairedFunctionFormula (g : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 ∃¹ ((Rew.bind (L := ℒₒᵣ) ![#0,#2] Semiterm.fvar ▹ g) ⋏
     (Rew.bind (L := ℒₒᵣ) ![#1,#2,#0] Semiterm.fvar ▹ literalPairGraph))

lemma pairedFunctionFormula_eval (g : ArithmeticSemiformula Nat 2)
 (e : Nat → M) (z x : M) :
 (pairedFunctionFormula g).Eval ![z,x] e ↔
 ∃y,g.Eval ![y,x] e ∧ z=t63 x y := by
 simp [pairedFunctionFormula,Semiformula.eval_rew,Function.comp_def]
 have hm2 (w : Fin 3 → M) : (fun i => Semiterm.val w e (![#0,#2] i : ArithmeticSemiterm Nat 3)) = ![w 0,w 2] := by
   funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
 have hm3 (w : Fin 3 → M) : (fun i => Semiterm.val w e (![#1,#2,#0] i : ArithmeticSemiterm Nat 3)) = ![w 1,w 2,w 0] := by
   funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i
 simp only [hm2,hm3]
 change (∃y,g.Eval ![y,x] e ∧ literalPairGraph.Eval ![z,x,y] e) ↔ _
 simp only [literalPairGraph_eval]

def FunctionGraphCertificate.pairWithArgument {e : Nat → M} {F : M → M}
 (g : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FunctionGraphCertificate e 1 (fun v => t63 (v 0) (F (v 0))) where
 formula := pairedFunctionFormula g.formula
 correct := by
   intro v z
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
   rw [←hv]
   rw [pairedFunctionFormula_eval]
   have hg (y : M) : g.formula.Eval ![y,v 0] e ↔ y=F (v 0) := g.correct ![v 0] y
   simp only [hg]
   constructor
   · rintro ⟨y,rfl,h⟩; exact h
   · intro h; exact ⟨_,rfl,h⟩
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelReplay1449 (from ProofSources/ModelReplay1449.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1449 finlam
theorem p1449 (e : Nat → M) (a0 : (M → Prop)) (a2 : M → M) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a2 (v 0))) : (t0 (t49 (a0)) (t49 (t81 (t82 (fun x3_0 : M => (a2 x3_0))) (a0)))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e1 (u0 : M) (u1 : M) : Prop := (t48 u1 u0)
  let e2 (u0 : M) (u1 : M) : Prop := (t48 u1 u0)
  let e3 (u0 : M) : M := (t63 u0 (a2 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t48 (e3 u1) u0)
  let e5 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e1 u0 u2) (e4 u1 u2))
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u2) (e4 u1 u2))
  let e7 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e5 u0 u1 x0_0)))
  let e8 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e9  : M := (t28)
  let e10 (u0 : M) : Prop := (t10 u0 (e9))
  let e11 (u0 : M) : Prop := (t48 u0 (e9))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e11 u1) (e4 u0 u1))
  let e13 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e12 u0 x0_0)))
  let e14 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e15 (u0 : M) (u1 : M) : Prop := (t48 u1 u0)
  let e16 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e15 u1 u2) (e4 u0 u2))
  let e17 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e16 u0 u1 x0_0)))
  let e18 (u0 : M) : M := (t29 u0)
  let e19 (u0 : M) (u1 : M) : Prop := (t10 u0 (e18 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t48 u1 (e18 u0))
  let e21 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e20 u1 u2) (e4 u0 u2))
  let e22 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e21 u0 u1 x0_0)))
  let e23 (u0 : M) : Prop := (t1 (e11 u0))
  let e24 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e25 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e26 (u0 : M) (u1 : M) : Prop := (t48 (e3 u1) u0)
  let e27 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e20 u0 u2) (e26 u1 u2))
  let e28 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e27 u0 u1 x0_0)))
  let e29 (u0 : M) : M := (t43 u0 (fun x0_1 : M => (a2 x0_1)))
  let e30 (u0 : M) : M := (t63 u0 (e29 u0))
  let e31 (u0 : M) : M := (t29 (e30 u0))
  let e32 (u0 : M) (u1 : M) : M := (t55 u0 (e31 u1))
  let e33 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 u2 (e32 u0 u1))
  let e34 (u0 : M) (u1 : M) (u2 : M) : Prop := (t48 (e3 u2) (e32 u0 u1))
  let e35 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e20 u1 u2) (e34 u0 u1 u2))
  let e36 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e35 u0 u1 x0_0)))
  let e37 (u0 : M) (u1 : M) : Prop := (t47 u0 (e32 u0 u1))
  let e38 (u0 : M) : M := (t29 (e3 u0))
  let e39 (u0 : M) (u1 : M) : Prop := (t10 u1 u0)
  let e40 (u0 : M) (u1 : M) : M := (t55 u0 (e38 u1))
  let e41 (u0 : M) (u1 : M) : Prop := (t47 (e38 u1) (e40 u0 u1))
  let e42 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e41 u0 u2) (e34 u0 u1 u2))
  let e43 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e39 u1 u2) (e42 u0 u1 u2))
  let e44 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e39 u1 u2) (e34 u0 u1 u2))
  let e45 (u0 : M) (u1 : M) : Prop := (t47 u1 u0)
  let e46 (u0 : M) (u1 : M) : Prop := (t4 (e15 u0 u1) (e39 u0 u1))
  let e47 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e28 u0 x0_0)))
  let e48 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e17 x0_0 u0)))
  let e49 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e22 x0_0 u0)))
  let e50 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e7 u0 x0_0)))
  let e51  : Prop := (t9 (fun x0_0 : M => (e13 x0_0)))
  let e52 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e8 u0 x0_0)))
  let e53  : (M → Prop) := (t82 (fun x0_0 : M => (a2 x0_0)))
  let e54 (u0 : M) : Prop := (t16 u0 (e53))
  let e55 (u0 : M) : M := (t64 u0)
  let e56 (u0 : M) : Prop := (t16 (e55 u0) (a0))
  let e57 (u0 : M) (u1 : M) : Prop := (t48 u1 u0)
  let e58 (u0 : M) (u1 : M) : Prop := (t10 u1 u0)
  let e59 (u0 : M) (u1 : M) : Prop := (t10 u0 (e3 u1))
  let e60 (u0 : M) (u1 : M) : Prop := (t10 u0 (e3 u1))
  let e61 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e59 u0 x0_0)))
  let e62 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e60 u0 x0_0)))
  let e63 (u0 : M) : Prop := (t3 (e54 u0) (e62 u0))
  let e64 (u0 : M) (u1 : M) : Prop := (t0 (e56 u1) (e57 u0 u1))
  let e65 (u0 : M) : M := (t64 (e3 u0))
  let e66 (u0 : M) : Prop := (t16 u0 (a0))
  let e67 (u0 : M) (u1 : M) : Prop := (t0 (e66 u1) (e4 u0 u1))
  let e68 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e60 u1 u2) (e64 u0 u1))
  let e69 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e67 u0 x0_0)))
  let e70 (u0 : M) (u1 : M) : Prop := (t8 (fun x0_0 : M => (e68 u0 u1 x0_0)))
  let e71 (u0 : M) (u1 : M) : Prop := (t0 (e62 u1) (e64 u0 u1))
  let e72 (u0 : M) (u1 : M) : Prop := (t0 (e54 u1) (e64 u0 u1))
  let e73 (u0 : M) : Prop := (t2 (e54 u0) (e56 u0))
  let e74 (u0 : M) (u1 : M) : Prop := (t0 (e73 u1) (e57 u0 u1))
  let e75  : (M → Prop) := (t81 (e53) (a0))
  let e76 (u0 : M) : Prop := (t16 u0 (e75))
  let e77 (u0 : M) (u1 : M) : Prop := (t0 (e76 u1) (e57 u0 u1))
  let e78 (u0 : M) (u1 : M) : Prop := (t0 (e66 u1) (e2 u0 u1))
  let e79 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e78 u0 u2) (e6 u0 u1 u2))
  let e80 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e78 u0 x0_0)))
  let e81 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e77 u0 x0_0)))
  let e82  : Prop := (t49 (e75))
  let e83 (u0 : M) : Prop := (t0 (e52 u0) (e82))
  let e84 (u0 : M) : Prop := (t0 (e80 u0) (e83 u0))
  let e85  : Prop := (t49 (a0))
  let e86  : Prop := (t0 (e85) (e82))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => e50 (v 0)) := {
    formula := (ZF209.MM0ModelPeano.FunctionGraphCertificate.boundedImage (F := fun x => t63 x (a2 x)) graph.pairWithArgument).formula
    correct := by
      intro v
      classical
      simpa [e50,e7,e5,e1,e4,e3,t0,t9,t1,t8,t48,t47,t29,t10,t44] using (ZF209.MM0ModelPeano.FunctionGraphCertificate.boundedImage (F := fun x => t63 x (a2 x)) graph.pairWithArgument).correct v
  }
  have v0 := fun z0 : M => fun z1 : M => p8 (e0 z0 z1)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e0 z0 z1) z2 z0 z1 (v0 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p191 (e0 z0 z1) (e1 z0 z3) (e2 z1 z3) (e4 z2 z3) (v1 z0 z1 z3)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (e0 z0 z1) (fun w1 : M => (e5 z0 z2 w1)) (fun w1 : M => (e6 z1 z2 w1)) ((fun w1 : M => v2 z0 z1 z2 w1))
  have v4 := fun z0 : M => fun z1 : M => p379 (e0 z0 z1) (fun w1 : M => (e7 z0 w1)) (fun w1 : M => (e8 z1 w1)) ((fun w1 : M => v3 z0 z1 w1))
  have v5 := fun z0 : M => p8 (e10 z0)
  have v6 := fun z0 : M => fun z1 : M => p890 (e10 z0) z1 z0 (e9) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e10 z0) (e1 z0 z2) (e11 z2) (e4 z1 z2) (v6 z0 z2)
  have v8 := fun z0 : M => fun z1 : M => p371 (e10 z0) (fun w1 : M => (e5 z0 z1 w1)) (fun w1 : M => (e12 z1 w1)) ((fun w1 : M => v7 z0 z1 w1))
  have v9 := fun z0 : M => p379 (e10 z0) (fun w1 : M => (e7 z0 w1)) (fun w1 : M => (e13 w1)) ((fun w1 : M => v8 z0 w1))
  have v10 := fun z0 : M => fun z1 : M => p8 (e14 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e14 z0 z1) z2 z0 z1 (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p191 (e14 z0 z2) (e1 z0 z3) (e15 z2 z3) (e4 z1 z3) (v11 z0 z2 z3)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (e14 z0 z2) (fun w1 : M => (e5 z0 z1 w1)) (fun w1 : M => (e16 z1 z2 w1)) ((fun w1 : M => v12 z0 z1 z2 w1))
  have v14 := fun z0 : M => fun z1 : M => p379 (e14 z0 z1) (fun w1 : M => (e7 z0 w1)) (fun w1 : M => (e17 w1 z1)) ((fun w1 : M => v13 z0 w1 z1))
  have v15 := fun z0 : M => fun z1 : M => p8 (e19 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e19 z0 z1) z2 z0 (e18 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p191 (e19 z0 z2) (e1 z0 z3) (e20 z2 z3) (e4 z1 z3) (v16 z0 z2 z3)
  have v18 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (e19 z0 z2) (fun w1 : M => (e5 z0 z1 w1)) (fun w1 : M => (e21 z1 z2 w1)) ((fun w1 : M => v17 z0 z1 z2 w1))
  have v19 := fun z0 : M => fun z1 : M => p379 (e19 z0 z1) (fun w1 : M => (e7 z0 w1)) (fun w1 : M => (e22 w1 z1)) ((fun w1 : M => v18 z0 w1 z1))
  have v20 := fun z0 : M => fun z1 : M => p22 (e11 z1) (e4 z0 z1)
  have v21 := fun z0 : M => p904 z0
  have v22 := fun z0 : M => fun z1 : M => b3 (e23 z1) (e12 z0 z1) (v20 z0 z1) (v21 z1)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e24 z0 z1) (e12 z0 z2) (v22 z0 z2)
  have v24 := fun z0 : M => fun z1 : M => p338 (e24 z0 z1) (fun w0 : M => (e12 z0 w0)) ((fun w0 : M => v23 z0 z1 w0))
  have v25 := p444 0 (fun w0 : M => (e13 w0)) ((fun w0 : M => v24 w0 0))
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => p891 (e3 z2) z0 z1
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p192 (e25 z0 z2) (e20 z1 z3) (e4 z0 z3) (e26 z2 z3) (v26 z0 z2 z3)
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (e25 z0 z2) (fun w1 : M => (e21 z0 z1 w1)) (fun w1 : M => (e27 z1 z2 w1)) ((fun w1 : M => v27 z0 z1 z2 w1))
  have v29 := fun z0 : M => p483 (fun w0 : M => (e22 w0 z0)) (fun w1 : M => (e28 z0 w1)) ((fun w0 : M => (fun w1 : M => v28 w0 z0 w1)))
  have v30 := fun z0 : M => p674 z0
  have v31 := fun z0 : M => p674 z0
  have v32 := fun z0 : M => p775 z0 (fun w0 : M => (a2 w0))
  have v33 := fun z0 : M => p1249 (fun w0 : M => z0) (fun w0 : M => (e29 z0)) (v31 z0) (v32 z0)
  have v34 := fun z0 : M => p789 (fun w0 : M => (e30 z0)) (v33 z0)
  have v35 := fun z0 : M => fun z1 : M => p1034 (fun w0 : M => z0) (fun w0 : M => (e31 z1)) (v30 z0) (v34 z1)
  have v36 := fun z0 : M => fun z1 : M => fun z2 : M => p680 z2 (fun w1 : M => (e32 z0 z1)) (v35 z0 z1)
  have v37 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p891 (e3 z3) z2 (e32 z0 z1)
  have v38 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p192 (e33 z0 z1 z2) (e20 z1 z3) (e26 z2 z3) (e34 z0 z1 z3) (v37 z0 z1 z2 z3)
  have v39 := fun z0 : M => fun z1 : M => fun z2 : M => p423 (fun w0 : M => (e33 z0 z1 z2)) (fun w0 : M => (e27 z1 z2 w0)) (fun w0 : M => (e35 z0 z1 w0)) (v36 z0 z1 z2) ((fun w0 : M => v38 z0 z1 z2 w0)) 0
  have v40 := fun z0 : M => fun z1 : M => p445 (e32 z0 z1) (fun w0 : M => (e28 z1 w0)) (e36 z0 z1) ((fun w0 : M => v39 z0 z1 w0))
  have v41 := fun z0 : M => fun z1 : M => p910 z1 z0
  have v42 := fun z0 : M => fun z1 : M => p926 z1 z0
  have v43 := fun z0 : M => fun z1 : M => p1048 z0 (e31 z1)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p892 (e3 z2) z0 (e32 z0 z1)
  have v45 := fun z0 : M => fun z1 : M => fun z2 : M => p7 (e4 z0 z2) (e37 z0 z1) (e34 z0 z1 z2) (v43 z0 z1) (v44 z0 z1 z2)
  have v46 := fun z0 : M => fun z1 : M => fun z2 : M => p20 (e15 z1 z2) (e4 z0 z2) (e34 z0 z1 z2) (v45 z0 z1 z2)
  have v47 := fun z0 : M => fun z1 : M => p1049 z0 (e38 z1)
  have v48 := fun z0 : M => fun z1 : M => fun z2 : M => p354 (e39 z1 z2) z0
  have v49 := fun z0 : M => fun z1 : M => p8 (e39 z0 z1)
  have v50 := fun z0 : M => fun z1 : M => p773 z0 (fun w0 : M => (a2 w0)) z1
  have v51 := fun z0 : M => fun z1 : M => p1243 (e39 z0 z1) z1 z0 (a2 z1) (e29 z0) (v49 z0 z1) (v50 z0 z1)
  have v52 := fun z0 : M => fun z1 : M => p740 (e39 z0 z1) (e3 z1) (e30 z0) (v51 z0 z1)
  have v53 := fun z0 : M => fun z1 : M => fun z2 : M => p1028 (e39 z1 z2) z0 z0 (e38 z2) (e31 z1) (v48 z0 z1 z2) (v52 z1 z2)
  have v54 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e39 z1 z2) (e3 z2) (e40 z0 z2) (e32 z0 z1) (v53 z0 z1 z2)
  have v55 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e43 z0 z1 z2)))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e43 z0 z1 z2)))) from v54)
  have v56 := fun z0 : M => fun z1 : M => fun z2 : M => p121 (e39 z1 z2) (e41 z0 z2) (e34 z0 z1 z2) (v47 z0 z2) (v55 z0 z1 z2)
  have v57 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e16 z0 z1 z2) (e44 z0 z1 z2) (v56 z0 z1 z2)
  have v58 := fun z0 : M => fun z1 : M => fun z2 : M => p252 (e16 z0 z1 z2) (e15 z1 z2) (e39 z1 z2) (e34 z0 z1 z2) (v46 z0 z1 z2) (v57 z0 z1 z2)
  have v59 := fun z0 : M => fun z1 : M => fun z2 : M => p161 (e16 z0 z1 z2) (e45 z1 z2) (e46 z1 z2) (e34 z0 z1 z2) (v42 z1 z2) (v58 z0 z1 z2)
  have v60 := fun z0 : M => fun z1 : M => fun z2 : M => p162 (e16 z0 z1 z2) (e20 z1 z2) (e45 z1 z2) (e34 z0 z1 z2) (v41 z1 z2) (v59 z0 z1 z2)
  have v61 := fun z0 : M => fun z1 : M => p337 (fun w0 : M => (e16 z0 z1 w0)) (fun w0 : M => (e35 z0 z1 w0)) ((fun w0 : M => v60 z0 z1 w0))
  have v62 := fun z0 : M => fun z1 : M => p10 (e17 z0 z1) (e36 z0 z1) (e47 z1) (v40 z0 z1) (v61 z0 z1)
  have v63 := fun z0 : M => p339 (fun w0 : M => (e17 w0 z0)) (e47 z0) ((fun w0 : M => v62 w0 z0))
  have v64 := fun z0 : M => p154 (e48 z0) (e47 z0) (e49 z0) (v29 z0) (v63 z0)
  have v65 := fun z0 : M => p741 e (fun w1 : M => z0) (fun w0 : M => (e50 w0)) (fun w1 : M => (e51)) (fun w1 : M => (e52 z0)) (fun w1 : M => (e48 w1)) (fun w1 : M => (e49 w1)) certificate ((fun w0 : M => (fun w1 : M => v4 w0 z0))) ((fun w0 : M => (fun w1 : M => v9 w0))) ((fun w0 : M => (fun w1 : M => v14 w0 w1))) ((fun w0 : M => (fun w1 : M => v19 w0 w1))) ((fun w1 : M => v25)) ((fun w1 : M => v64 w1)) 0
  have v66 := fun z0 : M => p1423 (e53) (a0) z0
  have v67 := fun z0 : M => fun z1 : M => p239 (e54 z1) (e56 z1) (e57 z0 z1)
  have v68 := fun z0 : M => fun z1 : M => fun z2 : M => p346 z1 z0 (e3 z2)
  have v69 := fun z0 : M => fun z1 : M => p379 (e58 z0 z1) (fun w1 : M => (e59 z1 w1)) (fun w1 : M => (e60 z0 w1)) ((fun w1 : M => v68 z0 z1 w1))
  have v70 := fun z0 : M => p593 z0 (fun w0 : M => (e61 w0)) (e62 z0) ((fun w0 : M => v69 z0 w0))
  have v71 : (∀ z0 : M, (e63 z0)) := (show (∀ z0 : M, (e63 z0)) from v70)
  have v72 := fun z0 : M => fun z1 : M => p426 (fun w0 : M => (e60 z1 w0)) (e64 z0 z1)
  have v73 := fun z0 : M => p1277 z0 (a2 z0)
  have v74 := fun z0 : M => fun z1 : M => p1267 z0 (e3 z1)
  have v75 := fun z0 : M => fun z1 : M => p362 (e60 z0 z1) (e55 z0) (e65 z1) z1 (v73 z1) (v74 z0 z1)
  have v76 := fun z0 : M => fun z1 : M => p574 (e60 z0 z1) (e55 z0) z1 (a0) (v75 z0 z1)
  have v77 := fun z0 : M => fun z1 : M => fun z2 : M => p889 z1 (e3 z2) z0
  have v78 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e60 z1 z2) (e56 z1) (e66 z2) (e57 z0 z1) (e4 z0 z2) (v76 z1 z2) (v77 z0 z1 z2)
  have v79 := fun z0 : M => fun z1 : M => p8 (e67 z0 z1)
  have v80 := fun z0 : M => fun z1 : M => fun z2 : M => p165 (e67 z0 z2) (e64 z0 z1) (e60 z1 z2) (e67 z0 z2) (v78 z0 z1 z2) (v79 z0 z2)
  have v81 := fun z0 : M => fun z1 : M => p337 (fun w0 : M => (e67 z0 w0)) (fun w0 : M => (e68 z0 z1 w0)) ((fun w0 : M => v80 z0 z1 w0))
  have v82 := fun z0 : M => fun z1 : M => p154 (e69 z0) (e70 z0 z1) (e71 z0 z1) (v72 z0 z1) (v81 z0 z1)
  have v83 := fun z0 : M => fun z1 : M => p161 (e69 z0) (e54 z1) (e62 z1) (e64 z0 z1) (v71 z1) (v82 z0 z1)
  have v84 := fun z0 : M => fun z1 : M => p154 (e69 z0) (e72 z0 z1) (e74 z0 z1) (v67 z0 z1) (v83 z0 z1)
  have v85 := fun z0 : M => fun z1 : M => p161 (e69 z0) (e76 z1) (e73 z1) (e57 z0 z1) (v66 z1) (v84 z0 z1)
  have v86 := fun z0 : M => p338 (e69 z0) (fun w0 : M => (e77 z0 w0)) ((fun w0 : M => v85 z0 w0))
  have v87 := fun z0 : M => fun z1 : M => fun z2 : M => p53 (e78 z0 z2) (e6 z0 z1 z2)
  have v88 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e78 z0 z2) (e6 z0 z1 z2)
  have v89 := fun z0 : M => fun z1 : M => fun z2 : M => p16 (e79 z0 z1 z2) (e66 z2) (e2 z0 z2) (e4 z1 z2) (v87 z0 z1 z2) (v88 z0 z1 z2)
  have v90 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e78 z0 z2) (e6 z0 z1 z2) (e67 z1 z2) (v89 z0 z1 z2)
  have v91 := fun z0 : M => fun z1 : M => p370 (fun w0 : M => (e78 z0 w0)) (fun w0 : M => (e6 z0 z1 w0)) (fun w0 : M => (e67 z1 w0)) ((fun w0 : M => v90 z0 z1 w0))
  have v92 := fun z0 : M => fun z1 : M => p18 (e80 z0) (e8 z0 z1) (e69 z1) (e81 z1) (v86 z1) (v91 z0 z1)
  have v93 := fun z0 : M => p398 (e80 z0) (fun w0 : M => (e8 z0 w0)) (fun w0 : M => (e81 w0)) ((fun w0 : M => v92 z0 w0))
  have v94 : (∀ z0 : M, (e84 z0)) := (show (∀ z0 : M, (e84 z0)) from v93)
  have v95 := fun z0 : M => p7 (e80 z0) (e52 z0) (e82) (v65 z0) (v94 z0)
  have v96 := p339 (fun w0 : M => (e80 w0)) (e82) ((fun w0 : M => v95 w0))
  have v97 : (e86) := (show (e86) from v96)
  exact v97

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralSubstitutionCertificate (from ProofSources/ModelLiteralSubstitutionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalSubstitute_value (F : M → M) (x : M) : t43 x F=F x := by
 apply ZF209.MM0ModelPeano.theid
 apply (ZF209.MM0ModelPeano.eqs_iff _ _).mpr
 intro y
 exact ZF209.MM0ModelPeano.sb_iff x (fun z => y=F z)

def literalSubstitute_certificate {e : Nat → M} {F : M → M}
 (g : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FunctionGraphCertificate e 1 (fun v => t43 (v 0) F) where
 formula := g.formula
 correct := by
   intro v y
   rw [literalSubstitute_value]
   exact g.correct v y
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1541 (from ProofSources/ModelReplay1541.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1450 finlamh
theorem p1450 (e : Nat → M) (a1 : M → (M → Prop)) (a2 : M → M) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a2 (v 0))) : (∀ z0 : M, (t0 (t49 (M := M) (a1 z0)) (t49 (M := M) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (a2 x3_0))) (a1 z0))))) := by
  let e0  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e1 (u0 : M) : (M → Prop) := (t81 (M := M) (e0) (a1 u0))
  let e2 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e3  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4 (u0 : M) : (M → Prop) := (t81 (M := M) (e3) (a1 u0))
  let e6 (u0 : M) : Prop := (t17 (M := M) (e1 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t49 (M := M) (e1 u0))
  let e8 (u0 : M) : Prop := (t49 (M := M) (e4 u0))
  let e9 (u0 : M) : Prop := (t3 (e7 u0) (e8 u0))
  let e10 (u0 : M) : Prop := (t49 (M := M) (a1 u0))
  have v0 := fun z0 : M => p970 (M := M) (e1 z0) (e4 z0)
  have v1 := fun z0 : M => p1419 (M := M) (e0) (e3) (a1 z0)
  have v2 := p1446 (M := M) (fun w0 : M => (a2 w0))
  have v3 := fun z0 : M => b3 ((show Prop from (t17 (M := M) (e0) (e3)))) (e6 z0) (v1 z0) (v2)
  have v4 := fun z0 : M => b3 (e6 z0) (e9 z0) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => p1449 (M := M) e (a1 z0) (fun w1 : M => (e2 w1)) (literalSubstitute_certificate graph)
  have v6 := fun z0 : M => p154 (e10 z0) (e8 z0) (e7 z0) (v4 z0) (v5 z0)
  exact v6
-- Actual MMB 1451 ellamima
theorem p1455 (a0 : (M → Prop)) (a2 : M → M) (a3 : M → M)  : (t0 (t8 (M := M) (fun x1_0 : M => (t0 (t16 (M := M) x1_0 (a0)) (t10 (M := M) (a2 x1_0) (a3 x1_0))))) (t17 (M := M) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (a2 x3_0))) (a0)) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (a3 x3_0))) (a0)))) := by
  let e0  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e1  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e4 (u0 : M) : M := (t64 (M := M) u0)
  let e5 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (a0))
  let e6 (u0 : M) : M := (t63 (M := M) u0 (a2 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e6 u1))
  let e8 (u0 : M) : M := (t63 (M := M) u0 (a3 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e10 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e11 (u0 : M) : Prop := (t10 (M := M) (a2 u0) (a3 u0))
  let e12 (u0 : M) : Prop := (t0 (e10 u0) (e11 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t2 (e5 u0) (e12 u1))
  let e14 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e7 u0 u1))
  let e15 (u0 : M) : M := (t64 (M := M) (e6 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e9 u0 u1))
  let e17 (u0 : M) : M := (t64 (M := M) (e8 u0))
  let e18 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e4 u0) u1)
  let e19 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e18 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t3 (e7 u0 u1) (e9 u0 u1))
  let e21  : Prop := (t8 (M := M) (fun x0_0 : M => (e12 x0_0)))
  let e22 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e20 u0 x0_0)))
  let e23 (u0 : M) : Prop := (t2 (e21) (e5 u0))
  let e24 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e25 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e9 u0 x0_0)))
  let e26 (u0 : M) : Prop := (t3 (e24 u0) (e25 u0))
  let e27 (u0 : M) : Prop := (t3 (e2 u0) (e3 u0))
  let e28 (u0 : M) : Prop := (t2 (e2 u0) (e5 u0))
  let e29 (u0 : M) : Prop := (t2 (e3 u0) (e5 u0))
  let e30 (u0 : M) : Prop := (t3 (e28 u0) (e29 u0))
  let e31  : (M → Prop) := (t81 (M := M) (e0) (a0))
  let e32 (u0 : M) : Prop := (t16 (M := M) u0 (e31))
  let e33  : (M → Prop) := (t81 (M := M) (e1) (a0))
  let e34 (u0 : M) : Prop := (t16 (M := M) u0 (e33))
  have v0 := fun z0 : M => p1423 (M := M) (e0) (a0) z0
  have v1 := fun z0 : M => p1423 (M := M) (e1) (a0) z0
  have v2 := fun z0 : M => p206 (e2 z0) (e3 z0) (e5 z0)
  have v3 := fun z0 : M => p1437 (M := M) z0 (fun w1 : M => (a2 w1))
  have v4 := fun z0 : M => p1437 (M := M) z0 (fun w1 : M => (a3 w1))
  have v5 := fun z0 : M => p378 (M := M) (fun w0 : M => (e7 z0 w0)) (fun w0 : M => (e9 z0 w0))
  have v6 := fun z0 : M => p1277 (M := M) z0 (a2 z0)
  have v7 := fun z0 : M => fun z1 : M => p54 (e13 z0 z1) (e7 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p1266 (M := M) (e14 z0 z1) z0 (e6 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p362 (M := M) (e14 z0 z1) (e4 z0) (e15 z1) z1 (v6 z1) (v8 z0 z1)
  have v10 := fun z0 : M => p1277 (M := M) z0 (a3 z0)
  have v11 := fun z0 : M => fun z1 : M => p54 (e13 z0 z1) (e9 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p1266 (M := M) (e16 z0 z1) z0 (e8 z1) (v11 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p362 (M := M) (e16 z0 z1) (e4 z0) (e17 z1) z1 (v10 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p54 (e13 z0 z1) (e18 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p574 (M := M) (e19 z0 z1) (e4 z0) z1 (a0) (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p64 (e5 z0) (e12 z1) (e18 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p119 (e19 z0 z1) (e5 z0) (e10 z1) (v15 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p65 (e5 z0) (e12 z1) (e18 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p6 (e19 z0 z1) (e10 z1) (e11 z1) (v17 z0 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p1247 (M := M) (e19 z0 z1) z1 (a2 z1) (a3 z1) (v19 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p349 (M := M) (e19 z0 z1) z0 (e6 z1) (e8 z1) (v20 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p231 (e13 z0 z1) (e18 z0 z1) (e7 z0 z1) (e9 z0 z1) (v9 z0 z1) (v13 z0 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p84 (e5 z0) (e12 z1) (e20 z0 z1) (v22 z0 z1)
  have v24 := fun z0 : M => p368 (M := M) (e5 z0) (fun w0 : M => (e12 w0)) (fun w0 : M => (e20 z0 w0)) ((fun w0 : M => v23 z0 w0))
  have v25 := fun z0 : M => p85 (e5 z0) (e21) (e22 z0) (v24 z0)
  have v26 := fun z0 : M => p10 (e23 z0) (e22 z0) (e26 z0) (v5 z0) (v25 z0)
  have v27 := fun z0 : M => p172 (e23 z0) (e24 z0) (e25 z0) (e2 z0) (e3 z0) (v3 z0) (v4 z0) (v26 z0)
  have v28 := fun z0 : M => p87 (e21) (e5 z0) (e27 z0) (e30 z0) (v2 z0) (v27 z0)
  have v29 := fun z0 : M => p172 (e21) (e28 z0) (e29 z0) (e32 z0) (e34 z0) (v0 z0) (v1 z0) (v28 z0)
  have v30 := p587 (M := M) (e31) (e33) (e21) ((fun w3 : M => v29 w3))
  exact v30
-- Actual MMB 1456 dmlam
theorem p1456 (a1 : M → M)  : (t17 (M := M) (t76 (M := M) (t82 (M := M) (fun x2_0 : M => (a1 x2_0)))) (t22 (M := M))) := by
  let e0  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e1  : (M → Prop) := (t76 (M := M) (e0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e3  : (M → Prop) := (t22 (M := M))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (e3))
  let e5 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e6 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e7  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e8 (u0 : M) : M := (t63 (M := M) u0 (e5 u0))
  let e10 (u0 : M) : Prop := (t16 (M := M) (e8 u0) (e0))
  let e11 (u0 : M) : Prop := (t16 (M := M) (e8 u0) (e7))
  let e12 (u0 : M) : Prop := (t3 (e10 u0) (e11 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e14 (u0 : M) : M := (t63 (M := M) u0 (e6 u0))
  let e15 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e8 u0) (e14 u1))
  let e16 (u0 : M) : Prop := (t10 (M := M) (e8 u0) (e8 u0))
  let e17 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e15 u0 x0_0)))
  let e18 (u0 : M) : Prop := (t3 (e2 u0) (e4 u0))
  let e19 (u0 : M) : Prop := (t0 (e4 u0) (e18 u0))
  have v0 := fun z0 : M => p140 (e2 z0) (e4 z0)
  have v1 := fun z0 : M => p1390 (M := M) (e0) z0 (e5 z0)
  have v2 := fun z0 : M => p573 (M := M) (e0) (e7) (e8 z0)
  have v3 := p1446 (M := M) (fun w0 : M => (a1 w0))
  have v4 := fun z0 : M => b3 ((show Prop from (t17 (M := M) (e0) (e7)))) (e12 z0) (v2 z0) (v3)
  have v5 := fun z0 : M => p1437 (M := M) (e8 z0) (fun w1 : M => (e6 w1))
  have v6 := fun z0 : M => fun z1 : M => p8 (e13 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p784 (M := M) (fun w0 : M => z1) (fun w0 : M => z0) (fun w0 : M => (a1 w0)) 0
  have v8 := fun z0 : M => fun z1 : M => p1243 (M := M) (e13 z0 z1) z1 z0 (e6 z1) (e5 z0) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p349 (M := M) (e13 z0 z1) (e8 z0) (e14 z1) (e8 z0) (v8 z0 z1)
  have v10 := fun z0 : M => p445 (M := M) z0 (fun w0 : M => (e15 z0 w0)) (e16 z0) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => p340 (M := M) (e8 z0)
  have v12 := fun z0 : M => b3 (e16 z0) (e17 z0) (v10 z0) (v11 z0)
  have v13 := fun z0 : M => p118 (e17 z0) (e11 z0) (v5 z0) (v12 z0)
  have v14 := fun z0 : M => p118 (e11 z0) (e10 z0) (v4 z0) (v13 z0)
  have v15 := fun z0 : M => b3 (e10 z0) (e2 z0) (v1 z0) (v14 z0)
  have v16 := fun z0 : M => b3 (e2 z0) (e19 z0) (v0 z0) (v15 z0)
  have v17 := fun z0 : M => p663 (M := M) z0
  have v18 := fun z0 : M => b3 (e4 z0) (e18 z0) (v16 z0) (v17 z0)
  have v19 := p586 (M := M) (e1) (e3) ((fun w2 : M => v18 w2))
  exact v19
-- Actual MMB 1457 dmreslam
theorem p1457 (a1 : M → (M → Prop)) (a2 : M → M)  : (∀ z0 : M, (t17 (M := M) (t76 (M := M) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (a2 x3_0))) (a1 z0))) (a1 z0))) := by
  let e0  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e1 (u0 : M) : (M → Prop) := (t81 (M := M) (e0) (a1 u0))
  let e2 (u0 : M) : (M → Prop) := (t76 (M := M) (e1 u0))
  let e3  : (M → Prop) := (t76 (M := M) (e0))
  let e4 (u0 : M) : (M → Prop) := (t19 (M := M) (e3) (a1 u0))
  let e5 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t17 (M := M) (e4 u0) (a1 u0))
  let e7 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (a1 u0))
  let e8 (u0 : M) : Prop := (t0 (e6 u0) (e7 u0))
  let e9  : (M → Prop) := (t22 (M := M))
  let e10 (u0 : M) : (M → Prop) := (t19 (M := M) (e9) (a1 u0))
  let e12 (u0 : M) : Prop := (t17 (M := M) (e4 u0) (e10 u0))
  let e13 (u0 : M) : Prop := (t17 (M := M) (e10 u0) (a1 u0))
  let e14 (u0 : M) : Prop := (t0 (e13 u0) (e6 u0))
  have v0 := fun z0 : M => p557 (M := M) (e2 z0) (e4 z0) (a1 z0)
  have v1 := fun z0 : M => p1429 (M := M) (a1 z0) (e0)
  have v2 := fun z0 : M => b3 (e5 z0) (e8 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p557 (M := M) (e4 z0) (e10 z0) (a1 z0)
  have v4 := fun z0 : M => p619 (M := M) (e3) (e9) (a1 z0)
  have v5 := p1456 (M := M) (fun w0 : M => (a2 w0))
  have v6 := fun z0 : M => b3 ((show Prop from (t17 (M := M) (e3) (e9)))) (e12 z0) (v4 z0) (v5)
  have v7 := fun z0 : M => b3 (e12 z0) (e14 z0) (v3 z0) (v6 z0)
  have v8 := fun z0 : M => p664 (M := M) (a1 z0)
  have v9 := fun z0 : M => b3 (e13 z0) (e6 z0) (v7 z0) (v8 z0)
  have v10 := fun z0 : M => b3 (e6 z0) (e7 z0) (v2 z0) (v9 z0)
  exact v10
-- Actual MMB 1458 rappeqd
theorem p1464 (a1 : M → (M → Prop)) (a2 : M → M) (h0 : (t23 (M := M) (fun x0_0 : M => (a1 x0_0)))) (h1 : (t24 (M := M) (fun x0_0 : M => (a2 x0_0)))) : (t23 (M := M) (fun x0_0 : M => (t83 (M := M) (a1 x0_0) (a2 x0_0)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) (a2 u1) u0)
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1 u1))
  let e2 (u0 : M) : (M → Prop) := (t83 (M := M) (a1 u0) (a2 u0))
  let e3  : Prop := (t23 (M := M) (fun x0_0 : M => (e2 x0_0)))
  have v0 := fun z0 : M => p674 (M := M) z0
  have v1 := fun z0 : M => p1249 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => z0) (h1) (v0 z0)
  have v2 := fun z0 : M => p683 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (a1 w0)) (v1 z0) (h0)
  have v3 := p685 (M := M) (fun w0 : M => (fun w1 : M => (e1 w1 w0))) ((fun w1 : M => v2 w1))
  have v4 : (e3) := (show (e3) from v3)
  exact v4
-- Actual MMB 1465 elrapp
theorem p1465 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t3 (t16 (M := M) (a2) (t83 (M := M) (a0) (a1))) (t16 (M := M) (t63 (M := M) (a1) (a2)) (a0))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e2  : M := (t63 (M := M) (a1) (a2))
  let e3 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (a0))
  let e4  : Prop := (t16 (M := M) (e2) (a0))
  let e7  : Prop := (t3 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t83 (M := M) (a0) (a1))))))) (e4))
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p1247 (M := M) (e0 z0) (a1) z0 (a2) (v0 z0)
  have v2 := fun z0 : M => p574 (M := M) (e0 z0) (e1 z0) (e2) (a0) (v1 z0)
  have v3 := p593 (M := M) (a2) (fun w0 : M => (e3 w0)) (e4) ((fun w0 : M => v2 w0))
  have v4 : (e7) := (show (e7) from v3)
  exact v4
-- Actual MMB 1466 rappsabs
theorem p1475 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (a1) (a3)) (t84 (M := M) (a2) (a4)))) := by
  let e0 (u0 : M) : M := (t63 (M := M) (a3) u0)
  let e1 (u0 : M) : M := (t63 (M := M) (a4) u0)
  let e2 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (a1))
  let e3 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (a2))
  let e9  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (a1) (a3)))) ((show M from (t84 (M := M) (a2) (a4))))))))
  have v0 := fun z0 : M => p1245 (M := M) (a0) (a3) (a4) z0 (h1)
  have v1 := fun z0 : M => p576 (M := M) (a0) (e0 z0) (e1 z0) (a1) (a2) (v0 z0) (h0)
  have v2 := p584 (M := M) (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v1 w1))
  have v3 := p748 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e3 x0_0))))) (v2)
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 1476 appeq
theorem p1477 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : M) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (a1) (a3)) (t84 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p1475 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1478 appeq1
theorem p1478 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t0 (t17 (M := M) (a0) (a1)) (t10 (M := M) (t84 (M := M) (a0) (a2)) (t84 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1477 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1479 appeq2d
theorem p1479 (a0 : Prop) (a1 : (M → Prop)) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (a1) (a2)) (t84 (M := M) (a1) (a3)))) := by
  have v0 := p562 (M := M) (a0) (a1)
  have v1 := p1475 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1480 appeq2
theorem p1480 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t84 (M := M) (a0) (a1)) (t84 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p1479 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1481 nfapp
theorem p1481 (a1 : M → (M → Prop)) (a2 : M → M) (h0 : (t23 (M := M) (fun x0_0 : M => (a1 x0_0)))) (h1 : (t24 (M := M) (fun x0_0 : M => (a2 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (t84 (M := M) (a1 x0_0) (a2 x0_0)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) (a2 u1) u0)
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1 u1))
  let e2 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0 u0)))
  let e3  : Prop := (t23 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4 (u0 : M) : M := (t84 (M := M) (a1 u0) (a2 u0))
  let e5  : Prop := (t24 (M := M) (fun x0_0 : M => (e4 x0_0)))
  have v0 := p1464 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (a2 w0)) (h0) (h1)
  have v1 : (e3) := (show (e3) from v0)
  have v2 := p755 (M := M) (fun w0 : M => (e2 w0)) (v1)
  have v3 : (e5) := (show (e5) from v2)
  exact v3
-- Actual MMB 1482 isfappd
theorem p1482 (a0 : (M → Prop)) (a1 : Prop) (a2 : M) (a3 : M) (h0 : (t0 (a1) (t72 (M := M) (a0)))) (h1 : (t0 (a1) (t16 (M := M) (t63 (M := M) (a2) (a3)) (a0)))) : (t0 (a1) (t10 (M := M) (t84 (M := M) (a0) (a2)) (a3))) := by
  let e0 (u0 : M) : M := (t63 (M := M) (a2) u0)
  let e1 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (a0))
  let e2  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (e2))
  let e4 (u0 : M) : M := (t63 (M := M) (a2) u0)
  let e5 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (a0))
  let e6 (u0 : M) : Prop := (t3 (e3 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t10 (M := M) (a3) u0)
  let e8 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e11  : Prop := (t0 (a1) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (a0) (a2)))) (a3)))))
  have v0 := fun z0 : M => p1465 (M := M) (a0) (a2) z0
  have v1 : (∀ z0 : M, (e6 z0)) := (show (∀ z0 : M, (e6 z0)) from v0)
  have v2 := fun z0 : M => p345 (M := M) (a3) z0
  have v3 := fun z0 : M => p1312 (M := M) (a0) (a1) (a2) (a3) z0 (h0) (h1)
  have v4 := fun z0 : M => p159 (a1) (e5 z0) (e7 z0) (e8 z0) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => p157 (a1) (e3 z0) (e5 z0) (e8 z0) (v1 z0) (v4 z0)
  have v6 := p750 (M := M) (e2) (a1) (a3) ((fun w3 : M => v5 w3))
  have v7 : (e11) := (show (e11) from v6)
  exact v7
-- Actual MMB 1483 isfappb
theorem p1484 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t0 (t8 (M := M) (fun x1_0 : M => (t3 (t16 (M := M) (t63 (M := M) (a2) x1_0) (a0)) (t16 (M := M) (t63 (M := M) (a2) x1_0) (a1))))) (t10 (M := M) (t84 (M := M) (a0) (a2)) (t84 (M := M) (a1) (a2)))) := by
  let e0 (u0 : M) : M := (t63 (M := M) (a2) u0)
  let e1 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (a0))
  let e2 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (a1))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4  : Prop := (t8 (M := M) (fun x0_0 : M => (e3 x0_0)))
  let e10  : Prop := (t0 (e4) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (a0) (a2)))) ((show M from (t84 (M := M) (a1) (a2))))))))
  have v0 := p583 (M := M) (fun w0 : M => (e1 w0)) (fun w0 : M => (e2 w0))
  have v1 := p748 (M := M) (e4) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e1 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0))))) (v0)
  have v2 : (e10) := (show (e10) from v1)
  exact v2
-- Actual MMB 1485 ndmapp
theorem p1490 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (t0 (t16 (M := M) (a2) (a0)) (t10 (M := M) (t84 (M := M) (t81 (M := M) (a1) (a0)) (a2)) (t84 (M := M) (a1) (a2)))) := by
  let e0  : (M → Prop) := (t81 (M := M) (a1) (a0))
  let e1 (u0 : M) : M := (t63 (M := M) (a2) u0)
  let e2 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (a1))
  let e3  : Prop := (t16 (M := M) (a2) (a0))
  let e4 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e0))
  let e5 (u0 : M) : Prop := (t2 (e2 u0) (e3))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e2 u0))
  have v0 := p1484 (M := M) (e0) (a1) (a2)
  have v1 := fun z0 : M => p1424 (M := M) (a1) (a0) (a2) z0
  have v2 := fun z0 : M => p182 (e2 z0) (e3)
  have v3 := fun z0 : M => p157 (e3) (e4 z0) (e5 z0) (e2 z0) (v1 z0) (v2 z0)
  have v4 := p338 (M := M) (e3) (fun w0 : M => (e6 w0)) ((fun w0 : M => v3 w0))
  have v5 := p10 (e3) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e6 x0_0))))) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (e0) (a2)))) ((show M from (t84 (M := M) (a1) (a2))))))) (v0) (v4)
  exact v5
-- Actual MMB 1491 appelima
theorem p1492 (a1 : M → M) (a2 : M → M)  : (∀ z0 : M, (t10 (M := M) (t84 (M := M) (t82 (M := M) (fun x2_0 : M => (a1 x2_0))) (a2 z0)) (t43 (M := M) (a2 z0) (fun x1_1 : M => (a1 x1_1))))) := by
  let e0  : Prop := (t6)
  let e1  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e3 (u0 : M) : M := (t63 (M := M) u0 (a1 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e3 u1))
  let e5 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e6 (u0 : M) : M := (t63 (M := M) u0 (e5 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e8 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e6 u0))
  let e9 (u0 : M) : M := (t43 (M := M) (a2 u0) (fun x0_1 : M => (a1 x0_1)))
  let e10 (u0 : M) : M := (t63 (M := M) (a2 u0) (e9 u0))
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e10 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e10 u1) (e6 u0))
  let e13 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e14 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e8 x0_0 u0)))
  let e15 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e12 x0_0 u0)))
  let e16 (u0 : M) : Prop := (t16 (M := M) (e10 u0) (e1))
  let e17 (u0 : M) : Prop := (t3 (e16 u0) (e15 u0))
  let e18 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e19 (u0 : M) : Prop := (t10 (M := M) (e10 u0) (e10 u0))
  let e20 (u0 : M) : M := (t84 (M := M) (e1) (a2 u0))
  let e21 (u0 : M) : Prop := (t10 (M := M) (e20 u0) (e9 u0))
  have v0 := p1448 (M := M) (fun w0 : M => (a1 w0))
  have v1 := p4 (e0) ((show Prop from (t72 (M := M) (e1)))) (v0)
  have v2 := fun z0 : M => fun z1 : M => p405 (M := M) (e4 z0 z1)
  have v3 := fun z0 : M => p674 (M := M) z0
  have v4 := fun z0 : M => p775 (M := M) z0 (fun w0 : M => (a1 w0))
  have v5 := fun z0 : M => p1249 (M := M) (fun w0 : M => z0) (fun w0 : M => (e5 z0)) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p680 (M := M) z1 (fun w1 : M => (e6 z0)) (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p8 (e7 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p773 (M := M) z0 (fun w0 : M => (a1 w0)) z1
  have v9 := fun z0 : M => fun z1 : M => p1243 (M := M) (e7 z0 z1) z1 z0 (a1 z1) (e5 z0) (v7 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => p349 (M := M) (e7 z0 z2) z1 (e3 z2) (e6 z0) (v9 z0 z2)
  have v11 := fun z0 : M => p482 (M := M) (fun w0 : M => (fun w1 : M => (e4 z0 w0))) (fun w0 : M => (fun w1 : M => (e8 w1 z0))) ((fun w0 : M => v2 z0 w0)) ((fun w1 : M => v6 w1 z0)) ((fun w0 : M => (fun w1 : M => v10 w1 z0 w0))) 0 0
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => p346 (M := M) z1 (e10 z2) (e6 z0)
  have v13 := fun z0 : M => fun z1 : M => p379 (M := M) (e11 z0 z1) (fun w1 : M => (e8 w1 z0)) (fun w1 : M => (e12 w1 z1)) ((fun w1 : M => v12 w1 z0 z1))
  have v14 := fun z0 : M => fun z1 : M => p157 (e11 z0 z1) (e13 z0) (e14 z0) (e15 z1) (v11 z0) (v13 z0 z1)
  have v15 := fun z0 : M => p593 (M := M) (e10 z0) (fun w0 : M => (e13 w0)) (e15 z0) ((fun w0 : M => v14 w0 z0))
  have v16 : (∀ z0 : M, (e17 z0)) := (show (∀ z0 : M, (e17 z0)) from v15)
  have v17 := fun z0 : M => fun z1 : M => p8 (e18 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p784 (M := M) (fun w0 : M => z0) (fun w0 : M => (a2 w0)) (fun w0 : M => (a1 w0)) z1
  have v19 := fun z0 : M => fun z1 : M => p1243 (M := M) (e18 z0 z1) z0 (a2 z1) (e5 z0) (e9 z1) (v17 z0 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p349 (M := M) (e18 z0 z1) (e10 z1) (e6 z0) (e10 z1) (v19 z0 z1)
  have v21 := fun z0 : M => p445 (M := M) (a2 z0) (fun w0 : M => (e12 w0 z0)) (e19 z0) ((fun w0 : M => v20 w0 z0))
  have v22 := fun z0 : M => p340 (M := M) (e10 z0)
  have v23 := fun z0 : M => b3 (e19 z0) (e15 z0) (v21 z0) (v22 z0)
  have v24 := fun z0 : M => p118 (e15 z0) (e16 z0) (v16 z0) (v23 z0)
  have v25 := fun z0 : M => p4 (e0) (e16 z0) (v24 z0)
  have v26 := fun z0 : M => p1482 (M := M) (e1) (e0) (a2 z0) (e9 z0) (v1) (v25 z0)
  have v27 := fun z0 : M => p318 (e21 z0) (v26 z0)
  exact v27
-- Actual MMB 1493 applam
theorem p1493 (a1 : M → M)  : (∀ z0 : M, (t10 (M := M) (t84 (M := M) (t82 (M := M) (fun x2_0 : M => (a1 x2_0))) z0) (a1 z0))) := by
  let e1 (u0 : M) : M := (t84 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a1 x0_0))))) u0)
  let e2 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e3 (u0 : M) : Prop := (t10 (M := M) (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a1 u0))
  let e5 (u0 : M) : Prop := (t10 (M := M) (e1 u0) (a1 u0))
  let e6 (u0 : M) : Prop := (t0 (e4 u0) (e5 u0))
  have v0 := fun z0 : M => p342 (M := M) (e1 z0) (e2 z0) (a1 z0)
  have v1 := fun z0 : M => p1492 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => w0) z0
  have v2 := fun z0 : M => b3 (e3 z0) (e6 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p786 (M := M) (fun w0 : M => (a1 w0)) z0
  have v4 := fun z0 : M => b3 (e4 z0) (e5 z0) (v2 z0) (v3 z0)
  exact v4
-- Actual MMB 1494 applame
theorem p1494 (a0 : M) (a1 : M) (a3 : M → M) (h0 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a0)) (t10 (M := M) (a3 z0) (a1))))) : (t10 (M := M) (t84 (M := M) (t82 (M := M) (fun x2_0 : M => (a3 x2_0))) (a0)) (a1)) := by
  let e1  : M := (t84 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a3 x0_0))))) (a0))
  let e2  : M := (t43 (M := M) (a0) (fun x0_1 : M => (a3 x0_1)))
  let e4  : Prop := (t10 (M := M) (e2) (a1))
  let e5  : Prop := (t10 (M := M) (e1) (a1))
  have v0 := p342 (M := M) (e1) (e2) (a1)
  have v1 := p1492 (M := M) (fun w0 : M => (a3 w0)) (fun w0 : M => (a0)) 0
  have v2 := b3 ((show Prop from (t10 (M := M) (e1) (e2)))) ((show Prop from (t0 (e4) (e5)))) (v0) (v1)
  have v3 := p782 (M := M) (a0) (fun w0 : M => (a3 w0)) (a1) ((fun w0 : M => h0 w0))
  have v4 := b3 (e4) (e5) (v2) (v3)
  exact v4
-- Actual MMB 1495 applamed
theorem p1495 (a0 : Prop) (a1 : M) (a2 : M) (a4 : M → M) (h0 : (∀ z0 : M, (t0 (t2 (a0) (t10 (M := M) z0 (a1))) (t10 (M := M) (a4 z0) (a2))))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (t82 (M := M) (fun x3_0 : M => (a4 x3_0))) (a1)) (a2))) := by
  have v0 := p1492 (M := M) (fun w0 : M => (a4 w0)) (fun w0 : M => (a1)) 0
  have v1 := p783 (M := M) (a0) (a1) (fun w1 : M => (a4 w1)) (a2) ((fun w1 : M => h0 w1))
  have v2 := p360 (M := M) (a0) ((show M from (t84 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a4 x0_0))))) (a1)))) ((show M from (t43 (M := M) (a1) (fun x0_1 : M => (a4 x0_1))))) (a2) (v0) (v1)
  exact v2
-- Actual MMB 1496 applamed1
theorem p1498 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t3 (t17 (M := M) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (t84 (M := M) (a1) x3_0))) (a0)) (a1)) (t2 (t72 (M := M) (a1)) (t17 (M := M) (t76 (M := M) (a1)) (a0)))) := by
  let e0 (u0 : M) : M := (t84 (M := M) (a1) u0)
  let e1  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e3  : (M → Prop) := (t81 (M := M) (e1) (a0))
  let e5  : Prop := (t17 (M := M) (e3) (a1))
  let e6  : Prop := (t72 (M := M) (a1))
  let e7  : (M → Prop) := (t76 (M := M) (e3))
  let e9  : (M → Prop) := (t76 (M := M) (a1))
  let e10  : Prop := (t17 (M := M) (e9) (a0))
  let e11  : Prop := (t2 (e6) (e10))
  let e12 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e13 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (e1))
  let e14 (u0 : M) : Prop := (t16 (M := M) u0 (e9))
  let e15 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e16 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (a1))
  let e17 (u0 : M) : M := (t63 (M := M) u0 (e0 u0))
  let e18 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u2 (e12 u0 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e17 u1))
  let e20 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e12 u0 u1) (e17 u2))
  let e21 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e19 u0 x0_0)))
  let e22 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e20 u0 u1 x0_0)))
  let e23 (u0 : M) (u1 : M) : Prop := (t3 (e13 u0 u1) (e22 u0 u1))
  let e24 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e25 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e0 u1))
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e24 u0 u2) (e25 u1 u2))
  let e27 (u0 : M) : Prop := (t16 (M := M) u0 (e9))
  let e28 (u0 : M) : Prop := (t16 (M := M) (e17 u0) (a1))
  let e29 (u0 : M) (u1 : M) : M := (t63 (M := M) u1 u0)
  let e30 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e29 u0 u1) (a1))
  let e31 (u0 : M) (u1 : M) : Prop := (t2 (e11) (e30 u0 u1))
  let e32 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e30 x0_0 u0)))
  let e33 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0) (e16 u0 u1))
  let e34 (u0 : M) : Prop := (t0 (e27 u0) (e28 u0))
  let e35 (u0 : M) (u1 : M) : Prop := (t0 (e13 u0 u1) (e33 u0 u1))
  let e36 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e14 u0))
  let e37 (u0 : M) (u1 : M) : Prop := (t0 (e36 u0 u1) (e16 u0 u1))
  let e38 (u0 : M) (u1 : M) : Prop := (t2 (e11) (e16 u0 u1))
  let e39 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e40 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e38 u0 u1) (e39 u0 u2))
  let e41 (u0 : M) : M := (t84 (M := M) (a1) u0)
  let e42 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0 u1) (e15 u0))
  let e43 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (e3))
  have v0 := p1428 (M := M) (a0) (e1)
  have v1 := p1448 (M := M) (fun w0 : M => (e0 w0))
  have v2 := ((v0) (v1))
  have v3 := p1309 (M := M) (e3) (a1)
  have v4 := p121 (e5) ((show Prop from (t72 (M := M) (e3)))) (e6) (v2) (v3)
  have v5 := p1377 (M := M) (e3) (a1)
  have v6 := p1457 (M := M) (fun w0 : M => (a0)) (fun w0 : M => (e0 w0)) 0
  have v7 := p4 (e5) ((show Prop from (t17 (M := M) (e7) (a0)))) (v6)
  have v8 := p561 (M := M) (e9) (e7) (a0) (e5) (v5) (v7)
  have v9 := p58 (e5) (e6) (e10) (v4) (v8)
  have v10 := fun z0 : M => fun z1 : M => p1424 (M := M) (e1) (a0) z0 z1
  have v11 := p54 (e6) (e10)
  have v12 := fun z0 : M => p575 (M := M) (e11) z0 (e9) (a0) (v11)
  have v13 := fun z0 : M => fun z1 : M => p201 (e11) (e13 z0 z1) (e14 z0) (e15 z0) (v12 z0)
  have v14 := fun z0 : M => fun z1 : M => p239 (e13 z0 z1) (e14 z0) (e16 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p346 (M := M) z2 (e12 z0 z1) (e17 z3)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e18 z0 z1 z2) (fun w1 : M => (e19 z2 w1)) (fun w1 : M => (e20 z0 z1 w1)) ((fun w1 : M => v15 z0 z1 z2 w1))
  have v17 := fun z0 : M => fun z1 : M => p593 (M := M) (e12 z0 z1) (fun w0 : M => (e21 w0)) (e22 z0 z1) ((fun w0 : M => v16 z0 z1 w0))
  have v18 : (∀ z0 : M, (∀ z1 : M, (e23 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e23 z0 z1))) from v17)
  have v19 := fun z0 : M => fun z1 : M => fun z2 : M => p1253 (M := M) z0 z2 z1 (e0 z2)
  have v20 := fun z0 : M => fun z1 : M => fun z2 : M => p53 (e24 z0 z2) (e25 z1 z2)
  have v21 := fun z0 : M => fun z1 : M => fun z2 : M => p155 (e20 z0 z1 z2) (e26 z0 z1 z2) (e24 z0 z2) (v19 z0 z1 z2) (v20 z0 z1 z2)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p574 (M := M) (e20 z0 z1 z2) z0 z2 (e9) (v21 z0 z1 z2)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a1) (e12 z0 z1) (e17 z2)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e20 z0 z1 z2) (e14 z0) (e27 z2) (e16 z0 z1) (e28 z2) (v22 z0 z1 z2) (v23 z0 z1 z2)
  have v25 := fun z0 : M => p1388 (M := M) (a1) z0
  have v26 := fun z0 : M => fun z1 : M => p64 (e6) (e10) (e30 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p54 (e11) (e30 z0 z1)
  have v28 := fun z0 : M => fun z1 : M => p1482 (M := M) (a1) (e31 z0 z1) z1 z0 (v26 z0 z1) (v27 z0 z1)
  have v29 := fun z0 : M => fun z1 : M => p1247 (M := M) (e31 z0 z1) z1 (e0 z1) z0 (v28 z0 z1)
  have v30 := fun z0 : M => fun z1 : M => p574 (M := M) (e31 z0 z1) (e17 z1) (e29 z0 z1) (a1) (v29 z0 z1)
  have v31 := fun z0 : M => fun z1 : M => p120 (e31 z0 z1) (e30 z0 z1) (e28 z1) (v30 z0 z1) (v27 z0 z1)
  have v32 := fun z0 : M => p425 (M := M) (e11) (fun w0 : M => (e30 w0 z0)) (e28 z0) ((fun w0 : M => v31 w0 z0))
  have v33 := fun z0 : M => p161 (e11) (e27 z0) (e32 z0) (e28 z0) (v25 z0) (v32 z0)
  have v34 := fun z0 : M => fun z1 : M => fun z2 : M => p165 (e11) (e33 z0 z1) (e20 z0 z1 z2) (e34 z2) (v24 z0 z1 z2) (v33 z2)
  have v35 := fun z0 : M => fun z1 : M => p424 (M := M) (e11) (fun w0 : M => (e20 z0 z1 w0)) (e33 z0 z1) ((fun w0 : M => v34 z0 z1 w0))
  have v36 := fun z0 : M => fun z1 : M => p161 (e11) (e13 z0 z1) (e22 z0 z1) (e33 z0 z1) (v18 z0 z1) (v35 z0 z1)
  have v37 := fun z0 : M => fun z1 : M => p154 (e11) (e35 z0 z1) (e37 z0 z1) (v14 z0 z1) (v36 z0 z1)
  have v38 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e38 z0 z1) (e39 z0 z2)
  have v39 := fun z0 : M => fun z1 : M => fun z2 : M => p1479 (M := M) (e40 z0 z1 z2) (a1) z2 z0 (v38 z0 z1 z2)
  have v40 := fun z0 : M => fun z1 : M => fun z2 : M => p75 (e6) (e10) (e16 z0 z1) (e39 z0 z2)
  have v41 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e11) (e16 z0 z1) (e39 z0 z2)
  have v42 := fun z0 : M => fun z1 : M => fun z2 : M => p1482 (M := M) (a1) (e40 z0 z1 z2) z0 z1 (v40 z0 z1 z2) (v41 z0 z1 z2)
  have v43 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (M := M) (e40 z0 z1 z2) (e0 z2) (e41 z0) z1 (v39 z0 z1 z2) (v42 z0 z1 z2)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p1243 (M := M) (e40 z0 z1 z2) z2 z0 (e0 z2) z1 (v38 z0 z1 z2) (v43 z0 z1 z2)
  have v45 := fun z0 : M => fun z1 : M => fun z2 : M => p356 (M := M) (e40 z0 z1 z2) (e17 z2) (e12 z0 z1) (v44 z0 z1 z2)
  have v46 := fun z0 : M => fun z1 : M => p442 (M := M) (e38 z0 z1) z0 (fun w0 : M => (e20 z0 z1 w0)) ((fun w0 : M => v45 z0 z1 w0))
  have v47 := fun z0 : M => fun z1 : M => p154 (e38 z0 z1) (e22 z0 z1) (e13 z0 z1) (v18 z0 z1) (v46 z0 z1)
  have v48 := fun z0 : M => fun z1 : M => p1390 (M := M) (a1) z0 z1
  have v49 := fun z0 : M => fun z1 : M => p63 (e11) (e16 z0 z1) (e14 z0) (v48 z0 z1)
  have v50 := fun z0 : M => fun z1 : M => p58 (e38 z0 z1) (e13 z0 z1) (e14 z0) (v47 z0 z1) (v49 z0 z1)
  have v51 := fun z0 : M => fun z1 : M => p84 (e11) (e16 z0 z1) (e36 z0 z1) (v50 z0 z1)
  have v52 := fun z0 : M => fun z1 : M => p113 (e11) (e36 z0 z1) (e16 z0 z1) (v37 z0 z1) (v51 z0 z1)
  have v53 := fun z0 : M => fun z1 : M => p147 (e11) (e42 z0 z1) (e36 z0 z1) (e16 z0 z1) (v13 z0 z1) (v52 z0 z1)
  have v54 := fun z0 : M => fun z1 : M => p157 (e11) (e43 z0 z1) (e42 z0 z1) (e16 z0 z1) (v10 z0 z1) (v53 z0 z1)
  have v55 := p1283 (M := M) (e3) (a1) (e11) ((fun w3 : M => (fun w4 : M => v54 w3 w4)))
  have v56 := p112 (e5) (e11) (v9) (v55)
  exact v56
-- Actual MMB 1499 lamapp
theorem p1499 (a0 : (M → Prop))  : (t3 (t17 (M := M) (t81 (M := M) (t82 (M := M) (fun x3_0 : M => (t84 (M := M) (a0) x3_0))) (t76 (M := M) (a0))) (a0)) (t72 (M := M) (a0))) := by
  let e0 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e2  : (M → Prop) := (t76 (M := M) (a0))
  let e5  : Prop := (t72 (M := M) (a0))
  let e6  : Prop := (t17 (M := M) (e2) (e2))
  have v0 := p149 ((show Prop from (t17 (M := M) ((show (M → Prop) from (t81 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (e0 x0_0))))) (e2)))) (a0)))) ((show Prop from (t2 (e5) (e6)))) (e5)
  have v1 := p1498 (M := M) (e2) (a0)
  have v2 := ((v0) (v1))
  have v3 := p182 (e5) (e6)
  have v4 := p554 (M := M) (e2)
  have v5 := ((v3) (v4))
  have v6 := ((v2) (v5))
  exact v6
-- Actual MMB 1500 caseeqd
theorem p1530 (a0 : Prop) (a2 : M → (M → Prop)) (a3 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (a0) (t17 (M := M) (a2 z0) (a3 z0))))) : (t0 (a0) (t17 (M := M) (t89 (M := M) (fun x2_0 : M => (a2 x2_0))) (t89 (M := M) (fun x2_0 : M => (a3 x2_0))))) := by
  let e0 (u0 : M) : M := (t64 (M := M) u0)
  let e1 (u0 : M) : M := (t65 (M := M) u0)
  let e2 (u0 : M) (u1 : M) : M := (t63 (M := M) (e1 u0) u1)
  let e3 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a2 x0_1)))
  let e4 (u0 : M) : (M → Prop) := (t25 (M := M) (e0 u0) (fun x0_1 : M => (a3 x0_1)))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (e3 u0))
  let e6 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (e4 u0))
  let e7 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 u0 x0_0)))
  let e8 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e12  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (a3 x0_0)))))))))
  have v0 := fun z0 : M => p710 (M := M) (a0) (fun w1 : M => (e0 z0)) (fun w1 : M => (a2 w1)) (fun w1 : M => (a3 w1)) ((fun w1 : M => h0 w1)) 0
  have v1 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e2 z0 z1) (e3 z0) (e4 z0) (v0 z0)
  have v2 := fun z0 : M => p584 (M := M) (a0) (fun w1 : M => (e5 z0 w1)) (fun w1 : M => (e6 z0 w1)) ((fun w1 : M => v1 z0 w1))
  have v3 := p1314 (M := M) (a0) (fun w1 : M => (e7 w1)) (fun w1 : M => (e8 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e12) := (show (e12) from v3)
  exact v4
-- Actual MMB 1531 prelslams
theorem p1531 (a0 : M) (a1 : M) (a3 : M) (a4 : M → (M → Prop))  : (t3 (t16 (M := M) (t63 (M := M) (t63 (M := M) (a0) (a1)) (a3)) (t89 (M := M) (fun x2_0 : M => (a4 x2_0)))) (t16 (M := M) (t63 (M := M) (a1) (a3)) (t25 (M := M) (a0) (fun x2_1 : M => (a4 x2_1))))) := by
  let e0  : M := (t63 (M := M) (a0) (a1))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e2 (u0 : M) : M := (t65 (M := M) u0)
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e5 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a1))
  let e6 (u0 : M) (u1 : M) : Prop := (t2 (e1 u0) (e4 u1))
  let e7 (u0 : M) : M := (t64 (M := M) u0)
  let e9 (u0 : M) : (M → Prop) := (t25 (M := M) (e7 u0) (fun x0_1 : M => (a4 x0_1)))
  let e10  : (M → Prop) := (t25 (M := M) (a0) (fun x0_1 : M => (a4 x0_1)))
  let e11 (u0 : M) : Prop := (t17 (M := M) (e9 u0) (e10))
  let e12 (u0 : M) (u1 : M) : M := (t63 (M := M) (e2 u0) u1)
  let e13  : M := (t63 (M := M) (a1) (a3))
  let e14 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (e9 u0))
  let e15  : Prop := (t16 (M := M) (e13) (e10))
  let e16 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e14 u0 x0_0)))
  let e20  : Prop := (t3 ((show Prop from (t16 (M := M) ((show M from (t63 (M := M) (e0) (a3)))) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (a4 x0_0)))))))) (e15))
  have v0 := p1278 (M := M) (a0) (a1)
  have v1 := fun z0 : M => p1269 (M := M) z0 (e0)
  have v2 := fun z0 : M => p362 (M := M) (e1 z0) (e2 z0) ((show M from (t65 (M := M) (e0)))) (a1) (v0) (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p62 (e1 z0) (e4 z1) (e5 z0) (v2 z0)
  have v4 := fun z0 : M => fun z1 : M => p54 (e1 z0) (e4 z1)
  have v5 := fun z0 : M => fun z1 : M => p1243 (M := M) (e6 z0 z1) (e2 z0) (a1) z1 (a3) (v3 z0 z1) (v4 z0 z1)
  have v6 := p1277 (M := M) (a0) (a1)
  have v7 := fun z0 : M => p1267 (M := M) z0 (e0)
  have v8 := fun z0 : M => p362 (M := M) (e1 z0) (e7 z0) ((show M from (t64 (M := M) (e0)))) (a0) (v6) (v7 z0)
  have v9 := fun z0 : M => p709 (M := M) (e1 z0) (e7 z0) (a0) (fun w1 : M => (a4 w1)) (v8 z0)
  have v10 := fun z0 : M => fun z1 : M => p62 (e1 z0) (e4 z1) (e11 z0) (v9 z0)
  have v11 := fun z0 : M => fun z1 : M => p576 (M := M) (e6 z0 z1) (e12 z0 z1) (e13) (e9 z0) (e10) (v5 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => p594 (M := M) (e1 z0) (a3) (fun w1 : M => (e14 z0 w1)) (e15) ((fun w1 : M => v11 z0 w1))
  have v13 := p1324 (M := M) (e0) (a3) (e15) (fun w3 : M => (e16 w3)) ((fun w3 : M => v12 w3))
  have v14 : (e20) := (show (e20) from v13)
  exact v14
-- Actual MMB 1532 rappslams
theorem p1532 (a0 : M) (a1 : M) (a3 : M → (M → Prop))  : (t17 (M := M) (t83 (M := M) (t89 (M := M) (fun x2_0 : M => (a3 x2_0))) (t63 (M := M) (a0) (a1))) (t83 (M := M) (t25 (M := M) (a0) (fun x2_1 : M => (a3 x2_1))) (a1))) := by
  let e0  : M := (t63 (M := M) (a0) (a1))
  let e1 (u0 : M) : M := (t63 (M := M) (e0) u0)
  let e2  : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e2))
  let e4 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e5  : (M → Prop) := (t25 (M := M) (a0) (fun x0_1 : M => (a3 x0_1)))
  let e6 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e5))
  let e9  : Prop := (t17 (M := M) ((show (M → Prop) from (t83 (M := M) (e2) (e0)))) ((show (M → Prop) from (t83 (M := M) (e5) (a1)))))
  have v0 := fun z0 : M => p1531 (M := M) (a0) (a1) z0 (fun w2 : M => (a3 w2))
  have v1 := p585 (M := M) (fun w0 : M => (e3 w0)) (fun w0 : M => (e6 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e9) := (show (e9) from v1)
  exact v2
-- Actual MMB 1533 appslams
theorem p1533 (a0 : M) (a1 : M) (a3 : M → (M → Prop))  : (t10 (M := M) (t84 (M := M) (t89 (M := M) (fun x2_0 : M => (a3 x2_0))) (t63 (M := M) (a0) (a1))) (t84 (M := M) (t25 (M := M) (a0) (fun x2_1 : M => (a3 x2_1))) (a1))) := by
  let e0  : M := (t63 (M := M) (a0) (a1))
  let e1 (u0 : M) : M := (t63 (M := M) (e0) u0)
  let e2  : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) (e1 u0) (e2))
  let e4  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e3 x0_0)))
  let e5 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e6  : (M → Prop) := (t25 (M := M) (a0) (fun x0_1 : M => (a3 x0_1)))
  let e7 (u0 : M) : Prop := (t16 (M := M) (e5 u0) (e6))
  let e8  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e7 x0_0)))
  let e9  : Prop := (t17 (M := M) (e4) (e8))
  let e13  : Prop := (t0 (e9) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (e2) (e0)))) ((show M from (t84 (M := M) (e6) (a1))))))))
  have v0 := p749 (M := M) (e4) (e8)
  have v1 : (e13) := (show (e13) from v0)
  have v2 := p1532 (M := M) (a0) (a1) (fun w2 : M => (a3 w2))
  have v3 : (e9) := (show (e9) from v2)
  have v4 := ((v1) (v3))
  exact v4
-- Actual MMB 1534 rappslam
theorem p1537 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a5 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (t2 (a0) (t10 (M := M) z0 (a1))) (t10 (M := M) (t84 (M := M) (a5 z0) (a2)) (a3))))) : (t0 (a0) (t10 (M := M) (t84 (M := M) (t89 (M := M) (fun x3_0 : M => (a5 x3_0))) (t63 (M := M) (a1) (a2))) (a3))) := by
  let e0  : (M → Prop) := (t25 (M := M) (a1) (fun x0_1 : M => (a5 x0_1)))
  let e1  : M := (t84 (M := M) (e0) (a2))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t17 (M := M) (a5 u0) (e0))
  let e4 (u0 : M) : Prop := (t2 (a0) (e2 u0))
  let e5 (u0 : M) : M := (t84 (M := M) (a5 u0) (a2))
  let e6  : Prop := (t10 (M := M) (e1) (a3))
  have v0 := p1533 (M := M) (a1) (a2) (fun w2 : M => (a5 w2))
  have v1 := b330 (M := M) (a1)
  have v2 := p405 (M := M) (a0)
  have v3 := p706 (M := M) (a1) (fun w0 : M => (a5 w0))
  have v4 := p674 (M := M) (a2)
  have v5 := p1481 (M := M) (fun w0 : M => (e0)) (fun w0 : M => (a2)) (v3) (v4)
  have v6 := p674 (M := M) (a3)
  have v7 := p679 (M := M) (fun w0 : M => (e1)) (fun w0 : M => (a3)) (v5) (v6)
  have v8 := fun z0 : M => p704 (M := M) (a1) (fun w0 : M => (a5 w0)) z0
  have v9 := fun z0 : M => p63 (a0) (e2 z0) (e3 z0) (v8 z0)
  have v10 := fun z0 : M => p1477 (M := M) (e4 z0) (a5 z0) (e0) (a2) (v9 z0)
  have v11 := fun z0 : M => p353 (M := M) (e4 z0) (e1) (e5 z0) (a3) (v10 z0) (h0 z0)
  have v12 := fun z0 : M => p84 (a0) (e2 z0) (e6) (v11 z0)
  have v13 := p421 (M := M) (fun w0 : M => (a0)) (fun w0 : M => (e2 w0)) (fun w0 : M => (e6)) (v2) (v7) ((fun w0 : M => v12 w0)) 0
  have v14 := p7 (a0) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e2 x0_0))))) (e6) (v1) (v13)
  have v15 := p360 (M := M) (a0) ((show M from (t84 (M := M) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (a5 x0_0))))) ((show M from (t63 (M := M) (a1) (a2))))))) (e1) (a3) (v0) (v14)
  exact v15
-- Actual MMB 1538 rappslame
theorem p1539 (a0 : M) (a1 : M) (a2 : M) (a4 : M → (M → Prop)) (h0 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a0)) (t10 (M := M) (t84 (M := M) (a4 z0) (a1)) (a2))))) : (t10 (M := M) (t84 (M := M) (t89 (M := M) (fun x2_0 : M => (a4 x2_0))) (t63 (M := M) (a0) (a1))) (a2)) := by
  let e0  : Prop := (t6)
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e2 (u0 : M) : M := (t84 (M := M) (a4 u0) (a1))
  let e3 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a2))
  have v0 := fun z0 : M => p63 (e0) (e1 z0) (e3 z0) (h0 z0)
  have v1 := p1537 (M := M) (e0) (a0) (a1) (a2) (fun w4 : M => (a4 w4)) ((fun w4 : M => v0 w4))
  have v2 := p318 ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (a4 x0_0))))) ((show M from (t63 (M := M) (a0) (a1))))))) (a2)))) (v1)
  exact v2
-- Actual MMB 1540 leasteqd
theorem p1540 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t90 (M := M) (a1)) (t90 (M := M) (a2)))) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e2 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e2 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e2 u0 u1))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e6 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e7 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e9 (u0 : M) : Prop := (t2 (e5 u0) (e7 u0))
  let e10 (u0 : M) : Prop := (t2 (e6 u0) (e8 u0))
  let e16  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t90 (M := M) (a1)))) ((show M from (t90 (M := M) (a2))))))))
  have v0 := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v2 := fun z0 : M => fun z1 : M => p191 (a0) (e0 z1) (e1 z1) (e2 z0 z1) (v1 z1)
  have v3 := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e4 z0 w1)) ((fun w1 : M => v2 z0 w1))
  have v4 := fun z0 : M => p196 (a0) (e5 z0) (e6 z0) (e7 z0) (e8 z0) (v0 z0) (v3 z0)
  have v5 := p584 (M := M) (a0) (fun w1 : M => (e9 w1)) (fun w1 : M => (e10 w1)) ((fun w1 : M => v4 w1))
  have v6 := p748 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e10 x0_0))))) (v5)
  have v7 : (e16) := (show (e16) from v6)
  exact v7
-- Actual MMB 1541 leasteq

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLeastInductionCertificate (from ProofSources/ModelLeastInductionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def selectUnary {k} (j : Fin k) (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat k :=
 Rew.bind (L := ℒₒᵣ) ![Semiterm.bvar j] Semiterm.fvar ▹ φ

lemma selectUnary_eval {k} (j : Fin k) (φ : ArithmeticSemiformula Nat 1)
 (v : Fin k → M) (e : Nat → M) :
 (selectUnary j φ).Eval v e ↔ φ.Eval ![v j] e := by
 rw [selectUnary,Semiformula.eval_rew]
 have hb : Semiterm.val v e ∘ (Rew.bind (L := ℒₒᵣ) ![Semiterm.bvar j] Semiterm.fvar) ∘ Semiterm.bvar = ![v j] := by
   funext i; exact Fin.cases rfl (fun i => Fin.elim0 i) i
 have hf : Semiterm.val v e ∘ (Rew.bind (L := ℒₒᵣ) ![Semiterm.bvar j] Semiterm.fvar) ∘ Semiterm.fvar = e := by funext i; rfl
 rw [hb,hf]

def leastInductionFormula (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 1 :=
 (∼(∀¹ (selectUnary 0 φ 🡒 (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]))))) 🡒
 ∃¹ (selectUnary 0 φ ⋏ (∀¹ (selectUnary 0 φ 🡒 (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])))))

def FormulaCertificate.leastInduction {e : Nat → M} {P : M → Prop}
 (p : FormulaCertificate e 1 (fun v => P (v 0))) :
 FormulaCertificate e 1 (fun v =>
   (¬∀y,P y → ∃q,(v 0+1)+q=y) → ∃z,P z ∧ ∀y,P y → ∃q,z+q=y) where
 formula := leastInductionFormula p.formula
 correct := by
   intro v
   simp only [leastInductionFormula]
   simp [selectUnary_eval,←p.correct]
end ZF209.MM0ModelPeano
end

section
/-! unit: ModelReplay1844 (from ProofSources/ModelReplay1844.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1542 leastlem
theorem p1542 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t0 (t16 (M := M) (a1) (a0)) (t2 (t16 (M := M) (t90 (M := M) (a0)) (a0)) (t8 (M := M) (fun x2_0 : M => (t0 (t16 (M := M) x2_0 (a0)) (t47 (M := M) (t90 (M := M) (a0)) x2_0)))))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u0 u1)
  let e3 (u0 : M) : Prop := (t48 (M := M) (a1) u0)
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e2 u0 u1))
  let e5 (u0 : M) : Prop := (t0 (e1 u0) (e3 u0))
  let e6 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e7  : Prop := (t8 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e9 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e10 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e9 u0 u1))
  let e11 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e10 u0 x0_0)))
  let e12 (u0 : M) : Prop := (t2 (e8 u0) (e11 u0))
  let e13  : Prop := (t9 (M := M) (fun x0_0 : M => (e12 x0_0)))
  let e14  : M := (t28 (M := M))
  let e15 (u0 : M) : Prop := (t10 (M := M) u0 (e14))
  let e16 (u0 : M) : Prop := (t48 (M := M) (e14) u0)
  let e17 (u0 : M) : Prop := (t0 (e1 u0) (e16 u0))
  let e18  : Prop := (t8 (M := M) (fun x0_0 : M => (e17 x0_0)))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u0 u1)
  let e21 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e20 u0 u1))
  let e22 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e21 u0 x0_0)))
  let e23 (u0 : M) : M := (t29 (M := M) u0)
  let e24 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e23 u1))
  let e25 (u0 : M) (u1 : M) : Prop := (t48 (M := M) (e23 u0) u1)
  let e26 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e25 u0 u1))
  let e27 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e26 u0 x0_0)))
  let e28 (u0 : M) : Prop := (t10 (M := M) u0 (e14))
  let e29 (u0 : M) : Prop := (t47 (M := M) (e14) u0)
  let e30 (u0 : M) : Prop := (t0 (e1 u0) (e29 u0))
  let e31  : Prop := (t16 (M := M) (e14) (a0))
  let e32  : Prop := (t8 (M := M) (fun x0_0 : M => (e30 x0_0)))
  let e33  : Prop := (t2 (e31) (e32))
  let e34  : Prop := (t1 (e31))
  let e35 (u0 : M) : Prop := (t10 (M := M) u0 (e14))
  let e36 (u0 : M) : Prop := (t2 (e34) (e1 u0))
  let e37 (u0 : M) : Prop := (t13 (M := M) u0 (e14))
  let e38 (u0 : M) : Prop := (t0 (e36 u0) (e37 u0))
  let e39  : Prop := (t4 (e18) (e13))
  let e40 (u0 : M) : Prop := (t4 (e27 u0) (e13))
  let e41 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e23 u1))
  let e42 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e23 u0) u1)
  let e43 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e42 u0 u1))
  let e44 (u0 : M) : Prop := (t16 (M := M) (e23 u0) (a0))
  let e45 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e43 u0 x0_0)))
  let e46 (u0 : M) : Prop := (t2 (e44 u0) (e45 u0))
  let e47 (u0 : M) : Prop := (t2 (e22 u0) (e44 u0))
  let e48 (u0 : M) : Prop := (t0 (e47 u0) (e45 u0))
  let e49 (u0 : M) : Prop := (t1 (e44 u0))
  let e50 (u0 : M) (u1 : M) : Prop := (t0 (e22 u0) (e43 u0 u1))
  let e51 (u0 : M) : Prop := (t2 (e22 u0) (e49 u0))
  let e52 (u0 : M) (u1 : M) : Prop := (t2 (e51 u0) (e1 u1))
  let e53 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e23 u0) u1)
  let e54 (u0 : M) (u1 : M) : Prop := (t3 (e44 u0) (e1 u1))
  let e55 (u0 : M) (u1 : M) : Prop := (t2 (e52 u0 u1) (e53 u0 u1))
  let e56 (u0 : M) (u1 : M) : Prop := (t13 (M := M) (e23 u0) u1)
  let e57 (u0 : M) (u1 : M) : Prop := (t0 (e52 u0 u1) (e56 u0 u1))
  let e58 (u0 : M) (u1 : M) : Prop := (t2 (e42 u0 u1) (e56 u0 u1))
  let e59 (u0 : M) : Prop := (t0 (e22 u0) (e40 u0))
  let e60 (u0 : M) : Prop := (t0 (e13) (e40 u0))
  let e61 (u0 : M) : Prop := (t4 (e22 u0) (e13))
  let e62 (u0 : M) : Prop := (t0 (e61 u0) (e40 u0))
  let e63 (u0 : M) : Prop := (t0 (e60 u0) (e62 u0))
  let e64 (u0 : M) : Prop := (t4 (e6 u0) (e13))
  let e65  : Prop := (t4 (e7) (e13))
  let e66  : Prop := (t1 (e7))
  let e67  : Prop := (t0 (e66) (e13))
  let e68  : Prop := (t16 (M := M) (a1) (a0))
  let e69  : Prop := (t48 (M := M) (a1) (a1))
  let e70  : Prop := (t1 (e69))
  let e71 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e72  : Prop := (t0 (e68) (e69))
  let e73 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e74 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e75 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e74 u0 u1))
  let e76 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e75 u0 x0_0)))
  let e77 (u0 : M) : Prop := (t2 (e73 u0) (e76 u0))
  let e78 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e79 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e80 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0) (e79 u0 u1))
  let e81 (u0 : M) (u1 : M) : Prop := (t2 (e12 u0) (e77 u1))
  let e82 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e83 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e84 (u0 : M) (u1 : M) : Prop := (t0 (e73 u1) (e83 u0 u1))
  let e85 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e86  : M := (t90 (M := M) (a0))
  let e87 (u0 : M) : Prop := (t10 (M := M) (e86) u0)
  let e88 (u0 : M) : Prop := (t0 (e12 u0) (e87 u0))
  let e89 (u0 : M) : Prop := (t47 (M := M) (e86) u0)
  let e90 (u0 : M) : Prop := (t0 (e1 u0) (e89 u0))
  let e91  : Prop := (t16 (M := M) (e86) (a0))
  let e92  : Prop := (t8 (M := M) (fun x0_0 : M => (e90 x0_0)))
  let e93  : Prop := (t2 (e91) (e92))
  let e94 (u0 : M) : Prop := (t3 (e93) (e12 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => e64 (v 0)) := {
    formula := predicate.leastInduction.formula
    correct := by
      intro v
      classical
      simpa [e64,e6,e4,e1,e2,e13,e12,e8,e11,e10,e9,t0,t1,t2,t4,t8,t9,t16,t48,t47,t10,t29,t44] using predicate.leastInduction.correct v
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => fun z1 : M => p888 (M := M) (e0 z0) z0 (a1) z1 (v0 z0)
  have v2 := fun z0 : M => fun z1 : M => p192 (e0 z0) (e1 z1) (e2 z0 z1) (e3 z1) (v1 z0 z1)
  have v3 := fun z0 : M => p371 (M := M) (e0 z0) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v2 z0 w1))
  have v4 := fun z0 : M => p245 (e0 z0) (e6 z0) (e7) (e13) (v3 z0)
  have v5 := fun z0 : M => p8 (e15 z0)
  have v6 := fun z0 : M => fun z1 : M => p888 (M := M) (e15 z0) z0 (e14) z1 (v5 z0)
  have v7 := fun z0 : M => fun z1 : M => p192 (e15 z0) (e1 z1) (e2 z0 z1) (e16 z1) (v6 z0 z1)
  have v8 := fun z0 : M => p371 (M := M) (e15 z0) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e17 w1)) ((fun w1 : M => v7 z0 w1))
  have v9 := fun z0 : M => p245 (e15 z0) (e6 z0) (e18) (e13) (v8 z0)
  have v10 := fun z0 : M => fun z1 : M => p8 (e19 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => p888 (M := M) (e19 z0 z1) z0 z1 z2 (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => p192 (e19 z0 z1) (e1 z2) (e2 z0 z2) (e20 z1 z2) (v11 z0 z1 z2)
  have v13 := fun z0 : M => fun z1 : M => p371 (M := M) (e19 z0 z1) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e21 z1 w1)) ((fun w1 : M => v12 z0 z1 w1))
  have v14 := fun z0 : M => fun z1 : M => p245 (e19 z0 z1) (e6 z0) (e22 z1) (e13) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p8 (e24 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p888 (M := M) (e24 z0 z1) z0 (e23 z1) z2 (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => p192 (e24 z0 z1) (e1 z2) (e2 z0 z2) (e25 z1 z2) (v16 z0 z1 z2)
  have v18 := fun z0 : M => fun z1 : M => p371 (M := M) (e24 z0 z1) (fun w1 : M => (e4 z0 w1)) (fun w1 : M => (e26 z1 w1)) ((fun w1 : M => v17 z0 z1 w1))
  have v19 := fun z0 : M => fun z1 : M => p245 (e24 z0 z1) (e6 z0) (e27 z1) (e13) (v18 z0 z1)
  have v20 := fun z0 : M => p572 (M := M) (a0) z0 (e14)
  have v21 := fun z0 : M => fun z1 : M => p853 (M := M) z0 (e14) z1
  have v22 := fun z0 : M => fun z1 : M => p192 (e28 z0) (e1 z1) (e9 z0 z1) (e29 z1) (v21 z0 z1)
  have v23 := fun z0 : M => p371 (M := M) (e28 z0) (fun w1 : M => (e10 z0 w1)) (fun w1 : M => (e30 w1)) ((fun w1 : M => v22 z0 w1))
  have v24 := fun z0 : M => p196 (e28 z0) (e8 z0) (e31) (e11 z0) (e32) (v20 z0) (v23 z0)
  have v25 := p445 (M := M) (e14) (fun w0 : M => (e12 w0)) (e33) ((fun w0 : M => v24 w0))
  have v26 := p8 (e31)
  have v27 := fun z0 : M => p868 (M := M) z0
  have v28 := fun z0 : M => p4 (e1 z0) (e29 z0) (v27 z0)
  have v29 := b325 (M := M) (fun w0 : M => (e30 w0)) ((fun w0 : M => v28 w0))
  have v30 := p4 (e31) (e32) (v29)
  have v31 := p88 (e31) (e31) (e32) (e13) (v25) (v26) (v30)
  have v32 := p255 (e31) (e18) (e13) (v31)
  have v33 := fun z0 : M => p903 (M := M) z0
  have v34 := fun z0 : M => p53 (e34) (e1 z0)
  have v35 := fun z0 : M => p54 (e34) (e1 z0)
  have v36 := fun z0 : M => p572 (M := M) (a0) z0 (e14)
  have v37 := fun z0 : M => p106 (e35 z0) (e1 z0) (e31) (v36 z0)
  have v38 := fun z0 : M => p17 (e35 z0) (e36 z0) (e1 z0) (e31) (v35 z0) (v37 z0)
  have v39 := fun z0 : M => p23 (e35 z0) (e36 z0) (e31) (v38 z0)
  have v40 := fun z0 : M => p50 (e36 z0) (e31) (e35 z0) (v34 z0) (v39 z0)
  have v41 : (∀ z0 : M, (e38 z0)) := (show (∀ z0 : M, (e38 z0)) from v40)
  have v42 := fun z0 : M => p154 (e36 z0) (e37 z0) (e16 z0) (v33 z0) (v41 z0)
  have v43 := p372 (M := M) (e34) (fun w0 : M => (e1 w0)) (fun w0 : M => (e16 w0)) ((fun w0 : M => v42 w0))
  have v44 := p254 (e34) (e18) (e13) (v43)
  have v45 := p42 (e31) (e39) (v32) (v44)
  have v46 := fun z0 : M => p256 (e22 z0) (e13) (e40 z0)
  have v47 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z0 (e23 z1)
  have v48 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z0 (e23 z1) z2
  have v49 := fun z0 : M => fun z1 : M => fun z2 : M => p192 (e41 z0 z1) (e1 z2) (e9 z0 z2) (e42 z1 z2) (v48 z0 z1 z2)
  have v50 := fun z0 : M => fun z1 : M => p371 (M := M) (e41 z0 z1) (fun w1 : M => (e10 z0 w1)) (fun w1 : M => (e43 z1 w1)) ((fun w1 : M => v49 z0 z1 w1))
  have v51 := fun z0 : M => fun z1 : M => p196 (e41 z0 z1) (e8 z0) (e44 z1) (e11 z0) (e45 z1) (v47 z0 z1) (v50 z0 z1)
  have v52 := fun z0 : M => p445 (M := M) (e23 z0) (fun w0 : M => (e12 w0)) (e46 z0) ((fun w0 : M => v51 w0 z0))
  have v53 := fun z0 : M => p54 (e22 z0) (e44 z0)
  have v54 := fun z0 : M => p53 (e22 z0) (e44 z0)
  have v55 : (∀ z0 : M, (e48 z0)) := (show (∀ z0 : M, (e48 z0)) from v54)
  have v56 := fun z0 : M => p88 (e47 z0) (e44 z0) (e45 z0) (e13) (v52 z0) (v53 z0) (v55 z0)
  have v57 := fun z0 : M => p255 (e47 z0) (e27 z0) (e13) (v56 z0)
  have v58 := fun z0 : M => p418 (M := M) (fun w0 : M => (e21 z0 w0))
  have v59 := fun z0 : M => p405 (M := M) (e49 z0)
  have v60 := fun z0 : M => p413 (M := M) (fun w0 : M => (e22 z0)) (fun w0 : M => (e49 z0)) (v58 z0) (v59 z0)
  have v61 := fun z0 : M => fun z1 : M => p927 (M := M) (e23 z0) z1
  have v62 := fun z0 : M => fun z1 : M => p392 (M := M) (fun w0 : M => (e21 z0 w0)) z1
  have v63 : (∀ z0 : M, (∀ z1 : M, (e50 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e50 z0 z1))) from v62)
  have v64 := fun z0 : M => fun z1 : M => p62 (e22 z0) (e49 z0) (e43 z0 z1) (v63 z0 z1)
  have v65 := fun z0 : M => fun z1 : M => p83 (e51 z0) (e1 z1) (e42 z0 z1) (v64 z0 z1)
  have v66 := fun z0 : M => fun z1 : M => p65 (e22 z0) (e49 z0) (e1 z1)
  have v67 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) (e23 z0) z1
  have v68 := fun z0 : M => fun z1 : M => p63 (e52 z0 z1) (e53 z0 z1) (e54 z0 z1) (v67 z0 z1)
  have v69 := fun z0 : M => fun z1 : M => p65 (e51 z0) (e1 z1) (e53 z0 z1)
  have v70 := fun z0 : M => fun z1 : M => p120 (e55 z0 z1) (e1 z1) (e44 z0) (v68 z0 z1) (v69 z0 z1)
  have v71 := fun z0 : M => fun z1 : M => p102 (e52 z0 z1) (e44 z0) (e53 z0 z1) (v66 z0 z1) (v70 z0 z1)
  have v72 : (∀ z0 : M, (∀ z1 : M, (e57 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e57 z0 z1))) from v71)
  have v73 := fun z0 : M => fun z1 : M => p58 (e52 z0 z1) (e42 z0 z1) (e56 z0 z1) (v65 z0 z1) (v72 z0 z1)
  have v74 := fun z0 : M => fun z1 : M => p154 (e52 z0 z1) (e58 z0 z1) (e25 z0 z1) (v61 z0 z1) (v73 z0 z1)
  have v75 := fun z0 : M => fun z1 : M => p84 (e51 z0) (e1 z1) (e25 z0 z1) (v74 z0 z1)
  have v76 := fun z0 : M => p419 (M := M) (fun w0 : M => (e51 z0)) (fun w0 : M => (e26 z0 w0)) (v60 z0) ((fun w0 : M => v75 z0 w0)) 0
  have v77 := fun z0 : M => p254 (e51 z0) (e27 z0) (e13) (v76 z0)
  have v78 := fun z0 : M => p99 (e22 z0) (e44 z0) (e40 z0) (v57 z0) (v77 z0)
  have v79 := fun z0 : M => ((v46 z0) (v78 z0))
  have v80 := fun z0 : M => p250 (e27 z0) (e13)
  have v81 := fun z0 : M => ((v79 z0) (v80 z0))
  have v82 := p741 (M := M) e (fun w1 : M => (a1)) (fun w0 : M => (e64 w0)) (fun w1 : M => (e39)) (fun w1 : M => (e65)) (fun w1 : M => (e61 w1)) (fun w1 : M => (e40 w1)) certificate ((fun w0 : M => (fun w1 : M => v4 w0))) ((fun w0 : M => (fun w1 : M => v9 w0))) ((fun w0 : M => (fun w1 : M => v14 w0 w1))) ((fun w0 : M => (fun w1 : M => v19 w0 w1))) ((fun w1 : M => v45)) ((fun w1 : M => v81 w1)) 0
  have v83 : (e67) := (show (e67) from v82)
  have v84 := p913 (M := M) (a1)
  have v85 := p4 (e68) (e70) (v84)
  have v86 := fun z0 : M => p572 (M := M) (a0) z0 (a1)
  have v87 := fun z0 : M => p891 (M := M) (a1) z0 (a1)
  have v88 := fun z0 : M => p188 (e71 z0) (e1 z0) (e68) (e3 z0) (e69) (v86 z0) (v87 z0)
  have v89 := p440 (M := M) (a1) (fun w0 : M => (e5 w0)) (e72) ((fun w0 : M => v88 w0))
  have v90 := p23 (e7) (e68) (e69) (v89)
  have v91 := p50 (e68) (e69) (e7) (v85) (v90)
  have v92 := p10 (e68) (e66) (e13) (v83) (v91)
  have v93 := fun z0 : M => fun z1 : M => p64 (e8 z0) (e11 z0) (e77 z1)
  have v94 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v95 := fun z0 : M => fun z1 : M => fun z2 : M => p855 (M := M) z1 z2 z0
  have v96 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e78 z0 z2) (e1 z2) (e8 z0) (e74 z1 z2) (e79 z0 z1) (v94 z0 z2) (v95 z0 z1 z2)
  have v97 := fun z0 : M => fun z1 : M => p440 (M := M) z0 (fun w0 : M => (e75 z1 w0)) (e80 z0 z1) ((fun w0 : M => v96 z0 z1 w0))
  have v98 := fun z0 : M => fun z1 : M => p63 (e73 z1) (e76 z1) (e80 z0 z1) (v97 z0 z1)
  have v99 := fun z0 : M => fun z1 : M => p63 (e12 z0) (e77 z1) (e80 z0 z1) (v98 z0 z1)
  have v100 := fun z0 : M => fun z1 : M => p6 (e81 z0 z1) (e8 z0) (e79 z0 z1) (v93 z0 z1) (v99 z0 z1)
  have v101 := fun z0 : M => fun z1 : M => p66 (e12 z0) (e73 z1) (e76 z1)
  have v102 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v103 := fun z0 : M => fun z1 : M => fun z2 : M => p855 (M := M) z0 z2 z1
  have v104 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e82 z1 z2) (e1 z2) (e73 z1) (e9 z0 z2) (e83 z0 z1) (v102 z1 z2) (v103 z0 z1 z2)
  have v105 := fun z0 : M => fun z1 : M => p440 (M := M) z1 (fun w0 : M => (e10 z0 w0)) (e84 z0 z1) ((fun w0 : M => v104 z0 z1 w0))
  have v106 := fun z0 : M => fun z1 : M => p63 (e8 z0) (e11 z0) (e84 z0 z1) (v105 z0 z1)
  have v107 := fun z0 : M => fun z1 : M => p62 (e12 z0) (e77 z1) (e84 z0 z1) (v106 z0 z1)
  have v108 := fun z0 : M => fun z1 : M => p6 (e81 z0 z1) (e73 z1) (e83 z0 z1) (v101 z0 z1) (v107 z0 z1)
  have v109 := fun z0 : M => fun z1 : M => p874 (M := M) (e81 z0 z1) z1 z0 (v100 z0 z1) (v108 z0 z1)
  have v110 := fun z0 : M => fun z1 : M => p84 (e12 z0) (e77 z1) (e85 z0 z1) (v109 z0 z1)
  have v111 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v112 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z1 z0 z2
  have v113 := fun z0 : M => fun z1 : M => fun z2 : M => p192 (e85 z0 z1) (e1 z2) (e74 z1 z2) (e9 z0 z2) (v112 z0 z1 z2)
  have v114 := fun z0 : M => fun z1 : M => p371 (M := M) (e85 z0 z1) (fun w1 : M => (e75 z1 w1)) (fun w1 : M => (e10 z0 w1)) ((fun w1 : M => v113 z0 z1 w1))
  have v115 := fun z0 : M => fun z1 : M => p196 (e85 z0 z1) (e73 z1) (e8 z0) (e76 z1) (e11 z0) (v111 z0 z1) (v114 z0 z1)
  have v116 := fun z0 : M => fun z1 : M => p110 (e85 z0 z1) (e77 z1) (e12 z0) (v115 z0 z1)
  have v117 := fun z0 : M => fun z1 : M => p23 (e85 z0 z1) (e12 z0) (e77 z1) (v116 z0 z1)
  have v118 := fun z0 : M => fun z1 : M => p113 (e12 z0) (e77 z1) (e85 z0 z1) (v110 z0 z1) (v117 z0 z1)
  have v119 := fun z0 : M => p751 (M := M) (e12 z0) z0 (fun w2 : M => (e77 w2)) ((fun w2 : M => v118 z0 w2))
  have v120 : (∀ z0 : M, (e88 z0)) := (show (∀ z0 : M, (e88 z0)) from v119)
  have v121 := fun z0 : M => p572 (M := M) (a0) (e86) z0
  have v122 := fun z0 : M => fun z1 : M => p853 (M := M) (e86) z0 z1
  have v123 := fun z0 : M => fun z1 : M => p192 (e87 z0) (e1 z1) (e89 z1) (e9 z0 z1) (v122 z0 z1)
  have v124 := fun z0 : M => p371 (M := M) (e87 z0) (fun w1 : M => (e90 w1)) (fun w1 : M => (e10 z0 w1)) ((fun w1 : M => v123 z0 w1))
  have v125 := fun z0 : M => p196 (e87 z0) (e91) (e8 z0) (e92) (e11 z0) (v121 z0) (v124 z0)
  have v126 := fun z0 : M => p11 (e12 z0) (e87 z0) (e94 z0) (v120 z0) (v125 z0)
  have v127 := fun z0 : M => p8 (e12 z0)
  have v128 := fun z0 : M => p120 (e12 z0) (e12 z0) (e93) (v126 z0) (v127 z0)
  have v129 := p339 (M := M) (fun w0 : M => (e12 w0)) (e93) ((fun w0 : M => v128 w0))
  have v130 := p11 (e68) (e13) (e93) (v92) (v129)
  exact v130
-- Actual MMB 1543 leastel
theorem p1543 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t0 (t16 (M := M) (a1) (a0)) (t16 (M := M) (t90 (M := M) (a0)) (a0))) := by
  let e1  : M := (t90 (M := M) (a0))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t47 (M := M) (e1) u0)
  let e5 (u0 : M) : Prop := (t0 (e3 u0) (e4 u0))
  have v0 := p1542 (M := M) e (a0) (a1) predicate
  have v1 := p59 ((show Prop from (t16 (M := M) (a1) (a0)))) ((show Prop from (t16 (M := M) (e1) (a0)))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e5 x0_0))))) (v0)
  exact v1
-- Actual MMB 1544 leastle
theorem p1544 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t0 (t16 (M := M) (a1) (a0)) (t47 (M := M) (t90 (M := M) (a0)) (a1))) := by
  let e0  : M := (t90 (M := M) (a0))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e3  : Prop := (t16 (M := M) (a1) (a0))
  let e4 (u0 : M) : Prop := (t47 (M := M) (e0) u0)
  let e5  : Prop := (t47 (M := M) (e0) (a1))
  let e6 (u0 : M) : Prop := (t0 (e2 u0) (e4 u0))
  let e7  : Prop := (t0 (e3) (e5))
  let e8  : Prop := (t16 (M := M) (e0) (a0))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e10  : Prop := (t2 (e8) (e9))
  have v0 := p1542 (M := M) e (a0) (a1) predicate
  have v1 := fun z0 : M => p572 (M := M) (a0) z0 (a1)
  have v2 := fun z0 : M => p855 (M := M) (e0) z0 (a1)
  have v3 := fun z0 : M => p188 (e1 z0) (e2 z0) (e3) (e4 z0) (e5) (v1 z0) (v2 z0)
  have v4 := p440 (M := M) (a1) (fun w0 : M => (e6 w0)) (e7) ((fun w0 : M => v3 w0))
  have v5 := p63 (e8) (e9) (e7) (v4)
  have v6 := p23 (e10) (e3) (e5) (v5)
  have v7 := p6 (e3) (e10) (e5) (v0) (v6)
  exact v7
-- Actual MMB 1545 least0
theorem p1545 (a0 : (M → Prop))  : (t0 (t1 (t9 (M := M) (fun x2_0 : M => (t16 (M := M) x2_0 (a0))))) (t10 (M := M) (t90 (M := M) (a0)) (t28 (M := M)))) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2  : M := (t28 (M := M))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (e2))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e6 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e5 u1) (e6 u0 u1))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e9 (u0 : M) : Prop := (t2 (e4 u0) (e8 u0))
  let e10  : Prop := (t1 (e1))
  let e11 (u0 : M) : Prop := (t0 (e10) (e3 u0))
  let e14  : Prop := (t0 (e10) ((show Prop from (t10 (M := M) ((show M from (t90 (M := M) (a0)))) (e2)))))
  have v0 := fun z0 : M => p27 (e1) (e3 z0)
  have v1 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v2 := fun z0 : M => p445 (M := M) z0 (fun w0 : M => (e0 w0)) (e4 z0) ((fun w0 : M => v1 z0 w0))
  have v3 := fun z0 : M => p62 (e4 z0) (e8 z0) (e1) (v2 z0)
  have v4 := fun z0 : M => p10 (e9 z0) (e1) (e11 z0) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => p23 (e9 z0) (e10) (e3 z0) (v4 z0)
  have v6 := p753 (M := M) (e10) (fun w1 : M => (e9 w1)) ((fun w1 : M => v5 w1))
  have v7 : (e14) := (show (e14) from v6)
  exact v7
-- Actual MMB 1546 subsnfin
theorem p1828 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t105 (M := M) (a1) (a3)) (t105 (M := M) (a2) (a4)))) := by
  let e0 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t58 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t58 (M := M) u0 (a3))
  let e3 (u0 : M) : Prop := (t58 (M := M) u0 (a4))
  let e4 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u0 u1)
  let e5 (u0 : M) : Prop := (t2 (e0 u0) (e2 u0))
  let e6 (u0 : M) : Prop := (t2 (e1 u0) (e3 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e5 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e6 u0))
  let e9 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0 u0)))
  let e16  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t105 (M := M) (a1) (a3)))) ((show M from (t105 (M := M) (a2) (a4))))))))
  have v0 := fun z0 : M => p1122 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 := fun z0 : M => p1122 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 := fun z0 : M => p196 (a0) (e0 z0) (e1 z0) (e2 z0) (e3 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p235 (a0) (e4 z0 z1) (e5 z0) (e6 z0) (v2 z0)
  have v4 := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e7 w1 z0)) (fun w1 : M => (e8 w1 z0)) ((fun w1 : M => v3 w1 z0))
  have v5 := p584 (M := M) (a0) (fun w1 : M => (e9 w1)) (fun w1 : M => (e10 w1)) ((fun w1 : M => v4 w1))
  have v6 := p748 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e10 x0_0))))) (v5)
  have v7 : (e16) := (show (e16) from v6)
  exact v7
-- Actual MMB 1829 gcdeq
theorem p1830 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t105 (M := M) (a1) (a3)) (t105 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p1828 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1831 gcdeq1
theorem p1831 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t105 (M := M) (a0) (a2)) (t105 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1830 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1832 gcdeq2d
theorem p1834 (a0 : M) (a1 : M)  : (t10 (M := M) (t105 (M := M) (a0) (a1)) (t105 (M := M) (a1) (a0))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u1 u0)
  let e1 (u0 : M) : Prop := (t58 (M := M) u0 (a0))
  let e2 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t2 (e1 u0) (e2 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e3 u1))
  let e5 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e6  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e7 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u1 u0)
  let e8 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e9 (u0 : M) : Prop := (t58 (M := M) u0 (a0))
  let e10 (u0 : M) : Prop := (t2 (e8 u0) (e9 u0))
  let e11 (u0 : M) (u1 : M) : Prop := (t3 (e7 u0 u1) (e10 u1))
  let e12 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e11 u0 x0_0)))
  let e13  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e12 x0_0)))
  let e14  : Prop := (t17 (M := M) (e6) (e13))
  let e17  : Prop := (t10 (M := M) ((show M from (t105 (M := M) (a0) (a1)))) ((show M from (t105 (M := M) (a1) (a0)))))
  let e18  : Prop := (t0 (e14) (e17))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e21 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e19 u0 u2) (e20 u1 u3))
  let e22 (u0 : M) : Prop := (t2 (e2 u0) (e1 u0))
  let e23 (u0 : M) (u1 : M) : Prop := (t3 (e22 u0) (e10 u1))
  have v0 := p8 (e14)
  have v1 := p748 (M := M) (e14) (e6) (e13) (v0)
  have v2 : (e18) := (show (e18) from v1)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p54 (e19 z0 z2) (e20 z1 z3)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p53 (e19 z0 z2) (e20 z1 z3)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p1118 (M := M) (e21 z0 z1 z2 z3) z1 z3 z0 z2 (v3 z0 z1 z2 z3) (v4 z0 z1 z2 z3)
  have v6 := fun z0 : M => p177 (e1 z0) (e2 z0)
  have v7 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a1)
  have v8 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a0)
  have v9 := fun z0 : M => fun z1 : M => p196 (e20 z0 z1) (e2 z0) (e8 z1) (e1 z0) (e9 z1) (v7 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p63 (e19 z0 z2) (e20 z1 z3) (e23 z1 z3) (v9 z1 z3)
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p157 (e21 z0 z1 z2 z3) (e3 z1) (e22 z1) (e10 z3) (v6 z1) (v10 z0 z1 z2 z3)
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p233 (e21 z0 z1 z2 z3) (e0 z0 z1) (e7 z2 z3) (e3 z1) (e10 z3) (v5 z0 z1 z2 z3) (v11 z0 z1 z2 z3)
  have v13 := fun z0 : M => fun z1 : M => p549 (M := M) (e19 z0 z1) (fun w0 : M => (e4 z0 w0)) (fun w1 : M => (e11 z1 w1)) ((fun w0 : M => (fun w1 : M => v12 z0 w0 z1 w1)))
  have v14 := p589 (M := M) (fun w0 : M => (e5 w0)) (fun w1 : M => (e12 w1)) ((fun w0 : M => (fun w1 : M => v13 w0 w1)))
  have v15 := b3 (e14) (e17) (v2) (v14)
  exact v15
-- Actual MMB 1835 eqgcd
theorem p1835 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (∀ z0 : M, (t0 (a0) (t3 (t58 (M := M) z0 (a3)) (t2 (t58 (M := M) z0 (a1)) (t58 (M := M) z0 (a2))))))) : (t0 (a0) (t10 (M := M) (t105 (M := M) (a1) (a2)) (a3))) := by
  let e0 (u0 : M) : Prop := (t58 (M := M) u0 (a3))
  let e1 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t58 (M := M) u0 (a2))
  let e3 (u0 : M) : Prop := (t2 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t3 (e0 u0) (e3 u0))
  let e5 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u0 u1)
  let e6 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e7 (u0 : M) : Prop := (t58 (M := M) u0 (a2))
  let e8 (u0 : M) : Prop := (t2 (e6 u0) (e7 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t3 (e5 u0 u1) (e8 u0))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e9 x0_0 u0)))
  let e11  : Prop := (t8 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e13 (u0 : M) : Prop := (t58 (M := M) u0 (a1))
  let e14 (u0 : M) : Prop := (t58 (M := M) u0 (a2))
  let e15 (u0 : M) : Prop := (t58 (M := M) u0 (a3))
  let e16 (u0 : M) : Prop := (t2 (e13 u0) (e14 u0))
  let e17 (u0 : M) : Prop := (t3 (e15 u0) (e16 u0))
  let e18 (u0 : M) : Prop := (t2 (a0) (e10 u0))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) : Prop := (t58 (M := M) u0 u0)
  let e21 (u0 : M) : Prop := (t3 (e20 u0) (e16 u0))
  let e22 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e23  : Prop := (t58 (M := M) (a3) (a1))
  let e24  : Prop := (t58 (M := M) (a3) (a2))
  let e25 (u0 : M) : Prop := (t58 (M := M) (a3) u0)
  let e26  : Prop := (t2 (e23) (e24))
  let e27 (u0 : M) : Prop := (t3 (e25 u0) (e26))
  let e28 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e29  : Prop := (t58 (M := M) (a3) (a3))
  let e30  : Prop := (t3 (e29) (e26))
  let e31 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e32 (u0 : M) : Prop := (t2 (a0) (e31 u0))
  let e33 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e34 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e32 u1) (e33 u0 u2))
  let e35 (u0 : M) (u1 : M) : Prop := (t3 (e8 u0) (e3 u1))
  let e38  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t105 (M := M) (a1) (a2)))) (a3)))))
  have v0 := p338 (M := M) (a0) (fun w0 : M => (e4 w0)) ((fun w0 : M => h0 w0))
  have v1 := fun z0 : M => p62 (a0) (e10 z0) (e11) (v0)
  have v2 := fun z0 : M => fun z1 : M => p1121 (M := M) z1 z0 (a3)
  have v3 := fun z0 : M => fun z1 : M => p1121 (M := M) z1 z0 (a1)
  have v4 := fun z0 : M => fun z1 : M => p1121 (M := M) z1 z0 (a2)
  have v5 := fun z0 : M => fun z1 : M => p196 (e12 z0 z1) (e1 z1) (e13 z0) (e2 z1) (e14 z0) (v3 z0 z1) (v4 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => p233 (e12 z0 z1) (e0 z1) (e15 z0) (e3 z1) (e16 z0) (v2 z0 z1) (v5 z0 z1)
  have v7 := fun z0 : M => p440 (M := M) z0 (fun w0 : M => (e4 w0)) (e17 z0) ((fun w0 : M => v6 z0 w0))
  have v8 := fun z0 : M => p11 (e18 z0) (e11) (e17 z0) (v1 z0) (v7 z0)
  have v9 := fun z0 : M => p1138 (M := M) z0
  have v10 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 z1
  have v11 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a1)
  have v12 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a2)
  have v13 := fun z0 : M => fun z1 : M => p196 (e19 z0 z1) (e6 z0) (e13 z1) (e7 z0) (e14 z1) (v11 z0 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p233 (e19 z0 z1) (e5 z0 z1) (e20 z1) (e8 z0) (e16 z1) (v10 z0 z1) (v13 z0 z1)
  have v15 := fun z0 : M => p440 (M := M) z0 (fun w0 : M => (e9 w0 z0)) (e21 z0) ((fun w0 : M => v14 w0 z0))
  have v16 := fun z0 : M => p63 (a0) (e10 z0) (e21 z0) (v15 z0)
  have v17 := fun z0 : M => p121 (e18 z0) (e20 z0) (e16 z0) (v9 z0) (v16 z0)
  have v18 := fun z0 : M => p120 (e18 z0) (e16 z0) (e15 z0) (v8 z0) (v17 z0)
  have v19 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 (a3) z1
  have v20 := fun z0 : M => p1121 (M := M) z0 (a3) (a1)
  have v21 := fun z0 : M => p1121 (M := M) z0 (a3) (a2)
  have v22 := fun z0 : M => p196 (e22 z0) (e6 z0) (e23) (e7 z0) (e24) (v20 z0) (v21 z0)
  have v23 := fun z0 : M => fun z1 : M => p233 (e22 z0) (e5 z0 z1) (e25 z1) (e8 z0) (e26) (v19 z0 z1) (v22 z0)
  have v24 := fun z0 : M => p440 (M := M) (a3) (fun w0 : M => (e9 w0 z0)) (e27 z0) ((fun w0 : M => v23 w0 z0))
  have v25 := fun z0 : M => p63 (a0) (e10 z0) (e27 z0) (v24 z0)
  have v26 := p1138 (M := M) (a3)
  have v27 := fun z0 : M => p1121 (M := M) z0 (a3) (a3)
  have v28 := fun z0 : M => p1121 (M := M) z0 (a3) (a1)
  have v29 := fun z0 : M => p1121 (M := M) z0 (a3) (a2)
  have v30 := fun z0 : M => p196 (e28 z0) (e1 z0) (e23) (e2 z0) (e24) (v28 z0) (v29 z0)
  have v31 := fun z0 : M => p233 (e28 z0) (e0 z0) (e29) (e3 z0) (e26) (v27 z0) (v30 z0)
  have v32 := p440 (M := M) (a3) (fun w0 : M => (e4 w0)) (e30) ((fun w0 : M => v31 w0))
  have v33 := fun z0 : M => p11 (e18 z0) (e11) (e30) (v1 z0) (v32)
  have v34 := fun z0 : M => p121 (e18 z0) (e29) (e26) (v26) (v33 z0)
  have v35 := fun z0 : M => p120 (e18 z0) (e26) (e25 z0) (v25 z0) (v34 z0)
  have v36 := fun z0 : M => p1140 (M := M) (e18 z0) z0 (a3) (v18 z0) (v35 z0)
  have v37 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e32 z1) (e33 z0 z2)
  have v38 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (a0) (e31 z1) (e33 z0 z2)
  have v39 := fun z0 : M => fun z1 : M => fun z2 : M => p1118 (M := M) (e34 z0 z1 z2) z0 z2 z1 (a3) (v37 z0 z1 z2) (v38 z0 z1 z2)
  have v40 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a1)
  have v41 := fun z0 : M => fun z1 : M => p1121 (M := M) z0 z1 (a2)
  have v42 := fun z0 : M => fun z1 : M => p196 (e33 z0 z1) (e6 z0) (e1 z1) (e7 z0) (e2 z1) (v40 z0 z1) (v41 z0 z1)
  have v43 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e32 z1) (e33 z0 z2) (e35 z0 z2) (v42 z0 z2)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p233 (e34 z0 z1 z2) (e5 z0 z1) (e0 z2) (e8 z0) (e3 z2) (v39 z0 z1 z2) (v43 z0 z1 z2)
  have v45 := fun z0 : M => p549 (M := M) (e32 z0) (fun w0 : M => (e9 w0 z0)) (fun w1 : M => (e4 w1)) ((fun w0 : M => (fun w1 : M => v44 w0 z0 w1)))
  have v46 := fun z0 : M => p62 (a0) (e31 z0) (e11) (v0)
  have v47 := fun z0 : M => p120 (e32 z0) (e11) (e10 z0) (v45 z0) (v46 z0)
  have v48 := fun z0 : M => p114 (a0) (e10 z0) (e31 z0) (v36 z0) (v47 z0)
  have v49 := p751 (M := M) (a0) (a3) (fun w2 : M => (e10 w2)) ((fun w2 : M => v48 w2))
  have v50 : (e38) := (show (e38) from v49)
  exact v50
-- Actual MMB 1836 gcd00
theorem p1837 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t106 (M := M) (a1) (a3)) (t106 (M := M) (a2) (a4)))) := by
  let e0 (u0 : M) : M := (t45 (M := M) u0 (a3))
  let e1 (u0 : M) : M := (t45 (M := M) u0 (a4))
  let e2 (u0 : M) : M := (t45 (M := M) u0 (a1))
  let e3 (u0 : M) : M := (t45 (M := M) u0 (a2))
  let e4 (u0 : M) (u1 : M) : M := (t44 (M := M) (e0 u0) u1)
  let e5 (u0 : M) (u1 : M) : M := (t44 (M := M) (e1 u0) u1)
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e2 u0) (e4 u1 u2))
  let e7 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e3 u0) (e5 u1 u2))
  let e8 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e6 u0 x0_0 u1)))
  let e9 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e7 u0 x0_0 u1)))
  let e11 (u0 : M) : Prop := (t48 (M := M) ((show M from (t28 (M := M)))) u0)
  let e12 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e8 x0_0 u0)))
  let e13 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e9 x0_0 u0)))
  let e14 (u0 : M) : Prop := (t2 (e11 u0) (e12 u0))
  let e15 (u0 : M) : Prop := (t2 (e11 u0) (e13 u0))
  let e21  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t106 (M := M) (a1) (a3)))) ((show M from (t106 (M := M) (a2) (a4))))))))
  have v0 := fun z0 : M => p804 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 := fun z0 : M => p804 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 := fun z0 : M => fun z1 : M => p798 (M := M) (a0) (e0 z0) (e1 z0) z1 (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p350 (M := M) (a0) (e2 z0) (e3 z0) (e4 z1 z2) (e5 z1 z2) (v0 z0) (v2 z1 z2)
  have v4 := fun z0 : M => fun z1 : M => p379 (M := M) (a0) (fun w1 : M => (e6 z0 w1 z1)) (fun w1 : M => (e7 z0 w1 z1)) ((fun w1 : M => v3 z0 w1 z1))
  have v5 := fun z0 : M => p379 (M := M) (a0) (fun w1 : M => (e8 w1 z0)) (fun w1 : M => (e9 w1 z0)) ((fun w1 : M => v4 w1 z0))
  have v6 := fun z0 : M => p201 (a0) (e11 z0) (e12 z0) (e13 z0) (v5 z0)
  have v7 := p584 (M := M) (a0) (fun w1 : M => (e14 w1)) (fun w1 : M => (e15 w1)) ((fun w1 : M => v6 w1))
  have v8 := p1540 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e14 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e15 x0_0))))) (v7)
  have v9 : (e21) := (show (e21) from v8)
  exact v9
-- Actual MMB 1838 bgcdeq
theorem p1839 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t106 (M := M) (a1) (a3)) (t106 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p1837 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 1840 bgcdeq1
theorem p1840 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t106 (M := M) (a0) (a2)) (t106 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p1839 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1841 bgcdeq2d
theorem p1841 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t106 (M := M) (a1) (a2)) (t106 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p1837 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 1842 bgcdeq2
theorem p1842 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t106 (M := M) (a0) (a1)) (t106 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p1841 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 1843 dfbgcd
theorem p1844 (a0 : M)  : (t10 (M := M) (t106 (M := M) (t28 (M := M)) (a0)) (t28 (M := M))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : Prop := (t48 (M := M) (e0) u0)
  let e2 (u0 : M) : M := (t45 (M := M) u0 (e0))
  let e3 (u0 : M) : M := (t45 (M := M) u0 (a0))
  let e4 (u0 : M) (u1 : M) : M := (t44 (M := M) (e3 u1) u0)
  let e5 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e2 u1) (e4 u0 u2))
  let e6 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e5 u0 u1 x0_0)))
  let e7 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e8 (u0 : M) : Prop := (t2 (e1 u0) (e7 u0))
  let e9  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e8 x0_0)))
  let e10 (u0 : M) : Prop := (t16 (M := M) u0 (e9))
  let e12  : Prop := (t1 ((show Prop from (t9 (M := M) (fun x0_0 : M => (e10 x0_0))))))
  let e14  : Prop := (t10 (M := M) ((show M from (t106 (M := M) (e0) (a0)))) (e0))
  let e15  : Prop := (t0 (e12) (e14))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e17 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (e0))
  let e18 (u0 : M) (u1 : M) : M := (t44 (M := M) (e3 u1) u0)
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e0) (e18 u0 u1))
  let e20 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e19 u0 x0_0)))
  let e21 (u0 : M) : Prop := (t48 (M := M) (e0) u0)
  let e22 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e20 u0)))
  let e23 (u0 : M) : Prop := (t2 (e21 u0) (e22 u0))
  let e24  : Prop := (t7)
  let e25 (u0 : M) (u1 : M) : Prop := (t48 (M := M) (e0) (e18 u0 u1))
  let e26 (u0 : M) (u1 : M) : Prop := (t1 (e19 u0 u1))
  let e27 (u0 : M) (u1 : M) : Prop := (t0 (e25 u0 u1) (e26 u0 u1))
  let e28 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 (e18 u0 u1))
  let e29 (u0 : M) (u1 : M) : Prop := (t0 (e19 u0 u1) (e24))
  have v0 := p1545 (M := M) (e9)
  have v1 : (e15) := (show (e15) from v0)
  have v2 := fun z0 : M => fun z1 : M => p891 (M := M) (e0) z1 z0
  have v3 := fun z0 : M => b794 (M := M) z0
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e16 z0 z1) (e17 z2) (v3 z2)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p801 (M := M) (e3 z2) z1 z0
  have v6 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p350 (M := M) (e16 z0 z1) (e2 z2) (e0) (e4 z1 z3) (e18 z0 z3) (v4 z0 z1 z2) (v5 z0 z1 z3)
  have v7 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e16 z0 z1) (fun w1 : M => (e5 z1 z2 w1)) (fun w1 : M => (e19 z0 w1)) ((fun w1 : M => v6 z0 z1 z2 w1))
  have v8 := fun z0 : M => fun z1 : M => p379 (M := M) (e16 z0 z1) (fun w1 : M => (e6 z1 w1)) (fun w1 : M => (e20 z0)) ((fun w1 : M => v7 z0 z1 w1))
  have v9 := fun z0 : M => fun z1 : M => p196 (e16 z0 z1) (e1 z1) (e21 z0) (e7 z1) (e22 z0) (v2 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => p593 (M := M) z0 (fun w0 : M => (e8 w0)) (e23 z0) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => fun z1 : M => p22 (e19 z0 z1) (e24)
  have v12 := fun z0 : M => fun z1 : M => p914 (M := M) (e0) (e18 z0 z1)
  have v13 : (∀ z0 : M, (∀ z1 : M, (e27 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e27 z0 z1))) from v12)
  have v14 := fun z0 : M => fun z1 : M => p866 (M := M) z0 (e3 z1)
  have v15 := fun z0 : M => fun z1 : M => p892 (M := M) (e0) z0 (e18 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p7 (e21 z0) (e28 z0 z1) (e25 z0 z1) (v14 z0 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p10 (e21 z0) (e25 z0 z1) (e26 z0 z1) (v13 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p10 (e21 z0) (e26 z0 z1) (e29 z0 z1) (v11 z0 z1) (v17 z0 z1)
  have v19 := fun z0 : M => p424 (M := M) (e21 z0) (fun w0 : M => (e19 z0 w0)) (e24) ((fun w0 : M => v18 z0 w0))
  have v20 := fun z0 : M => p424 (M := M) (e21 z0) (fun w0 : M => (e20 z0)) (e24) ((fun w0 : M => v19 z0))
  have v21 := fun z0 : M => p83 (e21 z0) (e22 z0) (e24) (v20 z0)
  have v22 := fun z0 : M => p155 (e10 z0) (e23 z0) (e24) (v10 z0) (v21 z0)
  have v23 := p320
  have v24 := fun z0 : M => p48 (e24) (e10 z0) (v22 z0) (v23)
  have v25 := p389 (M := M) (fun w0 : M => (e10 w0)) ((fun w0 : M => v24 w0))
  have v26 := b3 (e12) (e14) (v1) (v25)
  exact v26

end ZF209.MM0ModelReplay
end


