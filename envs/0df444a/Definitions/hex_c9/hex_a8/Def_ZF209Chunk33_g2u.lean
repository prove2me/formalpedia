-- Prove2me | Definitions.hex_c9.hex_a8.Def_ZF209Chunk33_g2u
-- name    : ZF209Chunk33_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:01:56.145311+00:00
-- url     : https://prove2.me/theorems/c9a8d9c3-aa0c-580b-b517-1792d9991666
-- title:
--   ZF209Chunk33_g2u
-- statement:
--   ZF209Chunk33_g2u is a chunk in the ZF209 development, the 33 successor importing only the published Def_ZF209Chunk32_g2u module. It develops ModelReplay and literal, bit, membership and bound-predicate certificates for theZF209 model.

module

public import Definitions.hex_28.hex_90.Def_ZF209Chunk32_g2u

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
/-! unit: ModelReplay2094 (from ProofSources/ModelReplay2094.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2094 eqlower
theorem p2094 (e : Nat → M) (a0 : (M → Prop)) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t3 (t49 (M := M) (a0)) (t17 (M := M) (a0) (t120 (t121 (a0))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e1 (u0 : M) (u1 : M) : M := (t44 (M := M) u1 u0)
  let e2 (u0 : M) (u1 : M) : M := (t44 (M := M) u1 u0)
  let e3 (u0 : M) : (M → Prop) := (t120 u0)
  let e4 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e3 u0))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e1 u0 u1) (a0))
  let e6 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (a0))
  let e7 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e4 u0 u2) (e5 u1 u2))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e4 u0 u2) (e6 u1 u2))
  let e9 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 u1 x0_0)))
  let e10 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 u0 u1 x0_0)))
  let e11 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e9 x0_0 u0)))
  let e12 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e10 x0_0 u0)))
  let e13 (u0 : M) : Prop := (t17 (M := M) (a0) (e3 u0))
  let e14  : Prop := (t9 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15  : M := (t28 (M := M))
  let e16 (u0 : M) : Prop := (t10 (M := M) u0 (e15))
  let e17 (u0 : M) : M := (t44 (M := M) u0 (e15))
  let e18 (u0 : M) : Prop := (t16 (M := M) (e17 u0) (a0))
  let e19 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e18 u1))
  let e20 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e19 u0 x0_0)))
  let e21  : Prop := (t9 (M := M) (fun x0_0 : M => (e20 x0_0)))
  let e22 (u0 : M) : M := (t29 (M := M) u0)
  let e23 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e22 u1))
  let e24 (u0 : M) (u1 : M) : M := (t44 (M := M) u1 (e22 u0))
  let e25 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e24 u0 u1) (a0))
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e4 u0 u2) (e25 u1 u2))
  let e27 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e26 u0 u1 x0_0)))
  let e28 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e27 x0_0 u0)))
  let e29 (u0 : M) : Prop := (t10 (M := M) (e17 u0) u0)
  let e30 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e31 (u0 : M) : Prop := (t3 (e18 u0) (e30 u0))
  let e32 (u0 : M) (u1 : M) : Prop := (t3 (e30 u1) (e4 u0 u1))
  let e33 (u0 : M) : Prop := (t0 (e20 u0) (e13 u0))
  let e34 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e35 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e36 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e34 u0 u3) (e35 u1 u2))
  let e37 (u0 : M) (u1 : M) : M := (t44 (M := M) u0 u1)
  let e38 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) (e37 u0 u1) (e2 u1 u2))
  let e39 (u0 : M) : (M → Prop) := (t120 u0)
  let e40 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e39 u1))
  let e41 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e37 u0 u1) (a0))
  let e42 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e40 u0 u2) (e41 u0 u1))
  let e43 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e42 x0_0 u0 u1)))
  let e44 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e45 (u0 : M) : M := (t61 (M := M) u0)
  let e46 (u0 : M) : M := (t60 (M := M) u0)
  let e47 (u0 : M) (u1 : M) : M := (t50 (M := M) (e44 u1) (e45 u0) (e46 u0))
  let e48 (u0 : M) (u1 : M) : (M → Prop) := (t120 (e47 u0 u1))
  let e49 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e15) (e48 u0 u1))
  let e50 (u0 : M) (u1 : M) : Prop := (t62 (M := M) (e47 u0 u1))
  let e51 (u0 : M) (u1 : M) : Prop := (t3 (e49 u0 u1) (e50 u0 u1))
  let e52 (u0 : M) (u1 : M) : Prop := (t3 (e50 u0 u1) (e44 u1))
  let e53 (u0 : M) (u1 : M) : Prop := (t3 (e49 u0 u1) (e44 u1))
  let e54 (u0 : M) (u1 : M) : Prop := (t0 (e52 u0 u1) (e53 u0 u1))
  let e55 (u0 : M) : Prop := (t1 (e44 u0))
  let e56 (u0 : M) : Prop := (t62 (M := M) (e46 u0))
  let e57 (u0 : M) : Prop := (t1 (e56 u0))
  let e58 (u0 : M) (u1 : M) : Prop := (t1 (e50 u0 u1))
  let e59 (u0 : M) (u1 : M) : Prop := (t0 (e55 u1) (e58 u0 u1))
  let e60 (u0 : M) (u1 : M) : Prop := (t0 (e50 u0 u1) (e44 u1))
  let e61 (u0 : M) : Prop := (t62 (M := M) (e45 u0))
  let e62 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u2 (e47 u0 u1))
  let e63 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e62 u0 u2 u3) (e16 u1))
  let e64 (u0 : M) : M := (t44 (M := M) (e15) u0)
  let e65 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e37 u0 u1) (e64 u1))
  let e66  : M := (t30 (M := M))
  let e67 (u0 : M) : M := (t46 (M := M) u0 (e66))
  let e68 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e67 u1) (e3 u0))
  let e69  : M := (t31 (M := M))
  let e70 (u0 : M) (u1 : M) : M := (t56 (M := M) (e47 u0 u1) (e69))
  let e71 (u0 : M) (u1 : M) : (M → Prop) := (t120 (e70 u0 u1))
  let e72 (u0 : M) (u1 : M) (u2 : M) : Prop := (t16 (M := M) (e67 u1) (e71 u0 u2))
  let e73 (u0 : M) : M := (t29 (M := M) (e67 u0))
  let e74 (u0 : M) (u1 : M) (u2 : M) : Prop := (t16 (M := M) (e73 u1) (e48 u0 u2))
  let e75 (u0 : M) : M := (t56 (M := M) (e45 u0) (e69))
  let e76 (u0 : M) : M := (t56 (M := M) (e46 u0) (e69))
  let e77 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e70 u0 u1) u0)
  let e78 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e72 u0 u1 u2) (e68 u0 u1))
  let e79 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e72 u0 u1 u2) (e74 u0 u1 u2))
  let e80 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e68 u0 u1) (e74 u0 u1 u2))
  let e81 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e79 u0 u1 u2) (e80 u0 u1 u2))
  let e82 (u0 : M) : Prop := (t1 (e16 u0))
  let e83 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t2 (e62 u0 u2 u3) (e82 u1))
  let e84 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e67 u0))
  let e85 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t2 (e83 u0 u1 u2 u4) (e84 u1 u3))
  let e86 (u0 : M) : Prop := (t13 (M := M) u0 (e15))
  let e87 (u0 : M) (u1 : M) (u2 : M) (u3 : M) (u4 : M) : Prop := (t0 (e85 u0 u1 u2 u3 u4) (e86 u1))
  let e88 (u0 : M) : Prop := (t10 (M := M) (e73 u0) u0)
  let e89 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t3 (e4 u0 u2) (e40 u1 u3))
  let e90 (u0 : M) : M := (t29 (M := M) u0)
  let e91 (u0 : M) (u1 : M) : M := (t44 (M := M) (e90 u1) u0)
  let e92 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t0 (e27 u0 u2) (e42 u1 u2 u3))
  let e93 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e27 u0 u1) (e62 u0 u1 u2))
  let e94 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e43 u0 x0_0)))
  let e95 (u0 : M) : Prop := (t0 (e11 u0) (e14))
  let e96  : Prop := (t0 (e21) (e14))
  let e97 (u0 : M) : Prop := (t0 (e12 u0) (e14))
  let e98 (u0 : M) : Prop := (t0 (e28 u0) (e14))
  let e99 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e100 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u0 u1)
  let e101 (u0 : M) (u1 : M) : Prop := (t0 (e99 u0) (e100 u0 u1))
  let e102 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e101 x0_0 u0)))
  let e103 (u0 : M) : Prop := (t10 (M := M) u0 (e15))
  let e104 (u0 : M) (u1 : M) : Prop := (t2 (e102 u1) (e103 u0))
  let e105  : (M → Prop) := (t120 (e15))
  let e106 (u0 : M) : Prop := (t16 (M := M) u0 (e105))
  let e107 (u0 : M) : Prop := (t1 (e106 u0))
  let e108 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 (e2 u0 u1))
  let e109 (u0 : M) (u1 : M) : Prop := (t48 (M := M) (e2 u0 u1) u0)
  let e110 (u0 : M) (u1 : M) : Prop := (t1 (e109 u0 u1))
  let e111 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (e2 u1 u2))
  let e112 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0 u1) (e109 u0 u1))
  let e113  : Prop := (t49 (M := M) (a0))
  let e114  : Prop := (t0 (e113) (e14))
  let e115 (u0 : M) : (M → Prop) := (t120 u0)
  let e116 (u0 : M) : Prop := (t17 (M := M) (e115 u0) (a0))
  let e117 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e115 u1) (e3 u0))
  let e118 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e119  : M := (t121 (a0))
  let e120 (u0 : M) : Prop := (t10 (M := M) (e119) u0)
  let e121 (u0 : M) : Prop := (t0 (e13 u0) (e120 u0))
  let e122  : (M → Prop) := (t120 (e119))
  let e123  : Prop := (t17 (M := M) (a0) (e122))
  let e124  : Prop := (t49 (M := M) (e122))
  let inductionCertificate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => e95 (v 0)) := {
    formula := (lowerInduction_certificate predicate).formula
    correct := by
      intro v
      classical
      simpa [e95,e11,e9,e7,e4,e3,e5,e1,e14,e13,t0,t1,t8,t9,t16,t17,t3,t2,t44,iff_iff_implies_and_implies] using
        (lowerInduction_certificate predicate).correct v
  }
  have v0 := fun z0 : M => fun z1 : M => p8 (e0 z0 z1)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p800 (M := M) (e0 z0 z1) z2 z0 z1 (v0 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => p574 (M := M) (e0 z0 z1) (e1 z0 z2) (e2 z1 z2) (a0) (v1 z0 z1 z2)
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p235 (e0 z1 z2) (e4 z0 z3) (e5 z1 z3) (e6 z2 z3) (v2 z1 z2 z3)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (M := M) (e0 z1 z2) (fun w1 : M => (e7 z0 z1 w1)) (fun w1 : M => (e8 z0 z2 w1)) ((fun w1 : M => v3 z0 z1 z2 w1))
  have v5 := fun z0 : M => fun z1 : M => p379 (M := M) (e0 z0 z1) (fun w1 : M => (e9 w1 z0)) (fun w1 : M => (e10 w1 z1)) ((fun w1 : M => v4 w1 z0 z1))
  have v6 := fun z0 : M => fun z1 : M => p191 (e0 z0 z1) (e11 z0) (e12 z1) (e14) (v5 z0 z1)
  have v7 := fun z0 : M => p8 (e16 z0)
  have v8 := fun z0 : M => fun z1 : M => p800 (M := M) (e16 z0) z1 z0 (e15) (v7 z0)
  have v9 := fun z0 : M => fun z1 : M => p574 (M := M) (e16 z0) (e1 z0 z1) (e17 z1) (a0) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => p235 (e16 z1) (e4 z0 z2) (e5 z1 z2) (e18 z2) (v9 z1 z2)
  have v11 := fun z0 : M => fun z1 : M => p371 (M := M) (e16 z1) (fun w1 : M => (e7 z0 z1 w1)) (fun w1 : M => (e19 z0 w1)) ((fun w1 : M => v10 z0 z1 w1))
  have v12 := fun z0 : M => p379 (M := M) (e16 z0) (fun w1 : M => (e9 w1 z0)) (fun w1 : M => (e20 w1)) ((fun w1 : M => v11 w1 z0))
  have v13 := fun z0 : M => p191 (e16 z0) (e11 z0) (e21) (e14) (v12 z0)
  have v14 := fun z0 : M => fun z1 : M => p8 (e23 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p800 (M := M) (e23 z0 z1) z2 z0 (e22 z1) (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p574 (M := M) (e23 z0 z1) (e1 z0 z2) (e24 z1 z2) (a0) (v15 z0 z1 z2)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p235 (e23 z1 z2) (e4 z0 z3) (e5 z1 z3) (e25 z2 z3) (v16 z1 z2 z3)
  have v18 := fun z0 : M => fun z1 : M => fun z2 : M => p371 (M := M) (e23 z1 z2) (fun w1 : M => (e7 z0 z1 w1)) (fun w1 : M => (e26 z0 z2 w1)) ((fun w1 : M => v17 z0 z1 z2 w1))
  have v19 := fun z0 : M => fun z1 : M => p379 (M := M) (e23 z0 z1) (fun w1 : M => (e9 w1 z0)) (fun w1 : M => (e27 w1 z1)) ((fun w1 : M => v18 w1 z0 z1))
  have v20 := fun z0 : M => fun z1 : M => p191 (e23 z0 z1) (e11 z0) (e28 z1) (e14) (v19 z0 z1)
  have v21 := fun z0 : M => p572 (M := M) (a0) (e17 z0) z0
  have v22 := fun z0 : M => b792 (M := M) z0
  have v23 := fun z0 : M => ((v21 z0) (v22 z0))
  have v24 := fun z0 : M => fun z1 : M => p8 (e19 z0 z1)
  have v25 := fun z0 : M => fun z1 : M => p159 (e19 z0 z1) (e4 z0 z1) (e18 z1) (e30 z1) (v23 z1) (v24 z0 z1)
  have v26 := fun z0 : M => fun z1 : M => p144 (e19 z0 z1) (e4 z0 z1) (e30 z1) (v25 z0 z1)
  have v27 := fun z0 : M => p337 (M := M) (fun w0 : M => (e19 z0 w0)) (fun w0 : M => (e32 z0 w0)) ((fun w0 : M => v26 z0 w0))
  have v28 : (∀ z0 : M, (e33 z0)) := (show (∀ z0 : M, (e33 z0)) from v27)
  have v29 := p377 (M := M) (fun w0 : M => (e20 w0)) (fun w0 : M => (e13 w0)) ((fun w0 : M => v28 w0))
  have v30 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p54 (e34 z0 z3) (e35 z1 z2)
  have v31 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p53 (e34 z0 z3) (e35 z1 z2)
  have v32 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p2018 (M := M) (e36 z0 z1 z2 z3) z1 z2 z3 z0 (v30 z0 z1 z2 z3) (v31 z0 z1 z2 z3)
  have v33 := fun z0 : M => fun z1 : M => fun z2 : M => p799 (M := M) z0 z2 z1
  have v34 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p63 (e34 z0 z4) (e35 z1 z3) (e38 z1 z2 z3) (v33 z1 z2 z3)
  have v35 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p574 (M := M) (e36 z0 z1 z3 z4) (e37 z1 z2) (e2 z2 z3) (a0) (v34 z0 z1 z2 z3 z4)
  have v36 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p233 (e36 z0 z1 z3 z4) (e40 z1 z4) (e4 z0 z3) (e41 z1 z2) (e6 z2 z3) (v32 z0 z1 z3 z4) (v35 z0 z1 z2 z3 z4)
  have v37 := fun z0 : M => fun z1 : M => fun z2 : M => p549 (M := M) (e34 z0 z2) (fun w0 : M => (e42 w0 z1 z2)) (fun w1 : M => (e8 z0 z1 w1)) ((fun w0 : M => (fun w1 : M => v36 z0 w0 z1 w1 z2)))
  have v38 := fun z0 : M => p483 (M := M) (fun w0 : M => (e43 z0 w0)) (fun w1 : M => (e10 w1 z0)) ((fun w0 : M => (fun w1 : M => v37 w1 z0 w0)))
  have v39 := fun z0 : M => fun z1 : M => p149 (e49 z0 z1) (e50 z0 z1) (e44 z1)
  have v40 := fun z0 : M => fun z1 : M => p2025 (M := M) (e47 z0 z1)
  have v41 := fun z0 : M => fun z1 : M => ((v39 z0 z1) (v40 z0 z1))
  have v42 := fun z0 : M => fun z1 : M => b2 (e44 z1) (e50 z0 z1)
  have v43 := fun z0 : M => fun z1 : M => p987 (M := M) (e44 z1) (e45 z0) (e46 z0)
  have v44 := fun z0 : M => fun z1 : M => p1187 (M := M) (e55 z1) (e47 z0 z1) (e46 z0) (v43 z0 z1)
  have v45 := fun z0 : M => p1201 (M := M) z0
  have v46 := fun z0 : M => fun z1 : M => p4 (e55 z1) (e57 z0) (v45 z0)
  have v47 := fun z0 : M => fun z1 : M => p126 (e55 z1) (e56 z0) (e50 z0 z1) (v44 z0 z1) (v46 z0 z1)
  have v48 := fun z0 : M => fun z1 : M => ((v42 z0 z1) (v47 z0 z1))
  have v49 := fun z0 : M => p1202 (M := M) z0
  have v50 := fun z0 : M => fun z1 : M => p986 (M := M) (e44 z1) (e45 z0) (e46 z0)
  have v51 := fun z0 : M => fun z1 : M => p1187 (M := M) (e44 z1) (e47 z0 z1) (e45 z0) (v50 z0 z1)
  have v52 := fun z0 : M => fun z1 : M => p122 (e44 z1) (e61 z0) (e50 z0 z1) (v49 z0) (v51 z0 z1)
  have v53 := fun z0 : M => fun z1 : M => p112 (e50 z0 z1) (e44 z1) (v48 z0 z1) (v52 z0 z1)
  have v54 := fun z0 : M => fun z1 : M => ((v41 z0 z1) (v53 z0 z1))
  have v55 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p54 (e62 z0 z2 z3) (e16 z1)
  have v56 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p53 (e62 z0 z2 z3) (e16 z1)
  have v57 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p2018 (M := M) (e63 z0 z1 z2 z3) z1 (e15) z3 (e47 z0 z2) (v55 z0 z1 z2 z3) (v56 z0 z1 z2 z3)
  have v58 := fun z0 : M => p809 (M := M) z0
  have v59 := fun z0 : M => fun z1 : M => p799 (M := M) z0 (e15) z1
  have v60 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p63 (e62 z0 z2 z3) (e16 z1) (e65 z1 z2) (v59 z1 z2)
  have v61 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p362 (M := M) (e63 z0 z1 z2 z3) (e37 z1 z2) (e64 z2) z2 (v58 z2) (v60 z0 z1 z2 z3)
  have v62 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p574 (M := M) (e63 z0 z1 z2 z3) (e37 z1 z2) z2 (a0) (v61 z0 z1 z2 z3)
  have v63 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p233 (e63 z0 z1 z2 z3) (e40 z1 z3) (e49 z0 z2) (e41 z1 z2) (e44 z2) (v57 z0 z1 z2 z3) (v62 z0 z1 z2 z3)
  have v64 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p122 (e63 z0 z1 z2 z3) (e53 z0 z2) (e42 z1 z2 z3) (v54 z0 z2) (v63 z0 z1 z2 z3)
  have v65 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p12 (e63 z0 z1 z2 z3) (e42 z1 z2 z3) (e27 z0 z2) (v64 z0 z1 z2 z3)
  have v66 := fun z0 : M => fun z1 : M => fun z2 : M => p151 (e68 z0 z1) (e72 z0 z1 z2) (e74 z0 z1 z2)
  have v67 := fun z0 : M => fun z1 : M => fun z2 : M => p2020 (M := M) (e67 z1) (e70 z0 z2) z0
  have v68 := fun z0 : M => p1207 (M := M) z0
  have v69 := fun z0 : M => fun z1 : M => p1061 (M := M) (e44 z1) (e47 z0 z1) (e45 z0) (e69) (v50 z0 z1)
  have v70 := fun z0 : M => fun z1 : M => p362 (M := M) (e44 z1) (e70 z0 z1) (e75 z0) z0 (v68 z0) (v69 z0 z1)
  have v71 := fun z0 : M => p1206 (M := M) z0
  have v72 := fun z0 : M => fun z1 : M => p1061 (M := M) (e55 z1) (e47 z0 z1) (e46 z0) (e69) (v43 z0 z1)
  have v73 := fun z0 : M => fun z1 : M => p362 (M := M) (e55 z1) (e70 z0 z1) (e76 z0) z0 (v71 z0) (v72 z0 z1)
  have v74 := fun z0 : M => fun z1 : M => p42 (e44 z1) (e77 z0 z1) (v70 z0 z1) (v73 z0 z1)
  have v75 := fun z0 : M => fun z1 : M => fun z2 : M => ((v67 z0 z1 z2) (v74 z0 z2))
  have v76 := fun z0 : M => fun z1 : M => fun z2 : M => ((v66 z0 z1 z2) (v75 z0 z1 z2))
  have v77 := fun z0 : M => fun z1 : M => fun z2 : M => p2031 (M := M) (e67 z1) (e47 z0 z2)
  have v78 := fun z0 : M => fun z1 : M => fun z2 : M => ((v76 z0 z1 z2) (v77 z0 z1 z2))
  have v79 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p54 (e83 z0 z1 z2 z4) (e84 z1 z3)
  have v80 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p574 (M := M) (e85 z0 z1 z2 z3 z4) z3 (e67 z1) (e3 z0) (v79 z0 z1 z2 z3 z4)
  have v81 := fun z0 : M => p880 (M := M) z0
  have v82 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p65 (e62 z0 z2 z4) (e82 z1) (e84 z1 z3)
  have v83 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (e87 z0 z1 z2 z3 z4)))))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (∀ z3 : M, (∀ z4 : M, (e87 z0 z1 z2 z3 z4)))))) from v82)
  have v84 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p10 (e85 z0 z1 z2 z3 z4) (e86 z1) (e88 z1) (v81 z1) (v83 z0 z1 z2 z3 z4)
  have v85 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p356 (M := M) (e85 z0 z1 z2 z3 z4) (e73 z1) z1 (v84 z0 z1 z2 z3 z4)
  have v86 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p64 (e62 z0 z2 z4) (e82 z1) (e84 z1 z3)
  have v87 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p2018 (M := M) (e85 z0 z1 z2 z3 z4) z1 (e73 z1) z4 (e47 z0 z2) (v85 z0 z1 z2 z3 z4) (v86 z0 z1 z2 z3 z4)
  have v88 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p233 (e85 z0 z1 z2 z3 z4) (e4 z0 z3) (e68 z0 z1) (e40 z1 z4) (e74 z0 z1 z2) (v80 z0 z1 z2 z3 z4) (v87 z0 z1 z2 z3 z4)
  have v89 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p122 (e85 z0 z1 z2 z3 z4) (e80 z0 z1 z2) (e89 z0 z1 z3 z4) (v78 z0 z1 z2) (v88 z0 z1 z2 z3 z4)
  have v90 := fun z0 : M => fun z1 : M => p812 (M := M) z1 z0
  have v91 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p740 (M := M) (e85 z0 z1 z2 z3 z4) z3 (e67 z1) (v79 z0 z1 z2 z3 z4)
  have v92 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p357 (M := M) (e85 z0 z1 z2 z3 z4) (e90 z3) (e73 z1) z1 (v91 z0 z1 z2 z3 z4) (v84 z0 z1 z2 z3 z4)
  have v93 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p798 (M := M) (e85 z0 z1 z2 z3 z4) (e90 z3) z1 z2 (v92 z0 z1 z2 z3 z4)
  have v94 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p361 (M := M) (e85 z0 z1 z2 z3 z4) (e24 z2 z3) (e91 z2 z3) (e37 z1 z2) (v90 z2 z3) (v93 z0 z1 z2 z3 z4)
  have v95 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p574 (M := M) (e85 z0 z1 z2 z3 z4) (e24 z2 z3) (e37 z1 z2) (a0) (v94 z0 z1 z2 z3 z4)
  have v96 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p233 (e85 z0 z1 z2 z3 z4) (e4 z0 z3) (e40 z1 z4) (e25 z2 z3) (e41 z1 z2) (v89 z0 z1 z2 z3 z4) (v95 z0 z1 z2 z3 z4)
  have v97 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => fun z4 : M => p106 (e85 z0 z1 z2 z3 z4) (e26 z0 z2 z3) (e42 z1 z2 z4) (v96 z0 z1 z2 z3 z4)
  have v98 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p448 (M := M) (e42 z1 z2 z3) (e83 z0 z1 z2 z3) (e67 z1) (fun w1 : M => (e26 z0 z2 w1)) ((fun w1 : M => v97 z0 z1 z2 w1 z3))
  have v99 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p99 (e62 z0 z2 z3) (e16 z1) (e92 z0 z1 z2 z3) (v65 z0 z1 z2 z3) (v98 z0 z1 z2 z3)
  have v100 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p85 (e62 z0 z2 z3) (e27 z0 z2) (e42 z1 z2 z3) (v99 z0 z1 z2 z3)
  have v101 := fun z0 : M => fun z1 : M => fun z2 : M => p338 (M := M) (e93 z0 z1 z2) (fun w0 : M => (e42 w0 z1 z2)) ((fun w0 : M => v100 z0 w0 z1 z2))
  have v102 := fun z0 : M => fun z1 : M => p442 (M := M) (e27 z0 z1) (e47 z0 z1) (fun w0 : M => (e43 z1 w0)) ((fun w0 : M => v101 z0 z1 w0))
  have v103 := fun z0 : M => p339 (M := M) (fun w0 : M => (e27 w0 z0)) (e94 z0) ((fun w0 : M => v102 w0 z0))
  have v104 := fun z0 : M => p153 (e28 z0) (e94 z0) (e12 z0) (v38 z0) (v103 z0)
  have v105 := fun z0 : M => p29 (e28 z0) (e12 z0) (e14) (v104 z0)
  have v106 := fun z0 : M => p741 (M := M) e (fun w1 : M => w1) (fun w0 : M => (e95 w0)) (fun w1 : M => (e96)) (fun w1 : M => (e97 w1)) (fun w1 : M => (e97 w1)) (fun w1 : M => (e98 w1)) inductionCertificate ((fun w0 : M => (fun w1 : M => v6 w0 w1))) ((fun w0 : M => (fun w1 : M => v13 w0))) ((fun w0 : M => (fun w1 : M => v6 w0 w1))) ((fun w0 : M => (fun w1 : M => v20 w0 w1))) ((fun w1 : M => v29)) ((fun w1 : M => v105 w1)) z0
  have v107 := fun z0 : M => fun z1 : M => p54 (e102 z1) (e103 z0)
  have v108 := fun z0 : M => fun z1 : M => fun z2 : M => p2019 (M := M) (e104 z0 z1) z2 z0 (e15) (v107 z0 z1)
  have v109 := fun z0 : M => p2044 (M := M) z0
  have v110 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e104 z0 z1) (e107 z2) (v109 z2)
  have v111 := fun z0 : M => fun z1 : M => p932 (M := M) z0 (e2 z0 z1)
  have v112 := fun z0 : M => fun z1 : M => p866 (M := M) z0 z1
  have v113 := fun z0 : M => fun z1 : M => p117 (e108 z0 z1) (e110 z0 z1) (v111 z0 z1) (v112 z0 z1)
  have v114 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e104 z0 z1) (e110 z1 z2) (v113 z1 z2)
  have v115 := fun z0 : M => fun z1 : M => fun z2 : M => p572 (M := M) (a0) z0 (e2 z1 z2)
  have v116 := fun z0 : M => fun z1 : M => fun z2 : M => p889 (M := M) z0 (e2 z1 z2) z1
  have v117 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e111 z0 z1 z2) (e99 z0) (e6 z1 z2) (e100 z0 z1) (e109 z1 z2) (v115 z0 z1 z2) (v116 z0 z1 z2)
  have v118 := fun z0 : M => fun z1 : M => p440 (M := M) (e2 z0 z1) (fun w0 : M => (e101 w0 z0)) (e112 z0 z1) ((fun w0 : M => v117 w0 z0 z1))
  have v119 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e102 z1) (e103 z0) (e112 z1 z2) (v118 z1 z2)
  have v120 := fun z0 : M => fun z1 : M => fun z2 : M => p50 (e104 z0 z1) (e109 z1 z2) (e6 z1 z2) (v114 z0 z1 z2) (v119 z0 z1 z2)
  have v121 := fun z0 : M => fun z1 : M => fun z2 : M => p139 (e104 z0 z1) (e106 z2) (e6 z1 z2) (v110 z0 z1 z2) (v120 z0 z1 z2)
  have v122 := fun z0 : M => fun z1 : M => fun z2 : M => p145 (e104 z0 z1) (e4 z0 z2) (e106 z2) (e6 z1 z2) (v108 z0 z1 z2) (v121 z0 z1 z2)
  have v123 := fun z0 : M => fun z1 : M => p338 (M := M) (e104 z0 z1) (fun w0 : M => (e8 z0 z1 w0)) ((fun w0 : M => v122 z0 z1 w0))
  have v124 := fun z0 : M => p442 (M := M) (e102 z0) (e15) (fun w0 : M => (e10 w0 z0)) ((fun w0 : M => v123 w0 z0))
  have v125 := fun z0 : M => p10 (e102 z0) (e12 z0) (e14) (v106 z0) (v124 z0)
  have v126 := p339 (M := M) (fun w0 : M => (e102 w0)) (e14) ((fun w0 : M => v125 w0))
  have v127 : (e114) := (show (e114) from v126)
  have v128 := fun z0 : M => p8 (e13 z0)
  have v129 := fun z0 : M => fun z1 : M => p2042 (M := M) z1 z0
  have v130 := fun z0 : M => fun z1 : M => p582 (M := M) (e115 z1) (a0) (e3 z0)
  have v131 := fun z0 : M => fun z1 : M => p159 (e13 z0) (e116 z1) (e117 z0 z1) (e118 z0 z1) (v129 z0 z1) (v130 z0 z1)
  have v132 := fun z0 : M => p751 (M := M) (e13 z0) z0 (fun w2 : M => (e116 w2)) ((fun w2 : M => v131 z0 w2))
  have v133 : (∀ z0 : M, (e121 z0)) := (show (∀ z0 : M, (e121 z0)) from v132)
  have v134 := fun z0 : M => p356 (M := M) (e13 z0) (e119) z0 (v133 z0)
  have v135 := fun z0 : M => p2015 (M := M) (e13 z0) z0 (e119) (v134 z0)
  have v136 := fun z0 : M => p564 (M := M) (a0) (e3 z0) (e122) (e13 z0) (v128 z0) (v135 z0)
  have v137 := p339 (M := M) (fun w0 : M => (e13 w0)) (e123) ((fun w0 : M => v136 w0))
  have v138 := p11 (e113) (e14) (e123) (v127) (v137)
  have v139 := p2090 (M := M) (e119)
  have v140 := p970 (M := M) (a0) (e122)
  have v141 := p122 (e123) (e124) (e113) (v139) (v140)
  have v142 := p112 (e113) (e123) (v138) (v141)
  exact v142

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralSetCodeCertificate (from ProofSources/ModelLiteralSetCodeCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalSetExtensional_iff (A B : M → Prop) : t17 A B ↔ ∀k, A k ↔ B k := by
 simp [t17,t8,t3,t2,t1,t0,t16,iff_def]
lemma literalSetInsertOr_iff (a b : Prop) : t4 a b ↔ a ∨ b := by
 simp [t4,t1,t0,or_iff_not_imp_left]
def literalInsertCodePredicate : ArithmeticSemiformula Nat 3 :=
 (∀¹ ((literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) 🡘 (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))
def literalInsertCode_certificate (e : Nat → M) :
 FunctionGraphCertificate e 2 (fun v=>t123 (v 0) (v 1)) := by
 let q : FormulaCertificate e 3 (fun v=>t17 (t120 (v 0)) (fun k=>t4 (t10 k (v 1)) (t120 (v 2) k))) := {
  formula := literalInsertCodePredicate
  correct := by
   intro v
   simp only [literalSetExtensional_iff,literalSetInsertOr_iff,t10]
   simp [literalInsertCodePredicate,Semiformula.eval_rew,Semiformula.eval_all,LogicalConnective.iff,Function.comp_def,Matrix.comp_vecCons']
   have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
    funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
   simp only [hv, ←iff_def]
   change (∀k, t120 (v 0) k ↔ (k=v 1 ∨ t120 (v 2) k)) ↔ (∀k, literalBitMembershipFormula.Eval ![k,v 0] e ↔ (k=v 1 ∨ literalBitMembershipFormula.Eval ![k,v 2] e))
   simp only [literalBitMembershipFormula_eval] }
 exact FunctionGraphCertificate.ofDescription q
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralBitParameterCertificate (from ProofSources/ModelLiteralBitParameterCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma fixedSecond_eval (φ : ArithmeticSemiformula Nat 2) (e : Nat → M) (x : M) :
 (Rew.bind (L:=ℒₒᵣ) ![#0,Semiterm.fvar 0] Semiterm.fvar ▹ φ).Eval ![x] e ↔ φ.Eval ![x,e 0] e := by
 rw [Semiformula.eval_rew]
 have hm : (fun i => Semiterm.val (L:=ℒₒᵣ) ![x] e (![#0,Semiterm.fvar 0] i : ArithmeticSemiterm Nat 1)) = ![x,e 0] := by
   funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
 change φ.Eval (fun i => Semiterm.val (L:=ℒₒᵣ) ![x] e (![#0,Semiterm.fvar 0] i : ArithmeticSemiterm Nat 1)) e ↔ _
 rw [hm]
def literalBitParameter_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v => t120 (e 0) (v 0)) where
 formula := Rew.bind (L:=ℒₒᵣ) ![#0,Semiterm.fvar 0] Semiterm.fvar ▹ literalBitMembershipFormula
 correct := by
   intro v
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
   rw [←hv,fixedSecond_eval]
   exact (literalBitMembershipFormula_eval e (v 0) (e 0)).symm
noncomputable def literalBitAt_certificate (e : Nat → M) (j : Nat) :
 FormulaCertificate e 1 (fun v => t120 (e j) (v 0)) := by
 simpa only [Nat.zero_add] using
  (literalBitParameter_certificate (fun i=>e (i+j))).reindexParameters e (fun i=>i+j) (fun _=>rfl)
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2120 (from ProofSources/ModelReplay2120.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2095 ellower
theorem p2095 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t0 (t49 (M := M) (a0)) (t3 (t16 (M := M) (a1) (t120 (t121 (a0)))) (t16 (M := M) (a1) (a0)))) := by
  let e0  : Prop := (t49 (M := M) (a0))
  let e2  : (M → Prop) := (t120 ((show M from (t121 (a0)))))
  let e3  : Prop := (t17 (M := M) (a0) (e2))
  have v0 := p104 (e0) (e3)
  have v1 := p2094 (M := M) e (a0) predicate
  have v2 := b3 ((show Prop from (t3 (e0) (e3)))) ((show Prop from (t0 (e0) (e3)))) (v0) (v1)
  have v3 := p575 (M := M) (e0) (a1) (a0) (e2) (v2)
  have v4 := p144 (e0) ((show Prop from (t16 (M := M) (a1) (a0)))) ((show Prop from (t16 (M := M) (a1) (e2)))) (v3)
  exact v4
-- Actual MMB 2096 lowerns
theorem p2096 (a0 : M)  : (t10 (M := M) (t121 (t120 (a0))) (a0)) := by
  let e0  : (M → Prop) := (t120 (a0))
  let e1  : M := (t121 (e0))
  let e4  : Prop := (t17 (M := M) (e0) ((show (M → Prop) from (t120 (e1)))))
  let e5  : Prop := (t10 (M := M) (a0) (e1))
  let ee : Nat → M := fun _ => a0
  have v0 := p341 (M := M) (a0) (e1)
  have v1 := p2041 (M := M) (a0) (e1)
  have v2 := p2094 (M := M) ee (e0) (literalBitAt_certificate ee 0)
  have v3 := p2090 (M := M) (a0)
  have v4 := p117 ((show Prop from (t49 (M := M) (e0)))) (e4) (v2) (v3)
  have v5 := b3 (e4) (e5) (v1) (v4)
  have v6 := b3 (e5) ((show Prop from (t10 (M := M) (e1) (a0)))) (v0) (v5)
  exact v6
-- Actual MMB 2097 eqlower1
theorem p2097 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t0 (t49 (M := M) (a0)) (t3 (t17 (M := M) (a0) (t120 (a1))) (t10 (M := M) (t121 (a0)) (a1)))) := by
  let e0  : (M → Prop) := (t120 (a1))
  let e1  : Prop := (t17 (M := M) (a0) (e0))
  let e2  : M := (t121 (a0))
  let e4  : Prop := (t49 (M := M) (a0))
  let e5  : Prop := (t10 (M := M) (e2) (a1))
  let e6  : Prop := (t2 (e4) (e5))
  let e7  : (M → Prop) := (t120 (e2))
  have v0 := p2096 (M := M) (a1)
  have v1 := p2092 (M := M) (a0) (e0)
  have v2 := p362 (M := M) (e1) (e2) ((show M from (t121 (e0)))) (a1) (v0) (v1)
  have v3 := p63 (e4) (e1) (e5) (v2)
  have v4 := p2094 (M := M) e (a0) predicate
  have v5 := p53 (e4) (e5)
  have v6 := p153 (e6) (e4) ((show Prop from (t17 (M := M) (a0) (e7)))) (v4) (v5)
  have v7 := p54 (e4) (e5)
  have v8 := p2015 (M := M) (e6) (e2) (a1) (v7)
  have v9 := p564 (M := M) (a0) (e7) (e0) (e6) (v6) (v8)
  have v10 := p114 (e4) (e1) (e5) (v3) (v9)
  exact v10
-- Actual MMB 2098 eqlower2
theorem p2098 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t0 (t49 (M := M) (a0)) (t3 (t17 (M := M) (t120 (a1)) (a0)) (t10 (M := M) (a1) (t121 (a0))))) := by
  let e0  : (M → Prop) := (t120 (a1))
  let e1  : M := (t121 (a0))
  have v0 := p556 (M := M) (e0) (a0)
  have v1 := p345 (M := M) (a1) (e1)
  have v2 := p2097 (M := M) e (a0) (a1) predicate
  have v3 := p172 ((show Prop from (t49 (M := M) (a0)))) ((show Prop from (t17 (M := M) (a0) (e0)))) ((show Prop from (t10 (M := M) (e1) (a1)))) ((show Prop from (t17 (M := M) (e0) (a0)))) ((show Prop from (t10 (M := M) (a1) (e1)))) (v0) (v1) (v2)
  exact v3
-- Actual MMB 2099 lowerinj
theorem p2104 (a0 : M) (a1 : M)  : (t3 (t16 (M := M) (a0) (t120 (t122 (M := M) (a1)))) (t10 (M := M) (a0) (a1))) := by
  let e4  : Prop := (t3 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 ((show M from (t122 (M := M) (a1)))))))))) ((show Prop from (t10 (M := M) (a0) (a1)))))
  have v0 := p2089 (M := M) (a0) (a1)
  have v1 : (e4) := (show (e4) from v0)
  exact v1
-- Actual MMB 2105 snid
theorem p2115 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t123 (a1) (a3)) (t123 (a2) (a4)))) := by
  let e0  : (M → Prop) := (t120 (a3))
  let e1  : (M → Prop) := (t120 (a4))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e6 (u0 : M) : Prop := (t4 (e2 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t4 (e3 u0) (e5 u0))
  let e13  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t123 (a1) (a3)))) ((show M from (t123 (a2) (a4))))))))
  have v0 := fun z0 : M => p349 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 := p2015 (M := M) (a0) (a3) (a4) (h1)
  have v2 := fun z0 : M => p575 (M := M) (a0) z0 (e0) (e1) (v1)
  have v3 := fun z0 : M => p243 (a0) (e2 z0) (e3 z0) (e4 z0) (e5 z0) (v0 z0) (v2 z0)
  have v4 := p584 (M := M) (a0) (fun w1 : M => (e6 w1)) (fun w1 : M => (e7 w1)) ((fun w1 : M => v3 w1))
  have v5 := p2091 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e6 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e7 x0_0))))) (v4)
  have v6 : (e13) := (show (e13) from v5)
  exact v6
-- Actual MMB 2116 inseq

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2146 (from ProofSources/ModelReplay2146.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2121 elins
theorem p2121 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t16 (M := M) (a0) (t120 (t123 (a1) (a2)))) (t4 (t10 (M := M) (a0) (a1)) (t16 (M := M) (a0) (t120 (a2))))) := by
  let e0  : M := (t123 (a1) (a2))
  let e1  : (M → Prop) := (t120 (e0))
  let e2  : Prop := (t16 (M := M) (a0) (e1))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e4  : (M → Prop) := (t120 (a2))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (e4))
  let e6 (u0 : M) : Prop := (t4 (e3 u0) (e5 u0))
  let e7  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e8  : Prop := (t16 (M := M) (a0) (e7))
  let e9  : Prop := (t10 (M := M) (a0) (a1))
  let e10  : Prop := (t16 (M := M) (a0) (e4))
  let e11  : Prop := (t4 (e9) (e10))
  let e12  : Prop := (t49 (M := M) (e7))
  let e13  : Prop := (t3 (e2) (e8))
  let e14  : Prop := (t0 (e12) (e13))
  let e15  : M := (t55 (M := M) (a1) (a2))
  let e16 (u0 : M) : Prop := (t47 (M := M) u0 (e15))
  let e17  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e16 x0_0)))
  let e18  : Prop := (t47 (M := M) (a1) (e15))
  let e19 (u0 : M) : Prop := (t0 (e3 u0) (e16 u0))
  let e20 (u0 : M) : Prop := (t0 (e5 u0) (e16 u0))
  let e21 (u0 : M) : Prop := (t0 (e6 u0) (e16 u0))
  let e22 (u0 : M) : Prop := (t0 (e20 u0) (e21 u0))
  let e23 (u0 : M) : Prop := (t48 (M := M) u0 (a2))
  let e24  : Prop := (t47 (M := M) (a2) (e15))
  let e25  : Prop := (t8 (M := M) (fun x0_0 : M => (e21 x0_0)))
  let e26  : Prop := (t18 (M := M) (e7) (e17))
  let e32 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let ee : Nat → M := fun i => Nat.casesOn i a1 (fun _ => a2)
  let predicate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e7 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.fvar 0)]) ⋎ (literalBitAt_certificate ee 1).formula
    correct := by
      intro v
      classical
      simp [e7,e6,e3,e5,e4,t15,t4,t0,t1,t10,t16,ee,←(literalBitAt_certificate ee 1).correct,or_iff_not_imp_left]
  }
  have v0 := p149 (e2) (e8) (e11)
  have v1 := p2095 (M := M) ee (e7) (a0) predicate
  have v2 : (e14) := (show (e14) from v1)
  have v3 := p972 (M := M) (e7) (e17)
  have v4 := p695 (M := M) (fun w0 : M => (e6 w0)) (fun w0 : M => (e16 w0))
  have v5 := fun z0 : M => p256 (e3 z0) (e5 z0) (e16 z0)
  have v6 := p1048 (M := M) (a1) (a2)
  have v7 := fun z0 : M => p853 (M := M) z0 (a1) (e15)
  have v8 := fun z0 : M => p122 (e3 z0) (e18) (e16 z0) (v6) (v7 z0)
  have v9 := fun z0 : M => ((v5 z0) (v8 z0))
  have v10 := fun z0 : M => p2043 (M := M) z0 (a2)
  have v11 := fun z0 : M => p894 (M := M) z0 (a2)
  have v12 := p1049 (M := M) (a1) (a2)
  have v13 := fun z0 : M => p4 (e23 z0) (e24) (v12)
  have v14 := fun z0 : M => p872 (M := M) (e23 z0) z0 (a2) (e15) (v11 z0) (v13 z0)
  have v15 := fun z0 : M => p11 (e5 z0) (e23 z0) (e16 z0) (v10 z0) (v14 z0)
  have v16 := fun z0 : M => ((v9 z0) (v15 z0))
  have v17 := b325 (M := M) (fun w0 : M => (e21 w0)) ((fun w0 : M => v16 w0))
  have v18 := p117 (e25) (e26) (v4) (v17)
  have v19 := ((v3) (v18))
  have v20 := p974 (M := M) (e15)
  have v21 := ((v19) (v20))
  have v22 := ((v2) (v21))
  have v23 := ((v0) (v22))
  have v24 := fun z0 : M => p346 (M := M) z0 (a0) (a1)
  have v25 := fun z0 : M => p572 (M := M) (e4) z0 (a0)
  have v26 := fun z0 : M => p243 (e32 z0) (e3 z0) (e9) (e5 z0) (e10) (v24 z0) (v25 z0)
  have v27 := p593 (M := M) (a0) (fun w0 : M => (e6 w0)) (e11) ((fun w0 : M => v26 w0))
  have v28 := ((v23) (v27))
  exact v28
-- Actual MMB 2122 inscom
theorem p2130 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t124 (a1)) (t124 (a2)))) := by
  let e0  : M := (t31 (M := M))
  let e7  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t124 (a1)))) ((show M from (t124 (a2))))))))
  have v0 := p1963 (M := M) (a0) (e0) (a1) (a2) (h0)
  have v1 := p839 (M := M) (a0) ((show M from (t117 (M := M) (e0) (a1)))) ((show M from (t117 (M := M) (e0) (a2)))) ((show M from (t30 (M := M)))) (v0)
  have v2 : (e7) := (show (e7) from v1)
  exact v2
-- Actual MMB 2131 uptoeq
theorem p2131 (a0 : M) (a1 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t124 (a0)) (t124 (a1)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p2130 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 2132 upto0
theorem p2132   : (t10 (M := M) (t124 (t28 (M := M))) (t28 (M := M))) := by
  let e0  : M := (t28 (M := M))
  let e1  : M := (t124 (e0))
  let e2  : M := (t30 (M := M))
  let e3  : M := (t46 (M := M) (e2) (e2))
  let e4  : M := (t31 (M := M))
  let e5  : M := (t117 (M := M) (e4) (e0))
  let e8  : Prop := (t0 ((show Prop from (t10 (M := M) (e5) (e2)))) ((show Prop from (t10 (M := M) (e1) (e3)))))
  have v0 := p342 (M := M) (e1) (e3) (e0)
  have v1 := p840 (M := M) (e5) (e2) (e2)
  have v2 : (e8) := (show (e8) from v1)
  have v3 := p1965 (M := M) (e4)
  have v4 := ((v2) (v3))
  have v5 := ((v0) (v4))
  have v6 := p848 (M := M) (e2)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 2133 uptoadd1
theorem p2133 (a0 : M)  : (t10 (M := M) (t44 (M := M) (t124 (a0)) (t30 (M := M))) (t117 (M := M) (t31 (M := M)) (a0))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t117 (M := M) (e0) (a0))
  let e2  : M := (t30 (M := M))
  let e3  : Prop := (t47 (M := M) (e2) (e1))
  let e7  : Prop := (t0 (e3) ((show Prop from (t10 (M := M) ((show M from (t44 (M := M) ((show M from (t124 (a0)))) (e2)))) (e1)))))
  let e10  : Prop := (t0 ((show Prop from (t48 (M := M) ((show M from (t28 (M := M)))) (e0)))) (e3))
  have v0 := p861 (M := M) (e1) (e2)
  have v1 : (e7) := (show (e7) from v0)
  have v2 := p1971 (M := M) (e0) (a0)
  have v3 : (e10) := (show (e10) from v2)
  have v4 := p919 (M := M)
  have v5 := ((v3) (v4))
  have v6 := ((v1) (v5))
  exact v6
-- Actual MMB 2134 sucupto
theorem p2134 (a0 : M)  : (t10 (M := M) (t29 (M := M) (t124 (a0))) (t117 (M := M) (t31 (M := M)) (a0))) := by
  let e0  : M := (t124 (a0))
  have v0 := p332 (M := M) ((show M from (t29 (M := M) (e0)))) ((show M from (t44 (M := M) (e0) ((show M from (t30 (M := M))))))) ((show M from (t117 (M := M) ((show M from (t31 (M := M)))) (a0))))
  have v1 := p813 (M := M) (e0)
  have v2 := ((v0) (v1))
  have v3 := p2133 (M := M) (a0)
  have v4 := ((v2) (v3))
  exact v4
-- Actual MMB 2135 uptoS
theorem p2135 (a0 : M)  : (t10 (M := M) (t124 (t29 (M := M) (a0))) (t61 (M := M) (t124 (a0)))) := by
  let e0  : M := (t29 (M := M) (a0))
  let e1  : M := (t124 (e0))
  let e2  : M := (t124 (a0))
  let e3  : M := (t61 (M := M) (e2))
  let e4  : M := (t30 (M := M))
  let e5  : M := (t44 (M := M) (e1) (e4))
  let e6  : M := (t31 (M := M))
  let e7  : M := (t117 (M := M) (e6) (e0))
  let e8  : M := (t44 (M := M) (e3) (e4))
  let e13  : M := (t117 (M := M) (e6) (a0))
  let e14  : M := (t45 (M := M) (e6) (e13))
  let e18  : M := (t29 (M := M) (e2))
  let e19  : M := (t45 (M := M) (e6) (e18))
  let e24  : M := (t45 (M := M) (e6) (e2))
  let e25  : M := (t44 (M := M) (e24) (e6))
  let e29  : M := (t60 (M := M) (e2))
  let e30  : M := (t44 (M := M) (e29) (e6))
  let e33  : Prop := (t10 (M := M) (e8) (e30))
  have v0 := p821 (M := M) (e1) (e3) (e4)
  have v1 := p342 (M := M) (e5) (e7) (e8)
  have v2 := p2133 (M := M) (e0)
  have v3 := ((v1) (v2))
  have v4 := p342 (M := M) (e7) (e14) (e8)
  have v5 := p1966 (M := M) (e6) (a0)
  have v6 := ((v4) (v5))
  have v7 := p332 (M := M) (e14) (e19) (e8)
  have v8 := p805 (M := M) (e6) (e18) (e13)
  have v9 := p2134 (M := M) (a0)
  have v10 := ((v8) (v9))
  have v11 := ((v7) (v10))
  have v12 := p342 (M := M) (e19) (e25) (e8)
  have v13 := b795 (M := M) (e6) (e2)
  have v14 := ((v12) (v13))
  have v15 := p344 (M := M) (e25) (e30) (e8)
  have v16 := p799 (M := M) (e24) (e29) (e6)
  have v17 := p1191 (M := M) (e2)
  have v18 := ((v16) (v17))
  have v19 := ((v15) (v18))
  have v20 := p812 (M := M) (e29) (e4)
  have v21 : (e33) := (show (e33) from v20)
  have v22 := ((v19) (v21))
  have v23 := ((v14) (v22))
  have v24 := ((v11) (v23))
  have v25 := ((v6) (v24))
  have v26 := ((v3) (v25))
  have v27 := p117 ((show Prop from (t10 (M := M) (e5) (e8)))) ((show Prop from (t10 (M := M) (e1) (e3)))) (v0) (v26)
  exact v27
-- Actual MMB 2136 uptolem
theorem p2136 (a0 : M) (a1 : M)  : (t2 (t10 (M := M) (t119 (M := M) (t124 (a1)) (a0)) (t124 (t46 (M := M) (a1) (a0)))) (t10 (M := M) (t57 (M := M) (t124 (a1)) (t117 (M := M) (t31 (M := M)) (a0))) (t124 (t54 (M := M) (a1) (a0))))) := by
  let e0  : M := (t31 (M := M))
  let e1  : M := (t54 (M := M) (a1) (a0))
  let e2  : M := (t117 (M := M) (e0) (e1))
  let e3  : M := (t30 (M := M))
  let e4  : M := (t28 (M := M))
  let e5  : Prop := (t48 (M := M) (e4) (e2))
  let e6  : Prop := (t48 (M := M) (e4) (e3))
  let e8  : M := (t124 (e1))
  let e9  : Prop := (t48 (M := M) (e8) (e2))
  let e10  : Prop := (t0 ((show Prop from (t2 (e5) (e6)))) (e9))
  let e13  : Prop := (t6)
  let e16  : M := (t117 (M := M) (e0) (a0))
  let e19  : M := (t46 (M := M) (a1) (a0))
  let e20  : M := (t124 (e19))
  let e21  : M := (t45 (M := M) (e16) (e20))
  let e22  : M := (t44 (M := M) (e21) (e8))
  let e23  : M := (t124 (a1))
  let e24  : M := (t44 (M := M) (e22) (e3))
  let e25  : M := (t44 (M := M) (e8) (e3))
  let e26  : M := (t44 (M := M) (e21) (e25))
  let e27  : M := (t44 (M := M) (e23) (e3))
  let e32  : M := (t44 (M := M) (e21) (e2))
  let e37  : M := (t117 (M := M) (e0) (a1))
  let e41  : M := (t45 (M := M) (e2) (e20))
  let e42  : M := (t45 (M := M) (e2) (e3))
  let e43  : M := (t44 (M := M) (e41) (e42))
  let e44  : Prop := (t47 (M := M) (a0) (a1))
  let e45  : Prop := (t10 (M := M) (e20) (e4))
  let e48  : Prop := (t1 (e44))
  let e50  : Prop := (t10 (M := M) (e41) (e21))
  let e56  : M := (t44 (M := M) (e20) (e3))
  let e57  : M := (t45 (M := M) (e2) (e56))
  let e61  : M := (t117 (M := M) (e0) (e19))
  let e62  : M := (t45 (M := M) (e2) (e61))
  let e67  : M := (t44 (M := M) (e1) (e19))
  let e73  : Prop := (t10 (M := M) (e22) (e23))
  let e78  : Prop := (t2 ((show Prop from (t10 (M := M) ((show M from (t119 (M := M) (e23) (a0)))) (e20)))) ((show Prop from (t10 (M := M) ((show M from (t57 (M := M) (e23) (e16)))) (e8)))))
  let e79  : Prop := (t0 (e13) (e78))
  have v0 := p924 (M := M) (e2) (e3)
  have v1 : (e10) := (show (e10) from v0)
  have v2 := p57 (e5) (e6)
  have v3 := p1971 (M := M) (e0) (e1)
  have v4 := p919 (M := M)
  have v5 := ((v3) (v4))
  have v6 := ((v2) (v5))
  have v7 := p918 (M := M)
  have v8 := ((v6) (v7))
  have v9 := ((v1) (v8))
  have v10 := p4 (e13) (e9) (v9)
  have v11 := p1979 (M := M) (e0) (e1) (a0)
  have v12 := p738 (M := M)
  have v13 := ((v11) (v12))
  have v14 := p1042 (M := M) (a1) (a0)
  have v15 := ((v13) (v14))
  have v16 := p4 (e13) ((show Prop from (t47 (M := M) (e2) (e16)))) (v15)
  have v17 := p893 (M := M) (e13) (e8) (e2) (e16) (v10) (v16)
  have v18 := p821 (M := M) (e22) (e23) (e3)
  have v19 := p342 (M := M) (e24) (e26) (e27)
  have v20 := p817 (M := M) (e21) (e8) (e3)
  have v21 := ((v19) (v20))
  have v22 := p344 (M := M) (e26) (e32) (e27)
  have v23 := p801 (M := M) (e21) (e25) (e2)
  have v24 := p2133 (M := M) (e1)
  have v25 := ((v23) (v24))
  have v26 := ((v22) (v25))
  have v27 := p344 (M := M) (e27) (e37) (e32)
  have v28 := p2133 (M := M) (a1)
  have v29 := ((v27) (v28))
  have v30 := p332 (M := M) (e32) (e43) (e37)
  have v31 := b790 (M := M) (e41) (e21) (e42) (e2)
  have v32 := p1039 (M := M) (a1) (a0)
  have v33 := p1963 (M := M) (e44) (e0) (e1) (a0) (v32)
  have v34 := p802 (M := M) (e44) (e2) (e16) (e20) (v33)
  have v35 := b794 (M := M) (e2)
  have v36 := p805 (M := M) (e2) (e20) (e4)
  have v37 := p362 (M := M) (e45) (e41) ((show M from (t45 (M := M) (e2) (e4)))) (e4) (v35) (v36)
  have v38 := b794 (M := M) (e16)
  have v39 := p805 (M := M) (e16) (e20) (e4)
  have v40 := p362 (M := M) (e45) (e21) ((show M from (t45 (M := M) (e16) (e4)))) (e4) (v38) (v39)
  have v41 := p359 (M := M) (e45) (e41) (e4) (e21) (v37) (v40)
  have v42 := p2132 (M := M)
  have v43 := p922 (M := M) (a1) (a0)
  have v44 := p2130 (M := M) (e48) (e19) (e4) (v43)
  have v45 := p362 (M := M) (e48) (e20) ((show M from (t124 (e4)))) (e4) (v42) (v44)
  have v46 := p10 (e48) (e45) (e50) (v41) (v45)
  have v47 := p42 (e44) (e50) (v34) (v46)
  have v48 := ((v31) (v47))
  have v49 := p828 (M := M) (e2)
  have v50 := ((v48) (v49))
  have v51 := ((v30) (v50))
  have v52 := p332 (M := M) (e43) (e57) (e37)
  have v53 := p832 (M := M) (e2) (e20) (e3)
  have v54 := ((v52) (v53))
  have v55 := p342 (M := M) (e57) (e62) (e37)
  have v56 := p805 (M := M) (e2) (e56) (e61)
  have v57 := p2133 (M := M) (e19)
  have v58 := ((v56) (v57))
  have v59 := ((v55) (v58))
  have v60 := p332 (M := M) (e62) ((show M from (t117 (M := M) (e0) (e67)))) (e37)
  have v61 := p1975 (M := M) (e0) (e1) (e19)
  have v62 := ((v60) (v61))
  have v63 := p1964 (M := M) (e0) (e67) (a1)
  have v64 := p1046 (M := M) (a1) (a0)
  have v65 := ((v63) (v64))
  have v66 := ((v62) (v65))
  have v67 := ((v59) (v66))
  have v68 := ((v54) (v67))
  have v69 := ((v51) (v68))
  have v70 := ((v29) (v69))
  have v71 := ((v26) (v70))
  have v72 := ((v21) (v71))
  have v73 := p117 ((show Prop from (t10 (M := M) (e24) (e27)))) (e73) (v18) (v72)
  have v74 := p4 (e13) (e73) (v73)
  have v75 := p1076 (M := M) (e13) (e20) (e8) (e23) (e16) (v17) (v74)
  have v76 : (e79) := (show (e79) from v75)
  have v77 := p318 (e78) (v76)
  exact v77
-- Actual MMB 2137 shrupto
theorem p2137 (a0 : M) (a1 : M)  : (t10 (M := M) (t119 (M := M) (t124 (a1)) (a0)) (t124 (t46 (M := M) (a1) (a0)))) := by
  let e0  : M := (t124 (a1))
  have v0 := p53 ((show Prop from (t10 (M := M) ((show M from (t119 (M := M) (e0) (a0)))) ((show M from (t124 ((show M from (t46 (M := M) (a1) (a0)))))))))) ((show Prop from (t10 (M := M) ((show M from (t57 (M := M) (e0) ((show M from (t117 (M := M) ((show M from (t31 (M := M)))) (a0))))))) ((show M from (t124 ((show M from (t54 (M := M) (a1) (a0))))))))))
  have v1 := p2136 (M := M) (a0) (a1)
  have v2 := ((v0) (v1))
  exact v2
-- Actual MMB 2138 shlupto
theorem p2139 (a0 : M) (a1 : M)  : (t3 (t16 (M := M) (a0) (t120 (t124 (a1)))) (t48 (M := M) (a0) (a1))) := by
  let e0  : M := (t124 (a1))
  let e3  : M := (t119 (M := M) (e0) (a0))
  let e4  : Prop := (t62 (M := M) (e3))
  let e5  : Prop := (t48 (M := M) (a0) (a1))
  let e10  : M := (t46 (M := M) (a1) (a0))
  let e11  : M := (t124 (e10))
  let e12  : Prop := (t62 (M := M) (e11))
  let e17  : M := (t28 (M := M))
  let e18  : Prop := (t10 (M := M) (e10) (e17))
  let e19  : Prop := (t1 (e18))
  let e20  : Prop := (t62 (M := M) (e17))
  let e24  : M := (t46 (M := M) (e10) ((show M from (t30 (M := M)))))
  let e25  : M := (t124 (e24))
  let e26  : M := (t29 (M := M) (e24))
  let e28  : Prop := (t0 (e19) ((show Prop from (t10 (M := M) (e26) (e10)))))
  let e29  : M := (t61 (M := M) (e25))
  let e35  : Prop := (t48 (M := M) (e17) (e10))
  let e37  : Prop := (t3 (e35) (e19))
  have v0 := p149 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t120 (e0))))))) (e4) (e5)
  have v1 := p2017 (M := M) (a0) (e0)
  have v2 := ((v0) (v1))
  have v3 := p149 (e4) (e12) (e5)
  have v4 := p1188 (M := M) (e3) (e11)
  have v5 := p2137 (M := M) (a0) (a1)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  have v8 := p152 (e12) (e19) (e5)
  have v9 := p1240 (M := M)
  have v10 := p4 (e12) ((show Prop from (t1 (e20)))) (v9)
  have v11 := p2132 (M := M)
  have v12 := p2131 (M := M) (e10) (e17)
  have v13 := p362 (M := M) (e18) (e11) ((show M from (t124 (e17)))) (e17) (v11) (v12)
  have v14 := p1187 (M := M) (e18) (e11) (e17) (v13)
  have v15 := p106 (e18) (e12) (e20) (v14)
  have v16 := p23 (e18) (e12) (e20) (v15)
  have v17 := p50 (e12) (e20) (e18) (v10) (v16)
  have v18 := p1202 (M := M) (e25)
  have v19 := p2135 (M := M) (e24)
  have v20 := p880 (M := M) (e10)
  have v21 : (e28) := (show (e28) from v20)
  have v22 := p2130 (M := M) (e19) (e26) (e10) (v21)
  have v23 := p361 (M := M) (e19) (e29) ((show M from (t124 (e26)))) (e11) (v19) (v22)
  have v24 := p1187 (M := M) (e19) (e29) (e11) (v23)
  have v25 := p121 (e19) ((show Prop from (t62 (M := M) (e29)))) (e12) (v18) (v24)
  have v26 := p112 (e12) (e19) (v17) (v25)
  have v27 := ((v8) (v26))
  have v28 := p149 (e5) (e35) (e19)
  have v29 := p940 (M := M) (a0) (a1)
  have v30 := ((v28) (v29))
  have v31 := p903 (M := M) (e10)
  have v32 : (e37) := (show (e37) from v31)
  have v33 := ((v30) (v32))
  have v34 := ((v27) (v33))
  have v35 := ((v7) (v34))
  have v36 := ((v2) (v35))
  exact v36
-- Actual MMB 2140 uptoss
theorem p2140 (a0 : M) (a1 : M)  : (t3 (t18 (M := M) (t120 (t124 (a0))) (t120 (t124 (a1)))) (t47 (M := M) (a0) (a1))) := by
  let e1  : (M → Prop) := (t120 ((show M from (t124 (a0)))))
  let e2  : Prop := (t16 (M := M) (a1) (e1))
  let e3  : Prop := (t48 (M := M) (a1) (a0))
  let e5  : (M → Prop) := (t120 ((show M from (t124 (a1)))))
  let e6  : Prop := (t16 (M := M) (a1) (e5))
  let e7  : Prop := (t48 (M := M) (a1) (a1))
  let e8  : Prop := (t18 (M := M) (e1) (e5))
  let e11  : Prop := (t47 (M := M) (a0) (a1))
  let e14 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e15 (u0 : M) : Prop := (t48 (M := M) u0 (a0))
  let e16 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e17 (u0 : M) : Prop := (t48 (M := M) u0 (a1))
  let e18 (u0 : M) : Prop := (t0 (e15 u0) (e17 u0))
  let e19 (u0 : M) : Prop := (t0 (e14 u0) (e16 u0))
  let e20  : Prop := (t0 (e11) (e8))
  have v0 := p913 (M := M) (a1)
  have v1 := p931 (M := M) (a1) (a0)
  have v2 := p2139 (M := M) (a1) (a0)
  have v3 := p2139 (M := M) (a1) (a1)
  have v4 := p195 (e2) (e3) (e6) (e7) (v2) (v3)
  have v5 := p607 (M := M) (e1) (e5) (a1)
  have v6 := p153 (e8) ((show Prop from (t0 (e2) (e6)))) ((show Prop from (t0 (e3) (e7)))) (v4) (v5)
  have v7 := p162 (e8) ((show Prop from (t1 (e11)))) (e3) (e7) (v1) (v6)
  have v8 := p44 (e8) (e11) (e7) (v7)
  have v9 := p7 (e8) ((show Prop from (t1 (e7)))) (e11) (v0) (v8)
  have v10 := fun z0 : M => p2139 (M := M) z0 (a0)
  have v11 := fun z0 : M => p2139 (M := M) z0 (a1)
  have v12 := fun z0 : M => p195 (e14 z0) (e15 z0) (e16 z0) (e17 z0) (v10 z0) (v11 z0)
  have v13 := fun z0 : M => p892 (M := M) z0 (a0) (a1)
  have v14 := fun z0 : M => p23 (e15 z0) (e11) (e17 z0) (v13 z0)
  have v15 := fun z0 : M => p154 (e11) (e18 z0) (e19 z0) (v12 z0) (v14 z0)
  have v16 := p338 (M := M) (e11) (fun w0 : M => (e19 w0)) ((fun w0 : M => v15 w0))
  have v17 : (e20) := (show (e20) from v16)
  have v18 := p112 (e8) (e11) (v9) (v17)
  exact v18
-- Actual MMB 2141 uptoS_ins
theorem p2144 (a0 : (M → Prop))  : (t3 (t49 (M := M) (a0)) (t9 (M := M) (fun x1_0 : M => (t18 (M := M) (a0) (t120 (t124 x1_0)))))) := by
  let e0 (u0 : M) : M := (t124 u0)
  let e1 (u0 : M) : (M → Prop) := (t120 (e0 u0))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e1 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u0 u1)
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e3 u0 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t3 (e3 u0 u1) (e2 u0 u1))
  let e6 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0) (e3 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0) (e2 u0 u1))
  let e9 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e10 (u0 : M) : Prop := (t18 (M := M) (a0) (e1 u0))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10 u0))
  let e14  : Prop := (t3 ((show Prop from (t49 (M := M) (a0)))) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e10 x0_0))))))
  have v0 := fun z0 : M => fun z1 : M => p142 (e2 z0 z1) (e3 z0 z1)
  have v1 := fun z0 : M => fun z1 : M => p2139 (M := M) z0 z1
  have v2 := fun z0 : M => fun z1 : M => b3 (e4 z0 z1) (e5 z0 z1) (v0 z0 z1) (v1 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p194 (e6 z0) (e3 z0 z1) (e2 z0 z1) (v2 z0 z1)
  have v4 := fun z0 : M => p367 (M := M) (fun w0 : M => (e7 w0 z0)) (fun w0 : M => (e8 w0 z0)) ((fun w0 : M => v3 w0 z0))
  have v5 : (∀ z0 : M, (e11 z0)) := (show (∀ z0 : M, (e11 z0)) from v4)
  have v6 := p380 (M := M) (fun w0 : M => (e9 w0)) (fun w0 : M => (e10 w0)) ((fun w0 : M => v5 w0))
  have v7 : (e14) := (show (e14) from v6)
  exact v7
-- Actual MMB 2145 sizeeqd
theorem p2145 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t125 (a1)) (t125 (a2)))) := by
  let e0 (u0 : M) : M := (t124 u0)
  let e1 (u0 : M) : (M → Prop) := (t120 (e0 u0))
  let e2 (u0 : M) : Prop := (t18 (M := M) (a1) (e1 u0))
  let e3 (u0 : M) : Prop := (t18 (M := M) (a2) (e1 u0))
  let e9  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t125 (a1)))) ((show M from (t125 (a2))))))))
  have v0 := fun z0 : M => p602 (M := M) (a0) (a1) (a2) (e1 z0) (h0)
  have v1 := p584 (M := M) (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v0 w1))
  have v2 := p1540 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e3 x0_0))))) (v1)
  have v3 : (e9) := (show (e9) from v2)
  exact v3
-- Actual MMB 2146 sizeeq
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelBoundPredicateCertificate (from ProofSources/ModelBoundPredicateCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalUpto_member (k n : M) : t120 (t124 n) k ↔ k<n := by
 have h := p2139 k n
 simpa [t3,t2,t0,t1,t16,literalLt_order,iff_def] using h

def boundPredicateFormula (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 1 :=
 (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ ⇜ ((Semiterm.bvar 0) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))
lemma boundPredicateFormula_eval (φ : ArithmeticSemiformula Nat 1) (e : Nat → M) (n : M) :
 (boundPredicateFormula φ).Eval ![n] e ↔ ∀k,φ.Eval ![k] e → k<n := by
 simp [boundPredicateFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]

def boundPredicate_certificate {e : Nat → M} {P : M → Prop}
 (p : FormulaCertificate e 1 (fun v=>P (v 0))) :
 FormulaCertificate e 1 (fun v=>t18 P (t120 (t124 (v 0)))) where
 formula := boundPredicateFormula p.formula
 correct := by
   intro v
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
   rw [←hv,boundPredicateFormula_eval]
   simp only [←p.correct]
   simp [t18,t8,t0,t1,t16,literalUpto_member]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2150 (from ProofSources/ModelReplay2150.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2147 sssize
theorem p2147 (e : Nat → M) (a0 : (M → Prop)) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t3 (t49 (M := M) (a0)) (t18 (M := M) (a0) (t120 (t124 (t125 (a0)))))) := by
  let e1 (u0 : M) : M := (t124 u0)
  let e2 (u0 : M) : (M → Prop) := (t120 (e1 u0))
  let e3 (u0 : M) : Prop := (t18 (M := M) (a0) (e2 u0))
  let e4  : Prop := (t9 (M := M) (fun x0_0 : M => (e3 x0_0)))
  let e5  : M := (t125 (a0))
  let e6  : M := (t124 (e5))
  let e7  : (M → Prop) := (t120 (e6))
  let e8  : Prop := (t18 (M := M) (a0) (e7))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e14 (u0 : M) : M := (t124 u0)
  let e15 (u0 : M) : (M → Prop) := (t120 (e14 u0))
  let e16 (u0 : M) : Prop := (t18 (M := M) (a0) (e15 u0))
  let e17 (u0 : M) : Prop := (t10 (M := M) u0 (e5))
  let e18  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e16 x0_0)))
  let e19 (u0 : M) : Prop := (t16 (M := M) u0 (e18))
  let e20  : Prop := (t16 (M := M) (e5) (e18))
  let e21 (u0 : M) : Prop := (t0 (e19 u0) (e20))
  let e22 (u0 : M) : Prop := (t10 (M := M) u0 (e5))
  have v0 := p149 ((show Prop from (t49 (M := M) (a0)))) (e4) (e8)
  have v1 := p2144 (M := M) (a0)
  have v2 := ((v0) (v1))
  have v3 := fun z0 : M => fun z1 : M => p2131 (M := M) z1 z0
  have v4 := fun z0 : M => fun z1 : M => p2015 (M := M) (e13 z0 z1) (e14 z1) (e1 z0) (v3 z0 z1)
  have v5 := fun z0 : M => fun z1 : M => p604 (M := M) (e13 z0 z1) (a0) (e15 z1) (e2 z0) (v4 z0 z1)
  have v6 := fun z0 : M => p593 (M := M) z0 (fun w0 : M => (e16 w0)) (e3 z0) ((fun w0 : M => v5 z0 w0))
  have v7 := fun z0 : M => p2131 (M := M) z0 (e5)
  have v8 := fun z0 : M => p2015 (M := M) (e17 z0) (e14 z0) (e6) (v7 z0)
  have v9 := fun z0 : M => p604 (M := M) (e17 z0) (a0) (e15 z0) (e7) (v8 z0)
  have v10 := p593 (M := M) (e5) (fun w0 : M => (e16 w0)) (e8) ((fun w0 : M => v9 w0))
  have v11 := fun z0 : M => p1543 (M := M) e (e18) z0 (boundPredicate_certificate predicate)
  have v12 : (∀ z0 : M, (e21 z0)) := (show (∀ z0 : M, (e21 z0)) from v11)
  have v13 := fun z0 : M => p153 (e19 z0) (e20) (e8) (v10) (v12 z0)
  have v14 := fun z0 : M => p156 (e3 z0) (e19 z0) (e8) (v6 z0) (v13 z0)
  have v15 := p339 (M := M) (fun w0 : M => (e3 w0)) (e8) ((fun w0 : M => v14 w0))
  have v16 := fun z0 : M => p2131 (M := M) z0 (e5)
  have v17 := fun z0 : M => p2015 (M := M) (e22 z0) (e1 z0) (e6) (v16 z0)
  have v18 := fun z0 : M => p604 (M := M) (e22 z0) (a0) (e2 z0) (e7) (v17 z0)
  have v19 := p445 (M := M) (e5) (fun w0 : M => (e3 w0)) (e8) ((fun w0 : M => v18 w0))
  have v20 := p112 (e4) (e8) (v15) (v19)
  have v21 := ((v2) (v20))
  exact v21
-- Actual MMB 2148 sizess1
theorem p2148 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t0 (t18 (M := M) (a0) (t120 (t124 (a1)))) (t47 (M := M) (t125 (a0)) (a1))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : M := (t124 u0)
  let e2  : M := (t124 (a1))
  let e3 (u0 : M) : (M → Prop) := (t120 (e1 u0))
  let e4  : (M → Prop) := (t120 (e2))
  let e5 (u0 : M) : Prop := (t18 (M := M) (a0) (e3 u0))
  let e6  : Prop := (t18 (M := M) (a0) (e4))
  let e7  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e8  : Prop := (t16 (M := M) (a1) (e7))
  let e10  : Prop := (t47 (M := M) ((show M from (t125 (a0)))) (a1))
  let e11  : Prop := (t0 (e8) (e10))
  have v0 := fun z0 : M => p2131 (M := M) z0 (a1)
  have v1 := fun z0 : M => p2015 (M := M) (e0 z0) (e1 z0) (e2) (v0 z0)
  have v2 := fun z0 : M => p604 (M := M) (e0 z0) (a0) (e3 z0) (e4) (v1 z0)
  have v3 := p593 (M := M) (a1) (fun w0 : M => (e5 w0)) (e6) ((fun w0 : M => v2 w0))
  have v4 := p1544 (M := M) e (e7) (a1) (boundPredicate_certificate predicate)
  have v5 : (e11) := (show (e11) from v4)
  have v6 := p156 (e6) (e8) (e10) (v3) (v5)
  exact v6
-- Actual MMB 2149 sizess
theorem p2149 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0)))  : (t0 (t49 (M := M) (a0)) (t3 (t18 (M := M) (a0) (t120 (t124 (a1)))) (t47 (M := M) (t125 (a0)) (a1)))) := by
  let e0  : Prop := (t49 (M := M) (a0))
  let e2  : (M → Prop) := (t120 ((show M from (t124 (a1)))))
  let e3  : Prop := (t18 (M := M) (a0) (e2))
  let e4  : M := (t125 (a0))
  let e5  : Prop := (t47 (M := M) (e4) (a1))
  let e8  : (M → Prop) := (t120 ((show M from (t124 (e4)))))
  let e10  : Prop := (t18 (M := M) (e8) (e2))
  have v0 := p2148 (M := M) e (a0) (a1) predicate
  have v1 := p4 (e0) ((show Prop from (t0 (e3) (e5)))) (v0)
  have v2 := p2140 (M := M) (e4) (a1)
  have v3 := p2147 (M := M) e (a0) predicate
  have v4 := p610 (M := M) (a0) (e8) (e2)
  have v5 := p155 (e0) ((show Prop from (t18 (M := M) (a0) (e8)))) ((show Prop from (t0 (e10) (e3)))) (v3) (v4)
  have v6 := p162 (e0) (e5) (e10) (e3) (v2) (v5)
  have v7 := p113 (e0) (e3) (e5) (v1) (v6)
  exact v7
-- Actual MMB 2150 sizeupto
theorem p2150 (a0 : M)  : (t10 (M := M) (t125 (t120 (t124 (a0)))) (a0)) := by
  let e0  : M := (t124 (a0))
  let e1  : (M → Prop) := (t120 (e0))
  let e2  : M := (t125 (e1))
  let e12  : Prop := (t18 (M := M) (e1) ((show (M → Prop) from (t120 ((show M from (t124 (e2))))))))
  let ee : Nat → M := fun _ => t124 a0
  have v0 := p875 (M := M) (e2) (a0)
  have v1 := p2149 (M := M) ee (e1) (a0) (literalBitAt_certificate ee 0)
  have v2 := p2090 (M := M) (e0)
  have v3 := ((v1) (v2))
  have v4 := p609 (M := M) (e1)
  have v5 := p117 ((show Prop from (t18 (M := M) (e1) (e1)))) ((show Prop from (t47 (M := M) (e2) (a0)))) (v3) (v4)
  have v6 := ((v0) (v5))
  have v7 := p2140 (M := M) (a0) (e2)
  have v8 := p2147 (M := M) ee (e1) (literalBitAt_certificate ee 0)
  have v9 := p117 ((show Prop from (t49 (M := M) (e1)))) (e12) (v8) (v2)
  have v10 := p117 (e12) ((show Prop from (t47 (M := M) (a0) (e2)))) (v7) (v9)
  have v11 := ((v6) (v10))
  exact v11

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2210 (from ProofSources/ModelReplay2210.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2183 xabfini
theorem p2191 (a0 : M) (a1 : M)  : (t13 (M := M) (t131 (a0) (a1)) (t28 (M := M))) := by
  let e3  : Prop := (t13 (M := M) ((show M from (t131 (a0) (a1)))) ((show M from (t28 (M := M)))))
  have v0 := b734 (M := M) ((show M from (t63 (M := M) (a0) (a1))))
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 2192 ltconsid1
theorem p2193 (a0 : M) (a1 : M)  : (t48 (M := M) (a1) (t131 (a0) (a1))) := by
  let e0  : M := (t63 (M := M) (a0) (a1))
  let e1  : Prop := (t47 (M := M) (a1) (e0))
  let e3  : Prop := (t48 (M := M) (a1) ((show M from (t131 (a0) (a1)))))
  let e4  : Prop := (t3 (e1) (e3))
  have v0 := p910 (M := M) (a1) (e0)
  have v1 : (e4) := (show (e4) from v0)
  have v2 := p1257 (M := M) (a0) (a1)
  have v3 := p117 (e1) (e3) (v1) (v2)
  exact v3
-- Actual MMB 2194 consfstsnd
theorem p2194 (a0 : M)  : (t0 (t13 (M := M) (a0) (t28 (M := M))) (t10 (M := M) (t131 (t64 (M := M) (t46 (M := M) (a0) (t30 (M := M)))) (t65 (M := M) (t46 (M := M) (a0) (t30 (M := M))))) (a0))) := by
  let e1  : M := (t46 (M := M) (a0) ((show M from (t30 (M := M)))))
  let e2  : M := (t64 (M := M) (e1))
  let e3  : M := (t65 (M := M) (e1))
  let e4  : M := (t63 (M := M) (e2) (e3))
  let e6  : M := (t131 (e2) (e3))
  let e7  : M := (t29 (M := M) (e1))
  let e9  : Prop := (t0 ((show Prop from (t10 (M := M) (e4) (e1)))) ((show Prop from (t10 (M := M) (e6) (e7)))))
  have v0 := p739 (M := M) (e4) (e1)
  have v1 : (e9) := (show (e9) from v0)
  have v2 := p1279 (M := M) (e1)
  have v3 := ((v1) (v2))
  have v4 := p880 (M := M) (a0)
  have v5 := p360 (M := M) ((show Prop from (t13 (M := M) (a0) ((show M from (t28 (M := M))))))) (e6) (e7) (a0) (v3) (v4)
  exact v5
-- Actual MMB 2195 excons
theorem p2199 (a0 : M) (a1 : M)  : (t10 (M := M) (t64 (M := M) (t46 (M := M) (t131 (a0) (a1)) (t30 (M := M)))) (a0)) := by
  let e2  : M := (t46 (M := M) ((show M from (t131 (a0) (a1)))) ((show M from (t30 (M := M)))))
  let e4  : M := (t63 (M := M) (a0) (a1))
  let e6  : Prop := (t10 (M := M) (e2) (e4))
  have v0 := p342 (M := M) ((show M from (t64 (M := M) (e2)))) ((show M from (t64 (M := M) (e4)))) (a0)
  have v1 := p1267 (M := M) (e2) (e4)
  have v2 := p849 (M := M) (e4)
  have v3 : (e6) := (show (e6) from v2)
  have v4 := ((v1) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1277 (M := M) (a0) (a1)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 2200 conssnd
theorem p2200 (a0 : M) (a1 : M)  : (t10 (M := M) (t65 (M := M) (t46 (M := M) (t131 (a0) (a1)) (t30 (M := M)))) (a1)) := by
  let e2  : M := (t46 (M := M) ((show M from (t131 (a0) (a1)))) ((show M from (t30 (M := M)))))
  let e4  : M := (t63 (M := M) (a0) (a1))
  let e6  : Prop := (t10 (M := M) (e2) (e4))
  have v0 := p342 (M := M) ((show M from (t65 (M := M) (e2)))) ((show M from (t65 (M := M) (e4)))) (a1)
  have v1 := p1269 (M := M) (e2) (e4)
  have v2 := p849 (M := M) (e4)
  have v3 : (e6) := (show (e6) from v2)
  have v4 := ((v1) (v3))
  have v5 := ((v0) (v4))
  have v6 := p1278 (M := M) (a0) (a1)
  have v7 := ((v5) (v6))
  exact v7
-- Actual MMB 2201 lecons1

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2256 (from ProofSources/ModelReplay2256.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2255 rlameqs
theorem p2255 (e : Nat → M) (a1 : M → M) (a2 : M → M) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a2 (v 0)))  : (∀ z0 : M, (t17 (M := M) (t120 (t135 (M := M) (a1 z0) (fun x2_0 : M => (a2 x2_0)))) (t81 (M := M) (t82 (M := M) (fun x2_0 : M => (a2 x2_0))) (t120 (a1 z0))))) := by
  let e1 (u0 : M) : (M → Prop) := (t120 (a1 u0))
  let e2 (u0 : M) : (M → Prop) := (t81 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a2 x0_0))))) (e1 u0))
  let e3 (u0 : M) : M := (t135 (M := M) (a1 u0) (fun x0_0 : M => (a2 x0_0)))
  let e4 (u0 : M) : (M → Prop) := (t120 (e3 u0))
  let e5 (u0 : M) : Prop := (t49 (M := M) (e2 u0))
  let e6 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6 u0))
  let e8 (u0 : M) : Prop := (t49 (M := M) (e1 u0))
  let e9 (u0 : M) : Prop := (t17 (M := M) (e4 u0) (e2 u0))
  let ee (x : M) : Nat → M := fun i => Nat.casesOn i (a1 x) e
  let restrictionCertificate (x : M) : ZF209.MM0ModelPeano.FormulaCertificate (ee x) 1 (fun v => e2 x (v 0)) :=
    literalRestrictedGraph_certificate (literalBitAt_certificate (ee x) 0) (graph.prependParameter (a1 x))
  have v0 := fun z0 : M => p555 (M := M) (e2 z0) (e4 z0)
  have v1 := fun z0 : M => p2094 (M := M) (ee z0) (e2 z0) (restrictionCertificate z0)
  have v2 : (∀ z0 : M, (e7 z0)) := (show (∀ z0 : M, (e7 z0)) from v1)
  have v3 := fun z0 : M => p1450 (M := M) e (fun w0 : M => (e1 w0)) (fun w0 : M => (a2 w0)) graph z0
  have v4 := fun z0 : M => p2090 (M := M) (a1 z0)
  have v5 := fun z0 : M => b3 (e8 z0) (e5 z0) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => p117 (e5 z0) (e6 z0) (v2 z0) (v5 z0)
  have v7 := fun z0 : M => b3 (e6 z0) (e9 z0) (v0 z0) (v6 z0)
  exact v7
-- Actual MMB 2256 elrlam

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2282 (from ProofSources/ModelReplay2282.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2257 rlameq2a
theorem p2267 (e : Nat → M) (a1 : M → M) (a2 : M → M) (graph2 : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a2 (v 0)))  : (∀ z0 : M, (t17 (M := M) (t76 (M := M) (t120 (t135 (M := M) (a1 z0) (fun x3_0 : M => (a2 x3_0))))) (t120 (a1 z0)))) := by
  let e0 (u0 : M) : M := (t135 (M := M) (a1 u0) (fun x0_0 : M => (a2 x0_0)))
  let e1 (u0 : M) : (M → Prop) := (t120 (e0 u0))
  let e2 (u0 : M) : (M → Prop) := (t76 (M := M) (e1 u0))
  let e4 (u0 : M) : (M → Prop) := (t120 (a1 u0))
  let e5 (u0 : M) : (M → Prop) := (t81 (M := M) ((show (M → Prop) from (t82 (M := M) (fun x0_0 : M => (a2 x0_0))))) (e4 u0))
  let e6 (u0 : M) : (M → Prop) := (t76 (M := M) (e5 u0))
  let e7 (u0 : M) : Prop := (t17 (M := M) (e1 u0) (e5 u0))
  let e8 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (e6 u0))
  let e9 (u0 : M) : Prop := (t17 (M := M) (e6 u0) (e4 u0))
  let e10 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (e4 u0))
  let e11 (u0 : M) : Prop := (t0 (e9 u0) (e10 u0))
  have v0 := fun z0 : M => p557 (M := M) (e2 z0) (e6 z0) (e4 z0)
  have v1 := fun z0 : M => p1377 (M := M) (e1 z0) (e5 z0)
  have v2 := fun z0 : M => p2255 (M := M) e (fun w0 : M => (a1 w0)) (fun w0 : M => (a2 w0)) graph2 z0
  have v3 := fun z0 : M => b3 (e7 z0) (e8 z0) (v1 z0) (v2 z0)
  have v4 := fun z0 : M => b3 (e8 z0) (e11 z0) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => p1457 (M := M) (fun w0 : M => (e4 w0)) (fun w0 : M => (a2 w0)) z0
  have v6 := fun z0 : M => b3 (e9 z0) (e10 z0) (v4 z0) (v5 z0)
  exact v6
-- Actual MMB 2268 rnrlam
end ZF209.MM0ModelReplay
end


