-- Prove2me | Definitions.hex_c7.hex_e4.Def_ZF209Chunk11_g2u
-- name    : ZF209Chunk11_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:25:12.825081+00:00
-- url     : https://prove2.me/theorems/c7e4db6d-6e7e-5143-8dca-ca7431177885
-- title:
--   ZF209Chunk11_g2u
-- statement:
--   ZF209Chunk11_g2u is a chunk in the ZF209 development, following the published ZF209Chunk10b_g2u chunk. It continues the model replay argument, importing only that published predecessor chunk.

module

public import Definitions.hex_a1.hex_06.Def_ZF209Chunk10b_g2u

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
/-! unit: ModelReplay742 (from ProofSources/ModelReplay742.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 742 indd
theorem p742 (e : Nat → M) (a0 : Prop) (a3 : M → M) (a4 : M → Prop) (a5 : M → Prop) (a6 : M → Prop) (a7 : M → Prop) (a8 : M → Prop) (c0 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun _ => a0)) (c4 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a4 (v 0))) (h0 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (a3 z1)) (t3 (a4 z0) (a6 z1)))))) (h1 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (t28)) (t3 (a4 z0) (a5 z1)))))) (h2 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 z1) (t3 (a4 z0) (a7 z1)))))) (h3 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (t29 z1)) (t3 (a4 z0) (a8 z1)))))) (h4 : (∀ z0 : M, (t0 (a0) (a5 z0)))) (h5 : (∀ z0 : M, (t0 (t2 (a0) (a7 z0)) (a8 z0)))) : (∀ z0 : M, (t0 (a0) (a6 z0))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 u0 (a3 u1))
  let e2 (u0 : M) : Prop := (t10 u0 ((show M from (t28))))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e4 (u0 : M) : M := (t29 u0)
  let e5 (u0 : M) (u1 : M) : Prop := (t10 u0 (e4 u1))
  let e6 (u0 : M) : Prop := (t0 (a0) (a4 u0))
  let e7 (u0 : M) : Prop := (t0 (a0) (a5 u0))
  let e8 (u0 : M) : Prop := (t0 (a0) (a6 u0))
  let e9 (u0 : M) : Prop := (t0 (a0) (a7 u0))
  let e10 (u0 : M) : Prop := (t0 (a0) (a8 u0))
  have v0 := fun z0 : M => fun z1 : M => p192 (e0 z0 z1) (a0) (a4 z0) (a6 z1) (h0 z0 z1)
  have v1 := fun z0 : M => fun z1 : M => p192 (e2 z0) (a0) (a4 z0) (a5 z1) (h1 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => p192 (e3 z0 z1) (a0) (a4 z0) (a7 z1) (h2 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p192 (e5 z0 z1) (a0) (a4 z0) (a8 z1) (h3 z0 z1)
  have v4 := fun z0 : M => p84 (a0) (a7 z0) (a8 z0) (h5 z0)
  have v5 := fun z0 : M => p5 (a0) (a7 z0) (a8 z0) (v4 z0)
  have v6 := fun z0 : M => p741 e (fun w1 : M => (a3 w1)) (fun w0 : M => (e6 w0)) (fun w1 : M => (e7 w1)) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) (fun w1 : M => (e10 w1)) (c0.imp c4) ((fun w0 : M => (fun w1 : M => v0 w0 w1))) ((fun w0 : M => (fun w1 : M => v1 w0 w1))) ((fun w0 : M => (fun w1 : M => v2 w0 w1))) ((fun w0 : M => (fun w1 : M => v3 w0 w1))) ((fun w1 : M => h4 w1)) ((fun w1 : M => v5 w1)) z0
  exact v6

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay808 (from ProofSources/ModelReplay808.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def t40 := ZF209.MM0ModelPeano.the (M := M)
def t44 := (fun x y : M => x+y)
def t45 := (fun x y : M => x*y)
noncomputable def t43 (a0 : M) (a2 : M → M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t14 (M := M) (a0) (fun x2_1 : M => (t10 (M := M) x1_0 (a2 x2_1)))))))
noncomputable def t46 (a0 : M) (a1 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t10 (M := M) (t44 (M := M) (a1) x1_0) (a0)))))
noncomputable def t47 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t10 (M := M) (t44 (M := M) (a0) x0_0) (a1))))
noncomputable def t48 (a0 : M) (a1 : M)  : Prop := (t47 (M := M) (t29 (M := M) (a0)) (a1))
noncomputable def t49 (a0 : (M → Prop))  : Prop := (t9 (M := M) (fun x0_0 : M => (t8 (M := M) (fun x1_0 : M => (t0 (t16 (M := M) x1_0 (a0)) (t48 (M := M) x1_0 x0_0))))))
noncomputable def t50 (a0 : Prop) (a1 : M) (a2 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t5 (a0) (t10 (M := M) x1_0 (a1)) (t10 (M := M) x1_0 (a2))))))
noncomputable def t51 (a0 : M)  : Prop := (t13 (M := M) (a0) (t28 (M := M)))
noncomputable def t52 (a0 : M)  : Prop := (t48 (M := M) (a0) (t31 (M := M)))
noncomputable def t53 (a0 : Prop)  : M := (t50 (M := M) (a0) (t30 (M := M)) (t28 (M := M)))
noncomputable def t54 (a0 : M) (a1 : M)  : M := (t50 (M := M) (t48 (M := M) (a0) (a1)) (a0) (a1))
noncomputable def t55 (a0 : M) (a1 : M)  : M := (t50 (M := M) (t48 (M := M) (a0) (a1)) (a1) (a0))
noncomputable def t56 (a0 : M) (a1 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t48 (M := M) x2_0 (a1)) (t10 (M := M) (t44 (M := M) (t45 (M := M) (a1) x1_0) x2_0) (a0))))))))
noncomputable def t57 (a0 : M) (a1 : M)  : M := (t46 (M := M) (a0) (t45 (M := M) (a1) (t56 (M := M) (a0) (a1))))
noncomputable def t58 (a0 : M) (a1 : M)  : Prop := (t9 (M := M) (fun x0_0 : M => (t10 (M := M) (t45 (M := M) x0_0 (a0)) (a1))))
noncomputable def t59 (a0 : M) (a1 : M) (a2 : M)  : Prop := (t10 (M := M) (t57 (M := M) (a1) (a0)) (t57 (M := M) (a2) (a0)))
noncomputable def t60 (a0 : M)  : M := (t44 (M := M) (a0) (a0))
noncomputable def t61 (a0 : M)  : M := (t29 (M := M) (t60 (M := M) (a0)))
noncomputable def t62 (a0 : M)  : Prop := (t10 (M := M) (t57 (M := M) (a0) (t31 (M := M))) (t30 (M := M)))
noncomputable def t63 (a0 : M) (a1 : M)  : M := (t44 (M := M) (t56 (M := M) (t45 (M := M) (t44 (M := M) (a0) (a1)) (t29 (M := M) (t44 (M := M) (a0) (a1)))) (t31 (M := M))) (a1))
noncomputable def t64 (a0 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t10 (M := M) (a0) (t63 (M := M) x1_0 x2_0)))))))
noncomputable def t65 (a0 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t10 (M := M) (a0) (t63 (M := M) x2_0 x1_0)))))))
noncomputable def t68 (a0 : M)  : M := (t64 (M := M) (t65 (M := M) (a0)))
noncomputable def t69 (a0 : M)  : M := (t65 (M := M) (t65 (M := M) (a0)))
noncomputable def t72 (a0 : (M → Prop))  : Prop := (t8 (M := M) (fun x0_0 : M => (t8 (M := M) (fun x1_0 : M => (t8 (M := M) (fun x2_0 : M => (t0 (t16 (M := M) (t63 (M := M) x0_0 x1_0) (a0)) (t0 (t16 (M := M) (t63 (M := M) x0_0 x2_0) (a0)) (t10 (M := M) x1_0 x2_0)))))))))
noncomputable def t73 (a1 : M → (M → Prop))  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t16 (M := M) (t65 (M := M) x0_0) (t25 (M := M) (t64 (M := M) x0_0) (fun x2_1 : M => (a1 x2_1))))))
noncomputable def t74 (a1 : (M → Prop)) (a2 : M → (M → Prop))  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t2 (t16 (M := M) (t64 (M := M) x0_0) (a1)) (t16 (M := M) (t65 (M := M) x0_0) (t25 (M := M) (t64 (M := M) x0_0) (fun x3_1 : M => (a2 x3_1)))))))
noncomputable def t75 (a0 : (M → Prop)) (a1 : (M → Prop))  : (M → Prop) := (t74 (M := M) (a0) (fun x0_0 : M => (a1)))
noncomputable def t76 (a0 : (M → Prop))  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t16 (M := M) (t63 (M := M) x0_0 x1_0) (a0))))))
noncomputable def t81 (a0 : (M → Prop)) (a1 : (M → Prop))  : (M → Prop) := (t19 (M := M) (a0) (t75 (M := M) (a1) (t22 (M := M))))
noncomputable def t82 (a1 : M → M)  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t9 (M := M) (fun x1_0 : M => (t10 (M := M) x0_0 (t63 (M := M) x1_0 (a1 x1_0)))))))
noncomputable def t83 (a0 : (M → Prop)) (a1 : M)  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t16 (M := M) (t63 (M := M) (a1) x0_0) (a0))))
noncomputable def t84 (a0 : (M → Prop)) (a1 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t16 (M := M) (t63 (M := M) (a1) x1_0) (a0)))))
noncomputable def t89 (a1 : M → (M → Prop))  : (M → Prop) := (t73 (M := M) (fun x0_0 : M => (t15 (M := M) (fun x1_0 : M => (t16 (M := M) (t63 (M := M) (t65 (M := M) x0_0) x1_0) (t25 (M := M) (t64 (M := M) x0_0) (fun x3_1 : M => (a1 x3_1))))))))
noncomputable def t90 (a0 : (M → Prop))  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t2 (t16 (M := M) x1_0 (a0)) (t8 (M := M) (fun x3_0 : M => (t0 (t16 (M := M) x3_0 (a0)) (t47 (M := M) x1_0 x3_0))))))))
noncomputable def t105 (a0 : M) (a1 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t8 (M := M) (fun x2_0 : M => (t3 (t58 (M := M) x2_0 x1_0) (t2 (t58 (M := M) x2_0 (a0)) (t58 (M := M) x2_0 (a1)))))))))
noncomputable def t106 (a0 : M) (a1 : M)  : M := (t90 (M := M) (t15 (M := M) (fun x1_0 : M => (t2 (t48 (M := M) (t28 (M := M)) x1_0) (t9 (M := M) (fun x3_0 : M => (t9 (M := M) (fun x4_0 : M => (t10 (M := M) (t45 (M := M) x3_0 (a0)) (t44 (M := M) (t45 (M := M) x4_0 (a1)) x1_0))))))))))
noncomputable def t107 (a0 : M) (a1 : M)  : Prop := (t10 (M := M) (t105 (M := M) (a0) (a1)) (t30 (M := M)))
noncomputable def t109 (a0 : M)  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (t2 (t2 (t2 (t48 (M := M) (t28 (M := M)) (t64 (M := M) (a0))) (t48 (M := M) (t28 (M := M)) (t65 (M := M) (a0)))) (t8 (M := M) (fun x3_0 : M => (t0 (t2 (t48 (M := M) (t28 (M := M)) x3_0) (t47 (M := M) x3_0 x0_0)) (t58 (M := M) x3_0 (t64 (M := M) (a0))))))) (t58 (M := M) (t29 (M := M) (t45 (M := M) (t64 (M := M) (a0)) (t29 (M := M) x0_0))) (t65 (M := M) (a0))))))
noncomputable def t110 (a0 : M) (a1 : (M → Prop)) (a2 : M)  : M := (t40 (M := M) (t15 (M := M) (fun x1_0 : M => (t9 (M := M) (fun x2_0 : M => (t2 (t2 (t10 (M := M) (t84 (M := M) (t109 (M := M) x2_0) (t28 (M := M))) (a0)) (t10 (M := M) (t84 (M := M) (t109 (M := M) x2_0) (a2)) x1_0)) (t8 (M := M) (fun x4_0 : M => (t0 (t48 (M := M) x4_0 (a2)) (t10 (M := M) (t84 (M := M) (t109 (M := M) x2_0) (t29 (M := M) x4_0)) (t84 (M := M) (a1) (t84 (M := M) (t109 (M := M) x2_0) x4_0))))))))))))
noncomputable def t111 (a0 : M) (a1 : (M → Prop)) (a2 : M)  : M := (t110 (M := M) (t63 (M := M) (t28 (M := M)) (a0)) (t82 (M := M) (fun x1_0 : M => (t63 (M := M) (t29 (M := M) (t64 (M := M) x1_0)) (t84 (M := M) (a1) x1_0)))) (a2))
noncomputable def t112 (a0 : M) (a1 : (M → Prop)) (a2 : M)  : M := (t65 (M := M) (t111 (M := M) (a0) (a1) (a2)))
noncomputable def t117 (a0 : M) (a1 : M)  : M := (t110 (M := M) (t30 (M := M)) (t82 (M := M) (fun x1_0 : M => (t45 (M := M) (a0) x1_0))) (a1))
noncomputable def t118 (a0 : M) (a1 : M)  : M := (t45 (M := M) (a0) (t117 (M := M) (t31 (M := M)) (a1)))
noncomputable def t119 (a0 : M) (a1 : M)  : M := (t56 (M := M) (a0) (t117 (M := M) (t31 (M := M)) (a1)))
theorem b746 (a1 : (M → Prop)) (a2 : M)  : (t0 (t17 (M := M) (a1) (t15 (M := M) (fun x2_0 : M => (t10 (M := M) x2_0 (a2))))) (t10 (M := M) (t40 (M := M) (a1)) (a2))) := ZF209.MM0ModelPeano.«theid» a1 a2 
theorem b747 (a2 : (M → Prop))  : (t0 (t1 (t9 (M := M) (fun x2_0 : M => (t17 (M := M) (a2) (t15 (M := M) (fun x4_0 : M => (t10 (M := M) x4_0 x2_0))))))) (t10 (M := M) (t40 (M := M) (a2)) (t28 (M := M)))) := ZF209.MM0ModelPeano.«the0» a2 
theorem b790 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t0 (t10 (M := M) (a2) (a3)) (t10 (M := M) (t44 (M := M) (a0) (a2)) (t44 (M := M) (a1) (a3))))) := ZF209.MM0ModelPeano.«addeq» a0 a1 a2 a3 
theorem b791 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t0 (t10 (M := M) (a2) (a3)) (t10 (M := M) (t45 (M := M) (a0) (a2)) (t45 (M := M) (a1) (a3))))) := ZF209.MM0ModelPeano.«muleq» a0 a1 a2 a3 
theorem b792 (a0 : M)  : (t10 (M := M) (t44 (M := M) (a0) (t28 (M := M))) (a0)) := ZF209.MM0ModelPeano.«add0» a0 
theorem b793 (a0 : M) (a1 : M)  : (t10 (M := M) (t44 (M := M) (a0) (t29 (M := M) (a1))) (t29 (M := M) (t44 (M := M) (a0) (a1)))) := ZF209.MM0ModelPeano.«addS» a0 a1 
theorem b794 (a0 : M)  : (t10 (M := M) (t45 (M := M) (a0) (t28 (M := M))) (t28 (M := M))) := ZF209.MM0ModelPeano.«mul0» a0 
theorem b795 (a0 : M) (a1 : M)  : (t10 (M := M) (t45 (M := M) (a0) (t29 (M := M) (a1))) (t44 (M := M) (t45 (M := M) (a0) (a1)) (a0))) := ZF209.MM0ModelPeano.«mulS» a0 a1 
-- Actual MMB 743 sucne0
theorem p743 (a0 : M) (a1 : M)  : (t0 (t10 (M := M) (a0) (t29 (M := M) (a1))) (t13 (M := M) (a0) (t28 (M := M)))) := by
  let e0  : M := (t29 (M := M) (a1))
  let e1  : M := (t28 (M := M))
  have v0 := b734 (M := M) (a1)
  have v1 := p512 (M := M) (a0) (e0) (e1)
  have v2 := p122 ((show Prop from (t10 (M := M) (a0) (e0)))) ((show Prop from (t13 (M := M) (e0) (e1)))) ((show Prop from (t13 (M := M) (a0) (e1)))) (v0) (v1)
  exact v2
-- Actual MMB 744 exsuc
theorem p744 (a1 : M)  : (t3 (t13 (M := M) (a1) (t28 (M := M))) (t9 (M := M) (fun x1_0 : M => (t10 (M := M) (a1) (t29 (M := M) x1_0))))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e3  : Prop := (t10 (M := M) (a1) (e0))
  let e4 (u0 : M) : Prop := (t13 (M := M) u0 (e0))
  let e5  : Prop := (t13 (M := M) (a1) (e0))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e5))
  let e7 (u0 : M) : Prop := (t0 (e1 u0) (e6 u0))
  let e8 (u0 : M) : M := (t29 (M := M) u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e10 (u0 : M) : Prop := (t10 (M := M) (a1) (e8 u0))
  let e11 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e9 u0 x0_0)))
  let e12  : Prop := (t9 (M := M) (fun x0_0 : M => (e10 x0_0)))
  let e13  : Prop := (t10 (M := M) (e0) (e0))
  let e14  : Prop := (t1 (e13))
  let e15 (u0 : M) : Prop := (t3 (e4 u0) (e14))
  let e16 (u0 : M) : Prop := (t0 (e2 u0) (e15 u0))
  let e17 (u0 : M) : Prop := (t10 (M := M) (e0) (e8 u0))
  let e18  : Prop := (t9 (M := M) (fun x0_0 : M => (e17 x0_0)))
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e20 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e21 (u0 : M) : Prop := (t1 (e20 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0) (e21 u1))
  let e23 (u0 : M) (u1 : M) : Prop := (t0 (e19 u0 u1) (e22 u0 u1))
  let e24 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e8 u1))
  let e25 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e24 u0 x0_0)))
  let e26 (u0 : M) : M := (t29 (M := M) u0)
  let e27 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e26 u1))
  let e28 (u0 : M) : Prop := (t10 (M := M) (e26 u0) (e0))
  let e29 (u0 : M) : Prop := (t1 (e28 u0))
  let e30 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0) (e29 u1))
  let e31 (u0 : M) (u1 : M) : Prop := (t0 (e27 u0 u1) (e30 u0 u1))
  let e32 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e26 u0) (e8 u1))
  let e33 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e32 u0 x0_0)))
  let e34  : Prop := (t0 (e14) (e18))
  let e35 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e36 (u0 : M) : Prop := (t10 (M := M) (e26 u0) (e26 u0))
  let e37 (u0 : M) : Prop := (t0 (e21 u0) (e25 u0))
  let e38 (u0 : M) : Prop := (t0 (e29 u0) (e33 u0))
  let e39 (u0 : M) : Prop := (t0 (e4 u0) (e11 u0))
  let e40  : Prop := (t0 (e5) (e12))
  have v0 := fun z0 : M => p346 (M := M) z0 (a1) (e0)
  have v1 := fun z0 : M => p187 (e1 z0) (e2 z0) (e3) (v0 z0)
  have v2 : (∀ z0 : M, (e7 z0)) := (show (∀ z0 : M, (e7 z0)) from v1)
  have v3 := fun z0 : M => fun z1 : M => p346 (M := M) z0 (a1) (e8 z1)
  have v4 := fun z0 : M => p379 (M := M) (e1 z0) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e10 w1)) ((fun w1 : M => v3 z0 w1))
  have v5 := fun z0 : M => p188 (e1 z0) (e4 z0) (e5) (e11 z0) (e12) (v2 z0) (v4 z0)
  have v6 := fun z0 : M => p346 (M := M) z0 (e0) (e0)
  have v7 := fun z0 : M => p187 (e2 z0) (e2 z0) (e13) (v6 z0)
  have v8 : (∀ z0 : M, (e16 z0)) := (show (∀ z0 : M, (e16 z0)) from v7)
  have v9 := fun z0 : M => fun z1 : M => p346 (M := M) z0 (e0) (e8 z1)
  have v10 := fun z0 : M => p379 (M := M) (e2 z0) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e17 w1)) ((fun w1 : M => v9 z0 w1))
  have v11 := fun z0 : M => p188 (e2 z0) (e4 z0) (e14) (e11 z0) (e18) (v8 z0) (v10 z0)
  have v12 := fun z0 : M => fun z1 : M => p346 (M := M) z0 z1 (e0)
  have v13 := fun z0 : M => fun z1 : M => p187 (e19 z0 z1) (e2 z0) (e20 z1) (v12 z0 z1)
  have v14 : (∀ z0 : M, (∀ z1 : M, (e23 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e23 z0 z1))) from v13)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p346 (M := M) z0 z1 (e8 z2)
  have v16 := fun z0 : M => fun z1 : M => p379 (M := M) (e19 z0 z1) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e24 z1 w1)) ((fun w1 : M => v15 z0 z1 w1))
  have v17 := fun z0 : M => fun z1 : M => p188 (e19 z0 z1) (e4 z0) (e21 z1) (e11 z0) (e25 z1) (v14 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p346 (M := M) z0 (e26 z1) (e0)
  have v19 := fun z0 : M => fun z1 : M => p187 (e27 z0 z1) (e2 z0) (e28 z1) (v18 z0 z1)
  have v20 : (∀ z0 : M, (∀ z1 : M, (e31 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e31 z0 z1))) from v19)
  have v21 := fun z0 : M => fun z1 : M => fun z2 : M => p346 (M := M) z0 (e26 z1) (e8 z2)
  have v22 := fun z0 : M => fun z1 : M => p379 (M := M) (e27 z0 z1) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e32 z1 w1)) ((fun w1 : M => v21 z0 z1 w1))
  have v23 := fun z0 : M => fun z1 : M => p188 (e27 z0 z1) (e4 z0) (e29 z1) (e11 z0) (e33 z1) (v20 z0 z1) (v22 z0 z1)
  have v24 := p27 (e13) (e18)
  have v25 := p340 (M := M) (e0)
  have v26 := b3 (e13) (e34) (v24) (v25)
  have v27 := fun z0 : M => fun z1 : M => p739 (M := M) z1 z0
  have v28 := fun z0 : M => fun z1 : M => p349 (M := M) (e35 z0 z1) (e26 z0) (e8 z1) (e26 z0) (v27 z0 z1)
  have v29 := fun z0 : M => p445 (M := M) z0 (fun w0 : M => (e32 z0 w0)) (e36 z0) ((fun w0 : M => v28 z0 w0))
  have v30 := fun z0 : M => p340 (M := M) (e26 z0)
  have v31 := fun z0 : M => b3 (e36 z0) (e33 z0) (v29 z0) (v30 z0)
  have v32 := fun z0 : M => p4 (e29 z0) (e33 z0) (v31 z0)
  have v33 := fun z0 : M => p4 (e37 z0) (e38 z0) (v32 z0)
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => (0:M)) 1 (fun v => e39 (v 0)) := {
    formula := (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))
    correct := by
      intro v
      classical
      simp [e39,e4,e11,e9,e8,e0,t0,t1,t8,t9,t10,t13,t28,t29]
  }
  have v34 := p741 (M := M) (fun _ : Nat => (0:M)) (fun w1 : M => (a1)) (fun w0 : M => (e39 w0)) (fun w1 : M => (e34)) (fun w1 : M => (e40)) (fun w1 : M => (e37 w1)) (fun w1 : M => (e38 w1)) certificate ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v11 w0))) ((fun w0 : M => (fun w1 : M => v17 w0 w1))) ((fun w0 : M => (fun w1 : M => v23 w0 w1))) ((fun w1 : M => v26)) ((fun w1 : M => v33 w1)) 0
  have v35 := fun z0 : M => p743 (M := M) (a1) z0
  have v36 := p339 (M := M) (fun w0 : M => (e10 w0)) (e5) ((fun w0 : M => v35 w0))
  have v37 := p112 (e5) (e12) (v34) (v36)
  exact v37
-- Actual MMB 745 eqsucext
theorem p748 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t40 (M := M) (a1)) (t40 (M := M) (a2)))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e1 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e0 x0_0 u0)))
  let e2 (u0 : M) : Prop := (t17 (M := M) (a1) (e1 u0))
  let e3  : M := (t40 (M := M) (a1))
  let e4 (u0 : M) : Prop := (t10 (M := M) (e3) u0)
  let e6 (u0 : M) : Prop := (t17 (M := M) (a2) (e1 u0))
  let e7 (u0 : M) : Prop := (t0 (e2 u0) (e6 u0))
  let e8 (u0 : M) : Prop := (t2 (a0) (e2 u0))
  let e9  : M := (t40 (M := M) (a2))
  let e10 (u0 : M) : Prop := (t10 (M := M) (e9) u0)
  let e11  : Prop := (t10 (M := M) (e3) (e9))
  let e12  : Prop := (t9 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e13  : Prop := (t1 (e12))
  let e14  : M := (t28 (M := M))
  let e16  : Prop := (t9 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e17  : Prop := (t1 (e16))
  let e18  : Prop := (t2 (a0) (e13))
  have v0 := fun z0 : M => b746 (M := M) (a1) z0
  have v1 := fun z0 : M => p63 (a0) (e2 z0) (e4 z0) (v0 z0)
  have v2 := fun z0 : M => b746 (M := M) (a2) z0
  have v3 := fun z0 : M => p559 (M := M) (a2) (a1) (e1 z0)
  have v4 := fun z0 : M => p10 (a0) ((show Prop from (t17 (M := M) (a1) (a2)))) (e7 z0) (v3 z0) (h0)
  have v5 := fun z0 : M => p83 (a0) (e2 z0) (e6 z0) (v4 z0)
  have v6 := fun z0 : M => p10 (e8 z0) (e6 z0) (e10 z0) (v2 z0) (v5 z0)
  have v7 := fun z0 : M => p359 (M := M) (e8 z0) (e3) z0 (e9) (v1 z0) (v6 z0)
  have v8 := p425 (M := M) (a0) (fun w0 : M => (e2 w0)) (e11) ((fun w0 : M => v7 w0))
  have v9 := b747 (M := M) (a1)
  have v10 := p63 (a0) (e13) ((show Prop from (t10 (M := M) (e3) (e14)))) (v9)
  have v11 := b747 (M := M) (a2)
  have v12 := fun z0 : M => p579 (M := M) (a0) (a1) (a2) (e1 z0) (h0)
  have v13 := p379 (M := M) (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e6 w1)) ((fun w1 : M => v12 w1))
  have v14 := p187 (a0) (e12) (e16) (v13)
  have v15 := p175 (a0) (e13) (e17) (v14)
  have v16 := p10 (e18) (e17) ((show Prop from (t10 (M := M) (e9) (e14)))) (v11) (v15)
  have v17 := p359 (M := M) (e18) (e3) (e14) (e9) (v10) (v16)
  have v18 := p84 (a0) (e13) (e11) (v17)
  have v19 := p43 (a0) (e12) (e11) (v8) (v18)
  exact v19
-- Actual MMB 749 theeq
theorem p749 (a0 : (M → Prop)) (a1 : (M → Prop))  : (t0 (t17 (M := M) (a0) (a1)) (t10 (M := M) (t40 (M := M) (a0)) (t40 (M := M) (a1)))) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p748 (M := M) (e0) (a0) (a1) (v0)
  exact v1
-- Actual MMB 750 eqthed
theorem p750 (a0 : (M → Prop)) (a1 : Prop) (a2 : M) (h0 : (∀ z0 : M, (t0 (a1) (t3 (t16 (M := M) z0 (a0)) (t10 (M := M) z0 (a2)))))) : (t0 (a1) (t10 (M := M) (t40 (M := M) (a0)) (a2))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e3  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (e3))
  have v0 := b746 (M := M) (a0) (a2)
  have v1 := fun z0 : M => fun z1 : M => p346 (M := M) z0 z1 (a2)
  have v2 := fun z0 : M => p593 (M := M) z0 (fun w0 : M => (e0 w0)) (e1 z0) ((fun w0 : M => v1 w0 z0))
  have v3 := fun z0 : M => p160 (a1) (e2 z0) (e1 z0) (e4 z0) (v2 z0) (h0 z0)
  have v4 := p587 (M := M) (a0) (e3) (a1) ((fun w3 : M => v3 w3))
  have v5 := p10 (a1) ((show Prop from (t17 (M := M) (a0) (e3)))) ((show Prop from (t10 (M := M) ((show M from (t40 (M := M) (a0)))) (a2)))) (v0) (v4)
  exact v5
-- Actual MMB 751 eqtheabd
theorem p751 (a0 : Prop) (a1 : M) (a3 : M → Prop) (h0 : (∀ z0 : M, (t0 (a0) (t3 (a3 z0) (t10 (M := M) z0 (a1)))))) : (t0 (a0) (t10 (M := M) (t40 (M := M) (t15 (M := M) (fun x3_0 : M => (a3 x3_0)))) (a1))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t3 (a3 u0) (e0 u0))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e4 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e5 (u0 : M) : Prop := (t3 (e3 u0) (e2 u0))
  let e7  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (e7))
  have v0 := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a3 w1))
  have v1 := p338 (M := M) (a0) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v2 := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a3 w0))
  have v3 := fun z0 : M => p405 (M := M) (e2 z0)
  have v4 := fun z0 : M => p415 (M := M) (fun w0 : M => (e3 z0)) (fun w0 : M => (e2 z0)) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a3 w0)) z1
  have v6 := fun z0 : M => fun z1 : M => p346 (M := M) z1 z0 (a1)
  have v7 := fun z0 : M => fun z1 : M => p233 (e4 z0 z1) (a3 z1) (e3 z0) (e0 z1) (e2 z0) (v5 z0 z1) (v6 z0 z1)
  have v8 := fun z0 : M => p429 (M := M) z0 (fun w0 : M => (e1 w0)) (fun w0 : M => (e5 z0)) (v4 z0) ((fun w0 : M => v7 z0 w0)) 0
  have v9 := fun z0 : M => p11 (a0) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) (e5 z0) (v1) (v8 z0)
  have v10 := fun z0 : M => p157 (a0) (e8 z0) (e3 z0) (e2 z0) (v0 z0) (v9 z0)
  have v11 := p750 (M := M) (e7) (a0) (a1) ((fun w3 : M => v10 w3))
  exact v11
-- Actual MMB 752 eqthe0d
theorem p752 (a0 : (M → Prop)) (a1 : Prop) (h0 : (∀ z0 : M, (t0 (a1) (t0 (t16 (M := M) z0 (a0)) (t10 (M := M) z0 (t28 (M := M))))))) : (t0 (a1) (t10 (M := M) (t40 (M := M) (a0)) (t28 (M := M)))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e2 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0 u0)))
  let e3 (u0 : M) : Prop := (t17 (M := M) (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e5 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 u0)
  let e7 (u0 : M) : Prop := (t16 (M := M) u0 (e2 u0))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e9 (u0 : M) : Prop := (t3 (e8 u0) (e7 u0))
  let e10 (u0 : M) : Prop := (t2 (a1) (e3 u0))
  let e11 (u0 : M) : Prop := (t0 (e8 u0) (e4 u0))
  let e12  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e13 (u0 : M) : Prop := (t17 (M := M) (e2 u0) (e12))
  let e16  : Prop := (t10 (M := M) ((show M from (t40 (M := M) (a0)))) (e0))
  let e17  : Prop := (t9 (M := M) (fun x0_0 : M => (e3 x0_0)))
  have v0 := b746 (M := M) (a0) (e0)
  have v1 := fun z0 : M => p54 (a1) (e3 z0)
  have v2 := fun z0 : M => fun z1 : M => p347 (M := M) z0 z1 (e0)
  have v3 := fun z0 : M => p584 (M := M) (e4 z0) (fun w1 : M => (e1 w1 z0)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v2 w1 z0))
  have v4 := fun z0 : M => fun z1 : M => p346 (M := M) z0 z1 z1
  have v5 := fun z0 : M => p593 (M := M) z0 (fun w0 : M => (e1 w0 z0)) (e6 z0) ((fun w0 : M => v4 w0 z0))
  have v6 := fun z0 : M => p340 (M := M) z0
  have v7 := fun z0 : M => p118 (e6 z0) (e7 z0) (v5 z0) (v6 z0)
  have v8 := fun z0 : M => p573 (M := M) (a0) (e2 z0) z0
  have v9 := fun z0 : M => p63 (a1) (e3 z0) (e9 z0) (v8 z0)
  have v10 := fun z0 : M => p122 (e10 z0) (e7 z0) (e8 z0) (v7 z0) (v9 z0)
  have v11 := fun z0 : M => p62 (a1) (e3 z0) (e11 z0) (h0 z0)
  have v12 := fun z0 : M => p6 (e10 z0) (e8 z0) (e4 z0) (v10 z0) (v11 z0)
  have v13 := fun z0 : M => p10 (e10 z0) (e4 z0) (e13 z0) (v3 z0) (v12 z0)
  have v14 := fun z0 : M => p564 (M := M) (a0) (e2 z0) (e12) (e10 z0) (v1 z0) (v13 z0)
  have v15 := fun z0 : M => p10 (e10 z0) ((show Prop from (t17 (M := M) (a0) (e12)))) (e16) (v0) (v14 z0)
  have v16 := p425 (M := M) (a1) (fun w0 : M => (e3 w0)) (e16) ((fun w0 : M => v15 w0))
  have v17 := b747 (M := M) (a0)
  have v18 := p4 (a1) ((show Prop from (t0 ((show Prop from (t1 (e17)))) (e16)))) (v17)
  have v19 := p43 (a1) (e17) (e16) (v16) (v18)
  exact v19
-- Actual MMB 753 eqthe0abd
theorem p753 (a0 : Prop) (a2 : M → Prop) (h0 : (∀ z0 : M, (t0 (a0) (t0 (a2 z0) (t10 (M := M) z0 (t28 (M := M))))))) : (t0 (a0) (t10 (M := M) (t40 (M := M) (t15 (M := M) (fun x3_0 : M => (a2 x3_0)))) (t28 (M := M)))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e2 (u0 : M) : Prop := (t0 (a2 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e4 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e6 (u0 : M) : Prop := (t0 (e4 u0) (e3 u0))
  let e8  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e9 (u0 : M) : Prop := (t16 (M := M) u0 (e8))
  have v0 := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a2 w1))
  have v1 := p338 (M := M) (a0) (fun w0 : M => (e2 w0)) ((fun w0 : M => h0 w0))
  have v2 := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a2 w0))
  have v3 := fun z0 : M => p405 (M := M) (e3 z0)
  have v4 := fun z0 : M => p412 (M := M) (fun w0 : M => (e4 z0)) (fun w0 : M => (e3 z0)) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v6 := fun z0 : M => fun z1 : M => p346 (M := M) z1 z0 (e0)
  have v7 := fun z0 : M => fun z1 : M => p188 (e5 z0 z1) (a2 z1) (e4 z0) (e1 z1) (e3 z0) (v5 z0 z1) (v6 z0 z1)
  have v8 := fun z0 : M => p429 (M := M) z0 (fun w0 : M => (e2 w0)) (fun w0 : M => (e6 z0)) (v4 z0) ((fun w0 : M => v7 z0 w0)) 0
  have v9 := fun z0 : M => p11 (a0) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) (e6 z0) (v1) (v8 z0)
  have v10 := fun z0 : M => p161 (a0) (e9 z0) (e4 z0) (e3 z0) (v0 z0) (v9 z0)
  have v11 := p752 (M := M) (e8) (a0) ((fun w2 : M => v10 w2))
  exact v11
-- Actual MMB 754 eqtheb
theorem p754 (a0 : (M → Prop)) (a1 : M)  : (t3 (t10 (M := M) (a1) (t40 (M := M) (a0))) (t4 (t17 (M := M) (a0) (t15 (M := M) (fun x3_0 : M => (t10 (M := M) x3_0 (a1))))) (t2 (t1 (t9 (M := M) (fun x4_0 : M => (t17 (M := M) (a0) (t15 (M := M) (fun x6_0 : M => (t10 (M := M) x6_0 x4_0))))))) (t10 (M := M) (a1) (t28 (M := M)))))) := by
  let e0  : M := (t40 (M := M) (a0))
  let e1  : Prop := (t10 (M := M) (a1) (e0))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4  : Prop := (t17 (M := M) (a0) (e3))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e6 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 x0_0 u0)))
  let e7 (u0 : M) : Prop := (t17 (M := M) (a0) (e6 u0))
  let e8  : Prop := (t9 (M := M) (fun x0_0 : M => (e7 x0_0)))
  let e9  : M := (t28 (M := M))
  let e10  : Prop := (t10 (M := M) (a1) (e9))
  let e11  : Prop := (t1 (e8))
  let e12  : Prop := (t2 (e11) (e10))
  let e13 (u0 : M) : Prop := (t10 (M := M) (a1) u0)
  let e14 (u0 : M) : Prop := (t10 (M := M) (e0) u0)
  let e15 (u0 : M) : Prop := (t2 (e1) (e7 u0))
  let e16 (u0 : M) : Prop := (t3 (e4) (e7 u0))
  let e17  : Prop := (t4 (e4) (e12))
  let e19  : Prop := (t2 (e1) (e11))
  have v0 := p405 (M := M) (e1)
  have v1 := p405 (M := M) (e4)
  have v2 := p416 (M := M) (fun w0 : M => (e7 w0))
  have v3 := p411 (M := M) (fun w0 : M => (e8)) (v2)
  have v4 := p405 (M := M) (e10)
  have v5 := p413 (M := M) (fun w0 : M => (e11)) (fun w0 : M => (e10)) (v3) (v4)
  have v6 := p414 (M := M) (fun w0 : M => (e4)) (fun w0 : M => (e12)) (v1) (v5)
  have v7 := fun z0 : M => fun z1 : M => p347 (M := M) z0 (a1) z1
  have v8 := fun z0 : M => p584 (M := M) (e13 z0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e5 w1 z0)) ((fun w1 : M => v7 w1 z0))
  have v9 := fun z0 : M => p581 (M := M) (e13 z0) (a0) (e3) (e6 z0) (v8 z0)
  have v10 := fun z0 : M => p53 (e1) (e7 z0)
  have v11 := fun z0 : M => b746 (M := M) (a0) z0
  have v12 := fun z0 : M => p63 (e1) (e7 z0) (e14 z0) (v11 z0)
  have v13 := fun z0 : M => p357 (M := M) (e15 z0) (a1) (e0) z0 (v10 z0) (v12 z0)
  have v14 := fun z0 : M => p10 (e15 z0) (e13 z0) (e16 z0) (v9 z0) (v13 z0)
  have v15 := fun z0 : M => p54 (e1) (e7 z0)
  have v16 := fun z0 : M => p120 (e15 z0) (e7 z0) (e4) (v14 z0) (v15 z0)
  have v17 := fun z0 : M => p254 (e15 z0) (e4) (e12) (v16 z0)
  have v18 := fun z0 : M => p84 (e1) (e7 z0) (e17) (v17 z0)
  have v19 := p421 (M := M) (fun w0 : M => (e1)) (fun w0 : M => (e7 w0)) (fun w0 : M => (e17)) (v0) (v6) ((fun w0 : M => v18 w0)) 0
  have v20 := p83 (e1) (e8) (e17) (v19)
  have v21 := p54 (e1) (e11)
  have v22 := p53 (e1) (e11)
  have v23 := b747 (M := M) (a0)
  have v24 := p63 (e1) (e11) ((show Prop from (t10 (M := M) (e0) (e9)))) (v23)
  have v25 := p357 (M := M) (e19) (a1) (e0) (e9) (v22) (v24)
  have v26 := p58 (e19) (e11) (e10) (v21) (v25)
  have v27 := p255 (e19) (e4) (e12) (v26)
  have v28 := p99 (e1) (e8) (e17) (v20) (v27)
  have v29 := p256 (e4) (e12) (e1)
  have v30 := b746 (M := M) (a0) (a1)
  have v31 := p356 (M := M) (e4) (e0) (a1) (v30)
  have v32 := ((v29) (v31))
  have v33 := p54 (e11) (e10)
  have v34 := p356 (M := M) (e11) (e0) (e9) (v23)
  have v35 := p62 (e11) (e10) ((show Prop from (t10 (M := M) (e9) (e0)))) (v34)
  have v36 := p357 (M := M) (e12) (a1) (e9) (e0) (v33) (v35)
  have v37 := ((v32) (v36))
  have v38 := p112 (e1) (e17) (v28) (v37)
  exact v38
-- Actual MMB 755 nfthe
theorem p755 (a1 : M → (M → Prop)) (h0 : (t23 (M := M) (fun x0_0 : M => (a1 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (t40 (M := M) (a1 x0_0)))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e1 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e3 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (a1 u1) (e3 u0))
  let e5 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e4 x0_0 u0)))
  let e7 (u0 : M) : Prop := (t10 (M := M) u0 ((show M from (t28 (M := M)))))
  let e8 (u0 : M) : Prop := (t1 (e5 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (a1 u1) (e1 u0))
  let e10 (u0 : M) (u1 : M) : Prop := (t2 (e8 u1) (e7 u0))
  let e11 (u0 : M) : M := (t40 (M := M) (a1 u0))
  let e12 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e11 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t4 (e9 u0 u1) (e10 u0 u1))
  have v0 := fun z0 : M => fun z1 : M => p754 (M := M) (a1 z1) z0
  have v1 := fun z0 : M => p673 (M := M) (e1 z0)
  have v2 := fun z0 : M => p686 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e1 z0)) (h0) (v1 z0)
  have v3 := fun z0 : M => p673 (M := M) (e3 z0)
  have v4 := fun z0 : M => p686 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e3 z0)) (h0) (v3 z0)
  have v5 := p417 (M := M) (fun w0 : M => (fun w1 : M => (e4 w1 w0))) ((fun w1 : M => v4 w1))
  have v6 := p411 (M := M) (fun w0 : M => (e5 w0)) (v5)
  have v7 := fun z0 : M => p405 (M := M) (e7 z0)
  have v8 := fun z0 : M => p413 (M := M) (fun w0 : M => (e8 w0)) (fun w0 : M => (e7 z0)) (v6) (v7 z0)
  have v9 := fun z0 : M => p414 (M := M) (fun w0 : M => (e9 z0 w0)) (fun w0 : M => (e10 z0 w0)) (v2 z0) (v8 z0)
  have v10 := fun z0 : M => p409 (M := M) (fun w0 : M => (e12 z0 w0)) (fun w0 : M => (e13 z0 w0)) ((fun w0 : M => v0 z0 w0)) (v9 z0)
  have v11 := p676 (M := M) (fun w0 : M => (e11 w0)) ((fun w1 : M => v10 w1))
  exact v11
-- Actual MMB 756 theoeqd
theorem p772 (a0 : Prop) (a2 : M → M) (a3 : M → M) (a4 : M → M) (a5 : M → M) (h0 : (∀ z0 : M, (t0 (a0) (t10 (M := M) (a2 z0) (a3 z0))))) (h1 : (∀ z0 : M, (t0 (a0) (t10 (M := M) (a4 z0) (a5 z0))))) : (∀ z0 : M, (t0 (a0) (t10 (M := M) (t43 (M := M) (a2 z0) (fun x2_1 : M => (a4 x2_1))) (t43 (M := M) (a3 z0) (fun x2_1 : M => (a5 x2_1)))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a4 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a5 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e3 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a3 u1) (fun x0_1 : M => (e1 u0 x0_1)))
  let e4 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e5 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e3 x0_0 u0)))
  let e6 (u0 : M) : M := (t43 (M := M) (a2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e7 (u0 : M) : M := (t43 (M := M) (a3 u0) (fun x0_1 : M => (a5 x0_1)))
  let e8 (u0 : M) : Prop := (t10 (M := M) (e6 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (a0) (e8 u0))
  have v0 := fun z0 : M => fun z1 : M => p349 (M := M) (a0) z0 (a4 z1) (a5 z1) (h1 z1)
  have v1 := fun z0 : M => fun z1 : M => p522 (M := M) (a0) (fun w1 : M => (a2 w1)) (fun w1 : M => (a3 w1)) (fun w1 : M => (e0 z0 w1)) (fun w1 : M => (e1 z0 w1)) ((fun w1 : M => h0 w1)) ((fun w1 : M => v0 z0 w1)) z1
  have v2 := fun z0 : M => p584 (M := M) (a0) (fun w1 : M => (e2 w1 z0)) (fun w1 : M => (e3 w1 z0)) ((fun w1 : M => v1 w1 z0))
  have v3 := fun z0 : M => p748 (M := M) (a0) (e4 z0) (e5 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e9 z0)) := (show (∀ z0 : M, (e9 z0)) from v3)
  exact v4
-- Actual MMB 773 sbnq
theorem p773 (a1 : M) (a2 : M → M)  : (∀ z0 : M, (t0 (t10 (M := M) z0 (a1)) (t10 (M := M) (a2 z0) (t43 (M := M) (a1) (fun x2_1 : M => (a2 x2_1)))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e3  : M := (t43 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e4 (u0 : M) : Prop := (t10 (M := M) (e3) (a2 u0))
  let e5 (u0 : M) : Prop := (t0 (e1 u0) (e4 u0))
  have v0 := fun z0 : M => fun z1 : M => p516 (M := M) (a1) (fun w0 : M => (e0 z0 w0)) z1
  have v1 := fun z0 : M => fun z1 : M => p144 (e1 z1) (e0 z0 z1) (e2 z0) (v0 z0 z1)
  have v2 := fun z0 : M => p751 (M := M) (e1 z0) (a2 z0) (fun w2 : M => (e2 w2)) ((fun w2 : M => v1 w2 z0))
  have v3 : (∀ z0 : M, (e5 z0)) := (show (∀ z0 : M, (e5 z0)) from v2)
  have v4 := fun z0 : M => p356 (M := M) (e1 z0) (e3) (a2 z0) (v3 z0)
  exact v4
-- Actual MMB 774 nfsbn1h
theorem p774 (a1 : M → M) (a2 : M → M) (h0 : (t24 (M := M) (fun x0_0 : M => (a1 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (t43 (M := M) (a1 x0_0) (fun x1_1 : M => (a2 x1_1))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a1 u1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e2 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0 u0)))
  let e3 (u0 : M) : M := (t43 (M := M) (a1 u0) (fun x0_1 : M => (a2 x0_1)))
  let e4  : Prop := (t24 (M := M) (fun x0_0 : M => (e3 x0_0)))
  have v0 := fun z0 : M => p681 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e0 z0 w0)) (h0)
  have v1 := p685 (M := M) (fun w0 : M => (fun w1 : M => (e1 w1 w0))) ((fun w1 : M => v0 w1))
  have v2 := p755 (M := M) (fun w0 : M => (e2 w0)) (v1)
  have v3 : (e4) := (show (e4) from v2)
  exact v3
-- Actual MMB 775 nfsbn1
theorem p775 (a1 : M) (a2 : M → M)  : (t24 (M := M) (fun x0_0 : M => (t43 (M := M) (a1) (fun x1_1 : M => (a2 x1_1))))) := by
  have v0 := p674 (M := M) (a1)
  have v1 := p774 (M := M) (fun w0 : M => (a1)) (fun w0 : M => (a2 w0)) (v0)
  exact v1
-- Actual MMB 776 nfsbnh
theorem p776 (a2 : M → M → M) (a3 : M → M → M) (h0 : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (a2 x0_0 z0))))) (h1 : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (a3 x0_0 z0))))) : (∀ z0 : M, (t24 (M := M) (fun x0_0 : M => (t43 (M := M) (a2 x0_0 z0) (fun x1_1 : M => (a3 x0_0 x1_1)))))) := by
  let e0 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (a3 u1 u2))
  let e1 (u0 : M) (u1 : M) (u2 : M) : Prop := (t14 (M := M) (a2 u1 u2) (fun x0_1 : M => (e0 u0 u1 x0_1)))
  let e2 (u0 : M) (u1 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0 u0 u1)))
  let e3 (u0 : M) (u1 : M) : M := (t43 (M := M) (a2 u0 u1) (fun x0_1 : M => (a3 u0 x0_1)))
  let e4 (u0 : M) : Prop := (t24 (M := M) (fun x0_0 : M => (e3 x0_0 u0)))
  have v0 := fun z0 : M => fun z1 : M => p680 (M := M) z0 (fun w1 : M => (a3 w1 z1)) (h1 z1)
  have v1 := fun z0 : M => fun z1 : M => p682 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0 w1))) (fun w0 : M => (fun w1 : M => (e0 z0 w0 w1))) ((fun w1 : M => h0 w1)) ((fun w1 : M => v0 z0 w1)) z1
  have v2 := fun z0 : M => p685 (M := M) (fun w0 : M => (fun w1 : M => (e1 w1 w0 z0))) ((fun w1 : M => v1 w1 z0))
  have v3 := fun z0 : M => p755 (M := M) (fun w0 : M => (e2 w0 z0)) (v2 z0)
  have v4 : (∀ z0 : M, (e4 z0)) := (show (∀ z0 : M, (e4 z0)) from v3)
  exact v4
-- Actual MMB 777 nfsbn
theorem p779 (a1 : M) (a2 : M → M) (a3 : M → M) (h0 : (t24 (M := M) (fun x0_0 : M => (a3 x0_0)))) : (∀ z0 : M, (t0 (t8 (M := M) (fun x1_0 : M => (t0 (t10 (M := M) x1_0 (a1)) (t10 (M := M) (a2 x1_0) (a3 x1_0))))) (t10 (M := M) (t43 (M := M) (a1) (fun x2_1 : M => (a2 x2_1))) (a3 z0)))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a3 u1))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t10 (M := M) (a2 u0) (a3 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e1 u0 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e3 u1) (e4 u0 u1))
  let e6 (u0 : M) : Prop := (t0 (e2 u0) (e3 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e2 u1) (e4 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e6 u1) (e7 u0 u1))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e11 (u0 : M) : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e12 (u0 : M) (u1 : M) : Prop := (t3 (e11 u0) (e1 u0 u1))
  let e14 (u0 : M) : Prop := (t10 (M := M) ((show M from (t43 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3 u0))
  let e15 (u0 : M) : Prop := (t0 (e9) (e14 u0))
  have v0 := fun z0 : M => p680 (M := M) z0 (fun w1 : M => (a3 w1)) (h0)
  have v1 := fun z0 : M => fun z1 : M => p525 (M := M) (a1) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e1 z0 w0)) (v0 z0) z1
  have v2 := fun z0 : M => fun z1 : M => p19 (e2 z1) (e3 z1) (e4 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p347 (M := M) z0 (a2 z1) (a3 z1)
  have v4 := fun z0 : M => fun z1 : M => b3 (e5 z0 z1) (e8 z0 z1) (v2 z0 z1) (v3 z0 z1)
  have v5 := fun z0 : M => p337 (M := M) (fun w0 : M => (e6 w0)) (fun w0 : M => (e7 z0 w0)) ((fun w0 : M => v4 z0 w0))
  have v6 := fun z0 : M => fun z1 : M => p10 (e9) (e10 z0) (e12 z0 z1) (v1 z0 z1) (v5 z0)
  have v7 := fun z0 : M => p751 (M := M) (e9) (a3 z0) (fun w2 : M => (e11 w2)) ((fun w2 : M => v6 w2 z0))
  have v8 : (∀ z0 : M, (e15 z0)) := (show (∀ z0 : M, (e15 z0)) from v7)
  exact v8
-- Actual MMB 780 sbneh
theorem p780 (a1 : M) (a2 : M → M) (a3 : M → M) (h0 : (t24 (M := M) (fun x0_0 : M => (a3 x0_0)))) (h1 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a1)) (t10 (M := M) (a2 z0) (a3 z0))))) : (∀ z0 : M, (t10 (M := M) (t43 (M := M) (a1) (fun x1_1 : M => (a2 x1_1))) (a3 z0))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t10 (M := M) (a2 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e5 (u0 : M) : Prop := (t10 (M := M) ((show M from (t43 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3 u0))
  have v0 := fun z0 : M => p779 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0)) (h0) z0
  have v1 := b325 (M := M) (fun w0 : M => (e2 w0)) ((fun w0 : M => h1 w0))
  have v2 := fun z0 : M => b3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) (e5 z0) (v0 z0) (v1)
  exact v2
-- Actual MMB 781 sbnet
theorem p781 (a1 : M) (a2 : M → M) (a3 : M)  : (t0 (t8 (M := M) (fun x1_0 : M => (t0 (t10 (M := M) x1_0 (a1)) (t10 (M := M) (a2 x1_0) (a3))))) (t10 (M := M) (t43 (M := M) (a1) (fun x2_1 : M => (a2 x2_1))) (a3))) := by
  have v0 := p674 (M := M) (a3)
  have v1 := p779 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) 0
  exact v1
-- Actual MMB 782 sbne
theorem p782 (a1 : M) (a2 : M → M) (a3 : M) (h0 : (∀ z0 : M, (t0 (t10 (M := M) z0 (a1)) (t10 (M := M) (a2 z0) (a3))))) : (t10 (M := M) (t43 (M := M) (a1) (fun x1_1 : M => (a2 x1_1))) (a3)) := by
  have v0 := p674 (M := M) (a3)
  have v1 := p780 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) ((fun w0 : M => h0 w0)) 0
  exact v1
-- Actual MMB 783 sbned
theorem p783 (a0 : Prop) (a2 : M) (a3 : M → M) (a4 : M) (h0 : (∀ z0 : M, (t0 (t2 (a0) (t10 (M := M) z0 (a2))) (t10 (M := M) (a3 z0) (a4))))) : (t0 (a0) (t10 (M := M) (t43 (M := M) (a2) (fun x2_1 : M => (a3 x2_1))) (a4))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t10 (M := M) (a3 u0) (a4))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  have v0 := p781 (M := M) (a2) (fun w0 : M => (a3 w0)) (a4)
  have v1 := p372 (M := M) (a0) (fun w0 : M => (e0 w0)) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v2 := p10 (a0) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) ((show Prop from (t10 (M := M) ((show M from (t43 (M := M) (a2) (fun x0_1 : M => (a3 x0_1))))) (a4)))) (v0) (v1)
  exact v2
-- Actual MMB 784 sbneq1
theorem p784 (a1 : M → M) (a2 : M → M) (a3 : M → M)  : (∀ z0 : M, (t0 (t10 (M := M) (a1 z0) (a2 z0)) (t10 (M := M) (t43 (M := M) (a1 z0) (fun x2_1 : M => (a3 x2_1))) (t43 (M := M) (a2 z0) (fun x2_1 : M => (a3 x2_1)))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a3 u1))
  let e1 (u0 : M) : Prop := (t10 (M := M) (a1 u0) (a2 u0))
  let e2 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a1 u1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e3 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e4 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e5 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e3 x0_0 u0)))
  let e6 (u0 : M) : M := (t43 (M := M) (a1 u0) (fun x0_1 : M => (a3 x0_1)))
  let e7 (u0 : M) : M := (t43 (M := M) (a2 u0) (fun x0_1 : M => (a3 x0_1)))
  let e8 (u0 : M) : Prop := (t10 (M := M) (e6 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (e1 u0) (e8 u0))
  have v0 := fun z0 : M => fun z1 : M => p520 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (a2 w0)) (fun w0 : M => (e0 z0 w0)) z1
  have v1 := fun z0 : M => p584 (M := M) (e1 z0) (fun w1 : M => (e2 w1 z0)) (fun w1 : M => (e3 w1 z0)) ((fun w1 : M => v0 w1 z0))
  have v2 := fun z0 : M => p748 (M := M) (e1 z0) (e4 z0) (e5 z0) (v1 z0)
  have v3 : (∀ z0 : M, (e9 z0)) := (show (∀ z0 : M, (e9 z0)) from v2)
  exact v3
-- Actual MMB 785 sbneq1d
theorem p786 (a1 : M → M)  : (∀ z0 : M, (t10 (M := M) (t43 (M := M) z0 (fun x1_1 : M => (a1 x1_1))) (a1 z0))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e1  : Prop := (t6)
  let e2 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u1 (fun x0_1 : M => (e0 u0 x0_1)))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e0 u0 u1))
  let e4 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e5 (u0 : M) : Prop := (t10 (M := M) (e4 u0) (a1 u0))
  let e6 (u0 : M) : Prop := (t0 (e1) (e5 u0))
  have v0 := fun z0 : M => fun z1 : M => p533 (M := M) (fun w0 : M => (e0 z0 w0)) z1
  have v1 := fun z0 : M => fun z1 : M => p4 (e1) (e3 z0 z1) (v0 z0 z1)
  have v2 := fun z0 : M => p751 (M := M) (e1) (a1 z0) (fun w2 : M => (e2 w2 z0)) ((fun w2 : M => v1 w2 z0))
  have v3 : (∀ z0 : M, (e6 z0)) := (show (∀ z0 : M, (e6 z0)) from v2)
  have v4 := fun z0 : M => p318 (e5 z0) (v3 z0)
  exact v4
-- Actual MMB 787 nfnlem
theorem p787 (a2 : M → M) (a3 : M → M) (a4 : M → M) (h0 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 (M := M) z1 (a3 z0)) (t10 (M := M) (a2 z1) (a4 z0)))))) (h1 : (t24 (M := M) (fun x0_0 : M => (a3 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (a4 x0_0))) := by
  let e0 (u0 : M) : M := (t43 (M := M) (a3 u0) (fun x0_1 : M => (a2 x0_1)))
  let e1 (u0 : M) : Prop := (t10 (M := M) (e0 u0) (a4 u0))
  let e2 (u0 : M) : Prop := (t10 (M := M) (a4 u0) (e0 u0))
  have v0 := fun z0 : M => p341 (M := M) (e0 z0) (a4 z0)
  have v1 := fun z0 : M => p782 (M := M) (a3 z0) (fun w0 : M => (a2 w0)) (a4 z0) ((fun w0 : M => h0 z0 w0))
  have v2 := fun z0 : M => b3 (e1 z0) (e2 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p674 (M := M) (a2 z0)
  have v4 := p776 (M := M) (fun w0 : M => (fun w1 : M => (a3 w0))) (fun w0 : M => (fun w1 : M => (a2 w1))) ((fun w1 : M => h1)) ((fun w1 : M => v3 w1)) 0
  have v5 := p687 (M := M) (fun w0 : M => (a4 w0)) (fun w0 : M => (e0 w0)) ((fun w0 : M => v2 w0)) (v4)
  exact v5
-- Actual MMB 788 nfnlem2
theorem p788 (a3 : M → M → M) (a4 : M → M) (a5 : M → M) (a6 : M → M) (h0 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (t0 (t2 (t10 (M := M) z1 (a4 z0)) (t10 (M := M) z2 (a5 z0))) (t10 (M := M) (a3 z1 z2) (a6 z0))))))) (h1 : (t24 (M := M) (fun x0_0 : M => (a4 x0_0)))) (h2 : (t24 (M := M) (fun x0_0 : M => (a5 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (a6 x0_0))) := by
  let e0 (u0 : M) (u1 : M) : M := (t43 (M := M) (a5 u0) (fun x0_1 : M => (a3 u1 x0_1)))
  let e1 (u0 : M) : M := (t43 (M := M) (a4 u0) (fun x0_1 : M => (e0 u0 x0_1)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (a4 u0))
  let e3 (u0 : M) : Prop := (t10 (M := M) (e1 u0) (a6 u0))
  let e4 (u0 : M) : Prop := (t10 (M := M) (a6 u0) (e1 u0))
  have v0 := fun z0 : M => p341 (M := M) (e1 z0) (a6 z0)
  have v1 := fun z0 : M => fun z1 : M => p783 (M := M) (e2 z0 z1) (a5 z0) (fun w1 : M => (a3 z1 w1)) (a6 z0) ((fun w1 : M => h0 z0 z1 w1))
  have v2 := fun z0 : M => p782 (M := M) (a4 z0) (fun w0 : M => (e0 z0 w0)) (a6 z0) ((fun w0 : M => v1 z0 w0))
  have v3 := fun z0 : M => b3 (e3 z0) (e4 z0) (v0 z0) (v2 z0)
  have v4 := fun z0 : M => fun z1 : M => p674 (M := M) (a3 z0 z1)
  have v5 := fun z0 : M => p776 (M := M) (fun w0 : M => (fun w1 : M => (a5 w0))) (fun w0 : M => (fun w1 : M => (a3 z0 w1))) ((fun w1 : M => h2)) ((fun w1 : M => v4 z0 w1)) 0
  have v6 := p776 (M := M) (fun w0 : M => (fun w1 : M => (a4 w0))) (fun w0 : M => (fun w1 : M => (e0 w0 w1))) ((fun w1 : M => h1)) ((fun w1 : M => v5 w1)) 0
  have v7 := p687 (M := M) (fun w0 : M => (a6 w0)) (fun w0 : M => (e1 w0)) ((fun w0 : M => v3 w0)) (v6)
  exact v7
-- Actual MMB 789 nfsuc
theorem p789 (a1 : M → M) (h0 : (t24 (M := M) (fun x0_0 : M => (a1 x0_0)))) : (t24 (M := M) (fun x0_0 : M => (t29 (M := M) (a1 x0_0)))) := by
  let e0 (u0 : M) : M := (t29 (M := M) u0)
  let e1 (u0 : M) : M := (t29 (M := M) (a1 u0))
  have v0 := fun z0 : M => fun z1 : M => p739 (M := M) z0 (a1 z1)
  have v1 := p787 (M := M) (fun w1 : M => (e0 w1)) (fun w0 : M => (a1 w0)) (fun w0 : M => (e1 w0)) ((fun w0 : M => (fun w1 : M => v0 w1 w0))) (h0)
  exact v1
-- Actual MMB 796 addeqd
theorem p796 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t44 (M := M) (a1) (a3)) (t44 (M := M) (a2) (a4)))) := by
  have v0 := b790 (M := M) (a1) (a2) (a3) (a4)
  have v1 := p15 (a0) ((show Prop from (t10 (M := M) (a1) (a2)))) ((show Prop from (t10 (M := M) (a3) (a4)))) ((show Prop from (t10 (M := M) ((show M from (t44 (M := M) (a1) (a3)))) ((show M from (t44 (M := M) (a2) (a4))))))) (v0) (h0) (h1)
  exact v1
-- Actual MMB 797 muleqd
theorem p797 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t45 (M := M) (a1) (a3)) (t45 (M := M) (a2) (a4)))) := by
  have v0 := b791 (M := M) (a1) (a2) (a3) (a4)
  have v1 := p15 (a0) ((show Prop from (t10 (M := M) (a1) (a2)))) ((show Prop from (t10 (M := M) (a3) (a4)))) ((show Prop from (t10 (M := M) ((show M from (t45 (M := M) (a1) (a3)))) ((show M from (t45 (M := M) (a2) (a4))))))) (v0) (h0) (h1)
  exact v1
-- Actual MMB 798 addeq1d
theorem p798 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t44 (M := M) (a1) (a3)) (t44 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p796 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 799 addeq1
theorem p799 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t44 (M := M) (a0) (a2)) (t44 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p798 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 800 addeq2d
theorem p800 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t44 (M := M) (a1) (a2)) (t44 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p796 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 801 addeq2
theorem p801 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t44 (M := M) (a0) (a1)) (t44 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p800 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 802 muleq1d
theorem p802 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) : (t0 (a0) (t10 (M := M) (t45 (M := M) (a1) (a3)) (t45 (M := M) (a2) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a3)
  have v1 := p797 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 803 muleq1
theorem p803 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a0) (a1)) (t10 (M := M) (t45 (M := M) (a0) (a2)) (t45 (M := M) (a1) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p802 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 804 muleq2d
theorem p804 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t45 (M := M) (a1) (a2)) (t45 (M := M) (a1) (a3)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p797 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 805 muleq2
theorem p805 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (M := M) (a1) (a2)) (t10 (M := M) (t45 (M := M) (a0) (a1)) (t45 (M := M) (a0) (a2)))) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p804 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 806 nfadd

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay815 (from ProofSources/ModelReplay815.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 809 add01
theorem p809 (a0 : M)  : (t10 (t44 (t28) (a0)) (a0)) := by
  let e0  : M := (t28)
  let e1 (u0 : M) : Prop := (t10 u0 (a0))
  let e2 (u0 : M) : M := (t44 (e0) u0)
  let e3  : M := (t44 (e0) (a0))
  let e4 (u0 : M) : Prop := (t10 u0 (e0))
  let e5  : M := (t44 (e0) (e0))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e7 (u0 : M) : M := (t44 (e0) u0)
  let e8 (u0 : M) : M := (t29 u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 (e8 u1))
  let e10 (u0 : M) : M := (t44 (e0) (e8 u0))
  let e11 (u0 : M) : Prop := (t10 (e7 u0) u0)
  let e12 (u0 : M) : M := (t29 (e7 u0))
  let e13 (u0 : M) : Prop := (t10 (e2 u0) u0)
  let e14  : Prop := (t10 (e5) (e0))
  let e15  : Prop := (t10 (e3) (a0))
  let e16 (u0 : M) : Prop := (t10 (e10 u0) (e8 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => (0:M)) 1 (fun v => e13 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 0), (Semiterm.bvar 0)]), (Semiterm.bvar 0)])
    correct := by intro v; simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,t0,t1,t8,t9,t10,t13,t28,t29,t44]
  }
  have v0 := fun z0 : M => p801 (e0) z0 (a0)
  have v1 := fun z0 : M => p8 (e1 z0)
  have v2 := fun z0 : M => p350 (e1 z0) (e2 z0) (e3) z0 (a0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p801 (e0) z0 (e0)
  have v4 := fun z0 : M => p8 (e4 z0)
  have v5 := fun z0 : M => p350 (e4 z0) (e2 z0) (e5) z0 (e0) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p801 (e0) z0 z1
  have v7 := fun z0 : M => fun z1 : M => p8 (e6 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p350 (e6 z0 z1) (e2 z0) (e7 z1) z0 z1 (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p801 (e0) z0 (e8 z1)
  have v10 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p350 (e9 z0 z1) (e2 z0) (e10 z1) z0 (e8 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := b792 (e0)
  have v13 := fun z0 : M => b793 (e0) z0
  have v14 := fun z0 : M => p739 (e7 z0) z0
  have v15 := fun z0 : M => p360 (e11 z0) (e10 z0) (e12 z0) (e8 z0) (v13 z0) (v14 z0)
  have v16 := p741 (fun _ : Nat => (0:M)) (fun w1 : M => (a0)) (fun w0 : M => (e13 w0)) (fun w1 : M => (e14)) (fun w1 : M => (e15)) (fun w1 : M => (e11 w1)) (fun w1 : M => (e16 w1)) certificate ((fun w0 : M => (fun w1 : M => v2 w0))) ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v8 w0 w1))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w1 : M => v12)) ((fun w1 : M => v15 w1)) 0
  exact v16
-- Actual MMB 811 addS1
theorem p811 (a0 : M) (a1 : M)  : (t10 (t44 (t29 (a0)) (a1)) (t29 (t44 (a0) (a1)))) := by
  let e0  : M := (t29 (a0))
  let e1 (u0 : M) : Prop := (t10 u0 (a1))
  let e2 (u0 : M) : M := (t44 (a0) u0)
  let e3  : M := (t44 (a0) (a1))
  let e4 (u0 : M) : M := (t44 (e0) u0)
  let e5  : M := (t44 (e0) (a1))
  let e6 (u0 : M) : M := (t29 (e2 u0))
  let e7  : M := (t29 (e3))
  let e8  : M := (t28)
  let e9 (u0 : M) : Prop := (t10 u0 (e8))
  let e10  : M := (t44 (a0) (e8))
  let e11  : M := (t44 (e0) (e8))
  let e12  : M := (t29 (e10))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e14 (u0 : M) : M := (t44 (a0) u0)
  let e15 (u0 : M) : M := (t44 (e0) u0)
  let e16 (u0 : M) : M := (t29 (e14 u0))
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) : M := (t44 (a0) (e17 u0))
  let e20 (u0 : M) : M := (t44 (e0) (e17 u0))
  let e21 (u0 : M) : M := (t29 (e19 u0))
  let e22  : Prop := (t10 (e11) (e0))
  let e23  : Prop := (t10 (e12) (e0))
  let e24  : Prop := (t10 (e11) (e12))
  let e25  : Prop := (t0 (e23) (e24))
  let e26  : Prop := (t10 (e10) (a0))
  let e27 (u0 : M) : Prop := (t10 (e15 u0) (e16 u0))
  let e28 (u0 : M) : M := (t29 (e15 u0))
  let e29 (u0 : M) : Prop := (t10 (e4 u0) (e6 u0))
  let e30  : Prop := (t10 (e5) (e7))
  let e31 (u0 : M) : Prop := (t10 (e20 u0) (e21 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => a0) 1 (fun v => e29 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.numeral 1)])])
    correct := by intro v; simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,t0,t1,t8,t9,t10,t13,t28,t29,t44]
  }
  have v0 := fun z0 : M => p801 (e0) z0 (a1)
  have v1 := fun z0 : M => p801 (a0) z0 (a1)
  have v2 := fun z0 : M => p740 (e1 z0) (e2 z0) (e3) (v1 z0)
  have v3 := fun z0 : M => p350 (e1 z0) (e4 z0) (e5) (e6 z0) (e7) (v0 z0) (v2 z0)
  have v4 := fun z0 : M => p801 (e0) z0 (e8)
  have v5 := fun z0 : M => p801 (a0) z0 (e8)
  have v6 := fun z0 : M => p740 (e9 z0) (e2 z0) (e10) (v5 z0)
  have v7 := fun z0 : M => p350 (e9 z0) (e4 z0) (e11) (e6 z0) (e12) (v4 z0) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p801 (e0) z0 z1
  have v9 := fun z0 : M => fun z1 : M => p801 (a0) z0 z1
  have v10 := fun z0 : M => fun z1 : M => p740 (e13 z0 z1) (e2 z0) (e14 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e4 z0) (e15 z1) (e6 z0) (e16 z1) (v8 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p801 (e0) z0 (e17 z1)
  have v13 := fun z0 : M => fun z1 : M => p801 (a0) z0 (e17 z1)
  have v14 := fun z0 : M => fun z1 : M => p740 (e18 z0 z1) (e2 z0) (e19 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p350 (e18 z0 z1) (e4 z0) (e20 z1) (e6 z0) (e21 z1) (v12 z0 z1) (v14 z0 z1)
  have v16 := p344 (e11) (e0) (e12)
  have v17 := b792 (e0)
  have v18 := ((v16) (v17))
  have v19 := p739 (e10) (a0)
  have v20 := b792 (a0)
  have v21 := ((v19) (v20))
  have v22 := ((v18) (v21))
  have v23 := fun z0 : M => b793 (e0) z0
  have v24 := fun z0 : M => b793 (a0) z0
  have v25 := fun z0 : M => p8 (e27 z0)
  have v26 := fun z0 : M => p363 (e27 z0) (e15 z0) (e16 z0) (e19 z0) (v24 z0) (v25 z0)
  have v27 := fun z0 : M => p740 (e27 z0) (e15 z0) (e19 z0) (v26 z0)
  have v28 := fun z0 : M => p360 (e27 z0) (e20 z0) (e28 z0) (e21 z0) (v23 z0) (v27 z0)
  have v29 := p741 (fun _ : Nat => a0) (fun w1 : M => (a1)) (fun w0 : M => (e29 w0)) (fun w1 : M => (e24)) (fun w1 : M => (e30)) (fun w1 : M => (e27 w1)) (fun w1 : M => (e31 w1)) certificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v22)) ((fun w1 : M => v28 w1)) 0
  exact v29
-- Actual MMB 812 addSass
theorem p812 (a0 : M) (a1 : M)  : (t10 (t44 (t29 (a0)) (a1)) (t44 (a0) (t29 (a1)))) := by
  have v0 := p344 ((show M from (t44 ((show M from (t29 (a0)))) (a1)))) ((show M from (t29 ((show M from (t44 (a0) (a1))))))) ((show M from (t44 (a0) ((show M from (t29 (a1)))))))
  have v1 := p811 (a0) (a1)
  have v2 := ((v0) (v1))
  have v3 := b793 (a0) (a1)
  have v4 := ((v2) (v3))
  exact v4
-- Actual MMB 813 add12
theorem p813 (a0 : M)  : (t10 (t44 (a0) (t30)) (t29 (a0))) := by
  let e1  : M := (t44 (a0) ((show M from (t30))))
  let e2  : M := (t28)
  let e3  : M := (t44 (a0) (e2))
  let e4  : M := (t29 (e3))
  let e6  : Prop := (t10 (e1) (e4))
  have v0 := p342 (e1) (e4) ((show M from (t29 (a0))))
  have v1 := b793 (a0) (e2)
  have v2 : (e6) := (show (e6) from v1)
  have v3 := ((v0) (v2))
  have v4 := p739 (e3) (a0)
  have v5 := b792 (a0)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  exact v7
-- Actual MMB 814 add11
theorem p814 (a0 : M)  : (t10 (t44 (t30) (a0)) (t29 (a0))) := by
  let e1  : M := (t44 ((show M from (t30))) (a0))
  let e2  : M := (t28)
  let e3  : M := (t44 (e2) (a0))
  let e4  : M := (t29 (e3))
  let e6  : Prop := (t10 (e1) (e4))
  have v0 := p342 (e1) (e4) ((show M from (t29 (a0))))
  have v1 := p811 (e2) (a0)
  have v2 : (e6) := (show (e6) from v1)
  have v3 := ((v0) (v2))
  have v4 := p739 (e3) (a0)
  have v5 := p809 (a0)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  exact v7
-- Actual MMB 815 add22
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay882 (from ProofSources/ModelReplay882.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 816 addcom
theorem p816 (a0 : M) (a1 : M)  : (t10 (t44 (a0) (a1)) (t44 (a1) (a0))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a1))
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2  : M := (t44 (a0) (a1))
  let e3 (u0 : M) : M := (t44 u0 (a0))
  let e4  : M := (t44 (a1) (a0))
  let e5  : M := (t28)
  let e6 (u0 : M) : Prop := (t10 u0 (e5))
  let e7  : M := (t44 (a0) (e5))
  let e8  : M := (t44 (e5) (a0))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e10 (u0 : M) : M := (t44 (a0) u0)
  let e11 (u0 : M) : M := (t44 u0 (a0))
  let e12 (u0 : M) : M := (t29 u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 (e12 u1))
  let e14 (u0 : M) : M := (t44 (a0) (e12 u0))
  let e15 (u0 : M) : M := (t44 (e12 u0) (a0))
  let e16  : Prop := (t10 (e7) (a0))
  let e17  : Prop := (t10 (e8) (a0))
  let e18  : Prop := (t10 (e7) (e8))
  let e19  : Prop := (t0 (e17) (e18))
  let e20 (u0 : M) : Prop := (t10 (e10 u0) (e11 u0))
  let e21 (u0 : M) : M := (t29 (e10 u0))
  let e22 (u0 : M) : M := (t29 (e11 u0))
  let e23 (u0 : M) : Prop := (t10 (e1 u0) (e3 u0))
  let e24  : Prop := (t10 (e2) (e4))
  let e25 (u0 : M) : Prop := (t10 (e14 u0) (e15 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => a0) 1 (fun v => e23 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.fvar 0)])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p801 (a0) z0 (a1)
  have v1 := fun z0 : M => p799 z0 (a1) (a0)
  have v2 := fun z0 : M => p350 (e0 z0) (e1 z0) (e2) (e3 z0) (e4) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p801 (a0) z0 (e5)
  have v4 := fun z0 : M => p799 z0 (e5) (a0)
  have v5 := fun z0 : M => p350 (e6 z0) (e1 z0) (e7) (e3 z0) (e8) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p801 (a0) z0 z1
  have v7 := fun z0 : M => fun z1 : M => p799 z0 z1 (a0)
  have v8 := fun z0 : M => fun z1 : M => p350 (e9 z0 z1) (e1 z0) (e10 z1) (e3 z0) (e11 z1) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p801 (a0) z0 (e12 z1)
  have v10 := fun z0 : M => fun z1 : M => p799 z0 (e12 z1) (a0)
  have v11 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e1 z0) (e14 z1) (e3 z0) (e15 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := p344 (e7) (a0) (e8)
  have v13 := b792 (a0)
  have v14 := ((v12) (v13))
  have v15 := p809 (a0)
  have v16 := ((v14) (v15))
  have v17 := fun z0 : M => b793 (a0) z0
  have v18 := fun z0 : M => p811 z0 (a0)
  have v19 := fun z0 : M => p739 (e10 z0) (e11 z0)
  have v20 := fun z0 : M => p365 (e20 z0) (e21 z0) (e22 z0) (e14 z0) (e15 z0) (v17 z0) (v18 z0) (v19 z0)
  have v21 := p741 (fun _ : Nat => a0) (fun w1 : M => (a1)) (fun w0 : M => (e23 w0)) (fun w1 : M => (e18)) (fun w1 : M => (e24)) (fun w1 : M => (e20 w1)) (fun w1 : M => (e25 w1)) certificate ((fun w0 : M => (fun w1 : M => v2 w0))) ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v8 w0 w1))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w1 : M => v16)) ((fun w1 : M => v20 w1)) 0
  exact v21
-- Actual MMB 817 addass
theorem p817 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t44 (t44 (a0) (a1)) (a2)) (t44 (a0) (t44 (a1) (a2)))) := by
  let e0  : M := (t44 (a0) (a1))
  let e1 (u0 : M) : Prop := (t10 u0 (a2))
  let e2 (u0 : M) : M := (t44 (a1) u0)
  let e3  : M := (t44 (a1) (a2))
  let e4 (u0 : M) : M := (t44 (e0) u0)
  let e5  : M := (t44 (e0) (a2))
  let e6 (u0 : M) : M := (t44 (a0) (e2 u0))
  let e7  : M := (t44 (a0) (e3))
  let e8  : M := (t28)
  let e9 (u0 : M) : Prop := (t10 u0 (e8))
  let e10  : M := (t44 (a1) (e8))
  let e11  : M := (t44 (e0) (e8))
  let e12  : M := (t44 (a0) (e10))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e14 (u0 : M) : M := (t44 (a1) u0)
  let e15 (u0 : M) : M := (t44 (e0) u0)
  let e16 (u0 : M) : M := (t44 (a0) (e14 u0))
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) : M := (t44 (a1) (e17 u0))
  let e20 (u0 : M) : M := (t44 (e0) (e17 u0))
  let e21 (u0 : M) : M := (t44 (a0) (e19 u0))
  let e22  : Prop := (t10 (e11) (e0))
  let e23  : Prop := (t10 (e12) (e0))
  let e24  : Prop := (t10 (e11) (e12))
  let e25  : Prop := (t0 (e23) (e24))
  let e26  : Prop := (t10 (e10) (a1))
  let e27 (u0 : M) : M := (t29 (e14 u0))
  let e28 (u0 : M) : M := (t44 (a0) (e27 u0))
  let e29 (u0 : M) : M := (t29 (e16 u0))
  let e30 (u0 : M) : Prop := (t10 (e19 u0) (e27 u0))
  let e31 (u0 : M) : Prop := (t10 (e21 u0) (e28 u0))
  let e32 (u0 : M) : Prop := (t10 (e28 u0) (e29 u0))
  let e33 (u0 : M) : Prop := (t10 (e21 u0) (e29 u0))
  let e34 (u0 : M) : Prop := (t0 (e32 u0) (e33 u0))
  let e35 (u0 : M) : Prop := (t10 (e15 u0) (e16 u0))
  let e36 (u0 : M) : M := (t29 (e15 u0))
  let e37 (u0 : M) : Prop := (t10 (e4 u0) (e6 u0))
  let e38  : Prop := (t10 (e5) (e7))
  let e39 (u0 : M) : Prop := (t10 (e20 u0) (e21 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e37 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.fvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.bvar 0)])])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p801 (e0) z0 (a2)
  have v1 := fun z0 : M => p801 (a1) z0 (a2)
  have v2 := fun z0 : M => p800 (e1 z0) (a0) (e2 z0) (e3) (v1 z0)
  have v3 := fun z0 : M => p350 (e1 z0) (e4 z0) (e5) (e6 z0) (e7) (v0 z0) (v2 z0)
  have v4 := fun z0 : M => p801 (e0) z0 (e8)
  have v5 := fun z0 : M => p801 (a1) z0 (e8)
  have v6 := fun z0 : M => p800 (e9 z0) (a0) (e2 z0) (e10) (v5 z0)
  have v7 := fun z0 : M => p350 (e9 z0) (e4 z0) (e11) (e6 z0) (e12) (v4 z0) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p801 (e0) z0 z1
  have v9 := fun z0 : M => fun z1 : M => p801 (a1) z0 z1
  have v10 := fun z0 : M => fun z1 : M => p800 (e13 z0 z1) (a0) (e2 z0) (e14 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e4 z0) (e15 z1) (e6 z0) (e16 z1) (v8 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p801 (e0) z0 (e17 z1)
  have v13 := fun z0 : M => fun z1 : M => p801 (a1) z0 (e17 z1)
  have v14 := fun z0 : M => fun z1 : M => p800 (e18 z0 z1) (a0) (e2 z0) (e19 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p350 (e18 z0 z1) (e4 z0) (e20 z1) (e6 z0) (e21 z1) (v12 z0 z1) (v14 z0 z1)
  have v16 := p344 (e11) (e0) (e12)
  have v17 := b792 (e0)
  have v18 := ((v16) (v17))
  have v19 := p801 (a0) (e10) (a1)
  have v20 := b792 (a1)
  have v21 := ((v19) (v20))
  have v22 := ((v18) (v21))
  have v23 := fun z0 : M => b793 (e0) z0
  have v24 := fun z0 : M => p342 (e21 z0) (e28 z0) (e29 z0)
  have v25 := fun z0 : M => p801 (a0) (e19 z0) (e27 z0)
  have v26 := fun z0 : M => b793 (a1) z0
  have v27 := fun z0 : M => ((v25 z0) (v26 z0))
  have v28 := fun z0 : M => ((v24 z0) (v27 z0))
  have v29 := fun z0 : M => b793 (a0) (e14 z0)
  have v30 := fun z0 : M => ((v28 z0) (v29 z0))
  have v31 := fun z0 : M => p739 (e15 z0) (e16 z0)
  have v32 := fun z0 : M => p365 (e35 z0) (e36 z0) (e29 z0) (e20 z0) (e21 z0) (v23 z0) (v30 z0) (v31 z0)
  have v33 := p741 (fun i : Nat => if i=0 then a0 else a1) (fun w1 : M => (a2)) (fun w0 : M => (e37 w0)) (fun w1 : M => (e24)) (fun w1 : M => (e38)) (fun w1 : M => (e35 w1)) (fun w1 : M => (e39 w1)) certificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v22)) ((fun w1 : M => v32 w1)) 0
  exact v33
-- Actual MMB 818 addlass
theorem p819 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t44 (t44 (a0) (a1)) (a2)) (t44 (t44 (a0) (a2)) (a1))) := by
  let e2  : M := (t44 (a1) (a2))
  let e3  : M := (t44 (a0) (e2))
  let e5  : M := (t44 ((show M from (t44 (a0) (a2)))) (a1))
  let e10  : M := (t44 (a2) (a1))
  have v0 := p342 ((show M from (t44 ((show M from (t44 (a0) (a1)))) (a2)))) (e3) (e5)
  have v1 := p817 (a0) (a1) (a2)
  have v2 := ((v0) (v1))
  have v3 := p344 (e3) ((show M from (t44 (a0) (e10)))) (e5)
  have v4 := p801 (a0) (e2) (e10)
  have v5 := p816 (a1) (a2)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  have v8 := p817 (a0) (a2) (a1)
  have v9 := ((v7) (v8))
  have v10 := ((v2) (v9))
  exact v10
-- Actual MMB 820 add4
theorem p821 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t10 (t44 (a0) (a2)) (t44 (a1) (a2))) (t10 (a0) (a1))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a2))
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2  : M := (t44 (a0) (a2))
  let e3 (u0 : M) : M := (t44 (a1) u0)
  let e4  : M := (t44 (a1) (a2))
  let e5 (u0 : M) : Prop := (t10 (e1 u0) (e3 u0))
  let e6  : Prop := (t10 (e2) (e4))
  let e7  : Prop := (t10 (a0) (a1))
  let e8  : M := (t28)
  let e9 (u0 : M) : Prop := (t10 u0 (e8))
  let e10  : M := (t44 (a0) (e8))
  let e11  : M := (t44 (a1) (e8))
  let e12  : Prop := (t10 (e10) (e11))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e14 (u0 : M) : M := (t44 (a0) u0)
  let e15 (u0 : M) : M := (t44 (a1) u0)
  let e16 (u0 : M) : Prop := (t10 (e14 u0) (e15 u0))
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) : M := (t44 (a0) (e17 u0))
  let e20 (u0 : M) : M := (t44 (a1) (e17 u0))
  let e21 (u0 : M) : Prop := (t10 (e19 u0) (e20 u0))
  let e22  : Prop := (t10 (e10) (a0))
  let e23  : Prop := (t10 (e11) (a1))
  let e24  : Prop := (t3 (e12) (e7))
  let e25  : Prop := (t0 (e23) (e24))
  let e26 (u0 : M) : M := (t29 (e14 u0))
  let e27 (u0 : M) : M := (t29 (e15 u0))
  let e28 (u0 : M) : Prop := (t10 (e26 u0) (e27 u0))
  let e29 (u0 : M) : Prop := (t10 (e19 u0) (e26 u0))
  let e30 (u0 : M) : Prop := (t10 (e20 u0) (e27 u0))
  let e31 (u0 : M) : Prop := (t3 (e21 u0) (e28 u0))
  let e32 (u0 : M) : Prop := (t0 (e30 u0) (e31 u0))
  let e33 (u0 : M) : Prop := (t3 (e28 u0) (e16 u0))
  let e34 (u0 : M) : Prop := (t3 (e21 u0) (e16 u0))
  let e35 (u0 : M) : Prop := (t0 (e33 u0) (e34 u0))
  let e36 (u0 : M) : Prop := (t3 (e16 u0) (e7))
  let e37 (u0 : M) : Prop := (t3 (e5 u0) (e7))
  let e38  : Prop := (t3 (e6) (e7))
  let e39 (u0 : M) : Prop := (t3 (e21 u0) (e7))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e37 (v 0)) := {
    formula := (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.bvar 0)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.fvar 0), (Semiterm.fvar 1)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.fvar 0), (Semiterm.fvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.bvar 0)])])))
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p801 (a0) z0 (a2)
  have v1 := fun z0 : M => p801 (a1) z0 (a2)
  have v2 := fun z0 : M => p350 (e0 z0) (e1 z0) (e2) (e3 z0) (e4) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p234 (e0 z0) (e5 z0) (e6) (e7) (v2 z0)
  have v4 := fun z0 : M => p801 (a0) z0 (e8)
  have v5 := fun z0 : M => p801 (a1) z0 (e8)
  have v6 := fun z0 : M => p350 (e9 z0) (e1 z0) (e10) (e3 z0) (e11) (v4 z0) (v5 z0)
  have v7 := fun z0 : M => p234 (e9 z0) (e5 z0) (e12) (e7) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p801 (a0) z0 z1
  have v9 := fun z0 : M => fun z1 : M => p801 (a1) z0 z1
  have v10 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e1 z0) (e14 z1) (e3 z0) (e15 z1) (v8 z0 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p234 (e13 z0 z1) (e5 z0) (e16 z1) (e7) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p801 (a0) z0 (e17 z1)
  have v13 := fun z0 : M => fun z1 : M => p801 (a1) z0 (e17 z1)
  have v14 := fun z0 : M => fun z1 : M => p350 (e18 z0 z1) (e1 z0) (e19 z1) (e3 z0) (e20 z1) (v12 z0 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p234 (e18 z0 z1) (e5 z0) (e21 z1) (e7) (v14 z0 z1)
  have v16 := p351 (e10) (a0) (e11) (a1)
  have v17 := b792 (a0)
  have v18 := ((v16) (v17))
  have v19 := b792 (a1)
  have v20 := ((v18) (v19))
  have v21 := fun z0 : M => p149 (e21 z0) (e28 z0) (e16 z0)
  have v22 := fun z0 : M => p351 (e19 z0) (e26 z0) (e20 z0) (e27 z0)
  have v23 := fun z0 : M => b793 (a0) z0
  have v24 := fun z0 : M => ((v22 z0) (v23 z0))
  have v25 := fun z0 : M => b793 (a1) z0
  have v26 := fun z0 : M => ((v24 z0) (v25 z0))
  have v27 := fun z0 : M => ((v21 z0) (v26 z0))
  have v28 := fun z0 : M => b735 (e14 z0) (e15 z0)
  have v29 := fun z0 : M => ((v27 z0) (v28 z0))
  have v30 := fun z0 : M => p8 (e36 z0)
  have v31 := fun z0 : M => p157 (e36 z0) (e21 z0) (e16 z0) (e7) (v29 z0) (v30 z0)
  have v32 := p741 (fun i : Nat => if i=0 then a0 else a1) (fun w1 : M => (a2)) (fun w0 : M => (e37 w0)) (fun w1 : M => (e24)) (fun w1 : M => (e38)) (fun w1 : M => (e36 w1)) (fun w1 : M => (e39 w1)) certificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v20)) ((fun w1 : M => v31 w1)) 0
  exact v32
-- Actual MMB 822 addcan2
theorem p822 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t10 (t44 (a0) (a1)) (t44 (a0) (a2))) (t10 (a1) (a2))) := by
  let e0  : M := (t44 (a0) (a1))
  let e1  : M := (t44 (a0) (a2))
  let e3  : M := (t44 (a1) (a0))
  let e4  : M := (t44 (a2) (a0))
  have v0 := p149 ((show Prop from (t10 (e0) (e1)))) ((show Prop from (t10 (e3) (e4)))) ((show Prop from (t10 (a1) (a2))))
  have v1 := p351 (e0) (e3) (e1) (e4)
  have v2 := p816 (a0) (a1)
  have v3 := ((v1) (v2))
  have v4 := p816 (a0) (a2)
  have v5 := ((v3) (v4))
  have v6 := ((v0) (v5))
  have v7 := p821 (a1) (a2) (a0)
  have v8 := ((v6) (v7))
  exact v8
-- Actual MMB 824 mul01
theorem p824 (a0 : M)  : (t10 (t45 (t28) (a0)) (t28)) := by
  let e0  : M := (t28)
  let e1 (u0 : M) : Prop := (t10 u0 (a0))
  let e2 (u0 : M) : M := (t45 (e0) u0)
  let e3  : M := (t45 (e0) (a0))
  let e4 (u0 : M) : Prop := (t10 u0 (e0))
  let e5  : M := (t45 (e0) (e0))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e7 (u0 : M) : M := (t45 (e0) u0)
  let e8 (u0 : M) : M := (t29 u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 (e8 u1))
  let e10 (u0 : M) : M := (t45 (e0) (e8 u0))
  let e11 (u0 : M) : M := (t44 (e7 u0) (e0))
  let e12 (u0 : M) : Prop := (t10 (e10 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t10 (e11 u0) (e7 u0))
  let e14 (u0 : M) : Prop := (t10 (e10 u0) (e7 u0))
  let e15 (u0 : M) : Prop := (t0 (e13 u0) (e14 u0))
  let e16 (u0 : M) : Prop := (t10 (e7 u0) (e0))
  let e17 (u0 : M) : Prop := (t10 (e2 u0) (e0))
  let e18  : Prop := (t10 (e5) (e0))
  let e19  : Prop := (t10 (e3) (e0))
  let e20 (u0 : M) : Prop := (t10 (e10 u0) (e0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => (0:M)) 1 (fun v => e17 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 0), (Semiterm.bvar 0)]), (Semiterm.numeral 0)])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p805 (e0) z0 (a0)
  have v1 := fun z0 : M => p348 (e1 z0) (e2 z0) (e3) (e0) (v0 z0)
  have v2 := fun z0 : M => p805 (e0) z0 (e0)
  have v3 := fun z0 : M => p348 (e4 z0) (e2 z0) (e5) (e0) (v2 z0)
  have v4 := fun z0 : M => fun z1 : M => p805 (e0) z0 z1
  have v5 := fun z0 : M => fun z1 : M => p348 (e6 z0 z1) (e2 z0) (e7 z1) (e0) (v4 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => p805 (e0) z0 (e8 z1)
  have v7 := fun z0 : M => fun z1 : M => p348 (e9 z0 z1) (e2 z0) (e10 z1) (e0) (v6 z0 z1)
  have v8 := b794 (e0)
  have v9 := fun z0 : M => p342 (e10 z0) (e11 z0) (e7 z0)
  have v10 := fun z0 : M => b795 (e0) z0
  have v11 := fun z0 : M => b3 (e12 z0) (e15 z0) (v9 z0) (v10 z0)
  have v12 := fun z0 : M => b792 (e7 z0)
  have v13 := fun z0 : M => b3 (e13 z0) (e14 z0) (v11 z0) (v12 z0)
  have v14 := fun z0 : M => p8 (e16 z0)
  have v15 := fun z0 : M => p360 (e16 z0) (e10 z0) (e7 z0) (e0) (v13 z0) (v14 z0)
  have v16 := p741 (fun _ : Nat => (0:M)) (fun w1 : M => (a0)) (fun w0 : M => (e17 w0)) (fun w1 : M => (e18)) (fun w1 : M => (e19)) (fun w1 : M => (e16 w1)) (fun w1 : M => (e20 w1)) certificate ((fun w0 : M => (fun w1 : M => v1 w0))) ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v5 w0 w1))) ((fun w0 : M => (fun w1 : M => v7 w0 w1))) ((fun w1 : M => v8)) ((fun w1 : M => v15 w1)) 0
  exact v16
-- Actual MMB 826 mulS1
theorem p826 (a0 : M) (a1 : M)  : (t10 (t45 (t29 (a0)) (a1)) (t44 (t45 (a0) (a1)) (a1))) := by
  let e0  : M := (t29 (a0))
  let e1 (u0 : M) : Prop := (t10 u0 (a1))
  let e2 (u0 : M) : M := (t45 (a0) u0)
  let e3  : M := (t45 (a0) (a1))
  let e4 (u0 : M) : M := (t45 (e0) u0)
  let e5  : M := (t45 (e0) (a1))
  let e6 (u0 : M) : M := (t44 (e2 u0) u0)
  let e7  : M := (t44 (e3) (a1))
  let e8  : M := (t28)
  let e9 (u0 : M) : Prop := (t10 u0 (e8))
  let e10  : M := (t45 (a0) (e8))
  let e11  : M := (t45 (e0) (e8))
  let e12  : M := (t44 (e10) (e8))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e14 (u0 : M) : M := (t45 (a0) u0)
  let e15 (u0 : M) : M := (t45 (e0) u0)
  let e16 (u0 : M) : M := (t44 (e14 u0) u0)
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) : M := (t45 (a0) (e17 u0))
  let e20 (u0 : M) : M := (t45 (e0) (e17 u0))
  let e21 (u0 : M) : M := (t44 (e19 u0) (e17 u0))
  let e22  : Prop := (t10 (e11) (e8))
  let e23  : Prop := (t10 (e12) (e8))
  let e24  : Prop := (t10 (e11) (e12))
  let e25  : Prop := (t0 (e23) (e24))
  let e26  : Prop := (t10 (e12) (e10))
  let e27  : Prop := (t10 (e10) (e8))
  let e28  : Prop := (t0 (e27) (e23))
  let e29 (u0 : M) : M := (t44 (e14 u0) (a0))
  let e30 (u0 : M) : M := (t44 (e29 u0) (e17 u0))
  let e31 (u0 : M) : M := (t44 (e16 u0) (e0))
  let e32 (u0 : M) : Prop := (t10 (e19 u0) (e29 u0))
  let e33 (u0 : M) : Prop := (t10 (e21 u0) (e30 u0))
  let e34 (u0 : M) : Prop := (t10 (e30 u0) (e31 u0))
  let e35 (u0 : M) : Prop := (t10 (e21 u0) (e31 u0))
  let e36 (u0 : M) : Prop := (t0 (e34 u0) (e35 u0))
  let e37 (u0 : M) : M := (t44 (e29 u0) u0)
  let e38 (u0 : M) : M := (t29 (e37 u0))
  let e39 (u0 : M) : Prop := (t10 (e30 u0) (e38 u0))
  let e40 (u0 : M) : Prop := (t10 (e38 u0) (e31 u0))
  let e41 (u0 : M) : Prop := (t0 (e40 u0) (e34 u0))
  let e42 (u0 : M) : M := (t44 (e16 u0) (a0))
  let e43 (u0 : M) : M := (t29 (e42 u0))
  let e44 (u0 : M) : Prop := (t10 (e37 u0) (e42 u0))
  let e45 (u0 : M) : Prop := (t10 (e38 u0) (e43 u0))
  let e46 (u0 : M) : Prop := (t10 (e31 u0) (e43 u0))
  let e47 (u0 : M) : Prop := (t0 (e46 u0) (e40 u0))
  let e48 (u0 : M) : Prop := (t10 (e15 u0) (e16 u0))
  let e49 (u0 : M) : M := (t44 (e15 u0) (e0))
  let e50 (u0 : M) : Prop := (t10 (e4 u0) (e6 u0))
  let e51  : Prop := (t10 (e5) (e7))
  let e52 (u0 : M) : Prop := (t10 (e20 u0) (e21 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => a0) 1 (fun v => e50 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.bvar 0)])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p805 (e0) z0 (a1)
  have v1 := fun z0 : M => p805 (a0) z0 (a1)
  have v2 := fun z0 : M => p8 (e1 z0)
  have v3 := fun z0 : M => p796 (e1 z0) (e2 z0) (e3) z0 (a1) (v1 z0) (v2 z0)
  have v4 := fun z0 : M => p350 (e1 z0) (e4 z0) (e5) (e6 z0) (e7) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => p805 (e0) z0 (e8)
  have v6 := fun z0 : M => p805 (a0) z0 (e8)
  have v7 := fun z0 : M => p8 (e9 z0)
  have v8 := fun z0 : M => p796 (e9 z0) (e2 z0) (e10) z0 (e8) (v6 z0) (v7 z0)
  have v9 := fun z0 : M => p350 (e9 z0) (e4 z0) (e11) (e6 z0) (e12) (v5 z0) (v8 z0)
  have v10 := fun z0 : M => fun z1 : M => p805 (e0) z0 z1
  have v11 := fun z0 : M => fun z1 : M => p805 (a0) z0 z1
  have v12 := fun z0 : M => fun z1 : M => p8 (e13 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p796 (e13 z0 z1) (e2 z0) (e14 z1) z0 z1 (v11 z0 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e4 z0) (e15 z1) (e6 z0) (e16 z1) (v10 z0 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p805 (e0) z0 (e17 z1)
  have v16 := fun z0 : M => fun z1 : M => p805 (a0) z0 (e17 z1)
  have v17 := fun z0 : M => fun z1 : M => p8 (e18 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p796 (e18 z0 z1) (e2 z0) (e19 z1) z0 (e17 z1) (v16 z0 z1) (v17 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p350 (e18 z0 z1) (e4 z0) (e20 z1) (e6 z0) (e21 z1) (v15 z0 z1) (v18 z0 z1)
  have v20 := p344 (e11) (e8) (e12)
  have v21 := b794 (e0)
  have v22 := ((v20) (v21))
  have v23 := p342 (e12) (e10) (e8)
  have v24 := b792 (e10)
  have v25 := ((v23) (v24))
  have v26 := b794 (a0)
  have v27 := ((v25) (v26))
  have v28 := ((v22) (v27))
  have v29 := fun z0 : M => b795 (e0) z0
  have v30 := fun z0 : M => p342 (e21 z0) (e30 z0) (e31 z0)
  have v31 := fun z0 : M => p799 (e19 z0) (e29 z0) (e17 z0)
  have v32 := fun z0 : M => b795 (a0) z0
  have v33 := fun z0 : M => ((v31 z0) (v32 z0))
  have v34 := fun z0 : M => ((v30 z0) (v33 z0))
  have v35 := fun z0 : M => p342 (e30 z0) (e38 z0) (e31 z0)
  have v36 := fun z0 : M => b793 (e29 z0) z0
  have v37 := fun z0 : M => ((v35 z0) (v36 z0))
  have v38 := fun z0 : M => p344 (e38 z0) (e43 z0) (e31 z0)
  have v39 := fun z0 : M => p739 (e37 z0) (e42 z0)
  have v40 := fun z0 : M => p819 (e14 z0) (a0) z0
  have v41 := fun z0 : M => ((v39 z0) (v40 z0))
  have v42 := fun z0 : M => ((v38 z0) (v41 z0))
  have v43 := fun z0 : M => b793 (e16 z0) (a0)
  have v44 := fun z0 : M => ((v42 z0) (v43 z0))
  have v45 := fun z0 : M => ((v37 z0) (v44 z0))
  have v46 := fun z0 : M => ((v34 z0) (v45 z0))
  have v47 := fun z0 : M => p799 (e15 z0) (e16 z0) (e0)
  have v48 := fun z0 : M => p365 (e48 z0) (e49 z0) (e31 z0) (e20 z0) (e21 z0) (v29 z0) (v46 z0) (v47 z0)
  have v49 := p741 (fun _ : Nat => a0) (fun w1 : M => (a1)) (fun w0 : M => (e50 w0)) (fun w1 : M => (e24)) (fun w1 : M => (e51)) (fun w1 : M => (e48 w1)) (fun w1 : M => (e52 w1)) certificate ((fun w0 : M => (fun w1 : M => v4 w0))) ((fun w0 : M => (fun w1 : M => v9 w0))) ((fun w0 : M => (fun w1 : M => v14 w0 w1))) ((fun w0 : M => (fun w1 : M => v19 w0 w1))) ((fun w1 : M => v28)) ((fun w1 : M => v48 w1)) 0
  exact v49
-- Actual MMB 827 mulcom
theorem p827 (a0 : M) (a1 : M)  : (t10 (t45 (a0) (a1)) (t45 (a1) (a0))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a1))
  let e1 (u0 : M) : M := (t45 (a0) u0)
  let e2  : M := (t45 (a0) (a1))
  let e3 (u0 : M) : M := (t45 u0 (a0))
  let e4  : M := (t45 (a1) (a0))
  let e5  : M := (t28)
  let e6 (u0 : M) : Prop := (t10 u0 (e5))
  let e7  : M := (t45 (a0) (e5))
  let e8  : M := (t45 (e5) (a0))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e10 (u0 : M) : M := (t45 (a0) u0)
  let e11 (u0 : M) : M := (t45 u0 (a0))
  let e12 (u0 : M) : M := (t29 u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 (e12 u1))
  let e14 (u0 : M) : M := (t45 (a0) (e12 u0))
  let e15 (u0 : M) : M := (t45 (e12 u0) (a0))
  let e16  : Prop := (t10 (e7) (e5))
  let e17  : Prop := (t10 (e8) (e5))
  let e18  : Prop := (t10 (e7) (e8))
  let e19  : Prop := (t0 (e17) (e18))
  let e20 (u0 : M) : Prop := (t10 (e10 u0) (e11 u0))
  let e21 (u0 : M) : M := (t44 (e10 u0) (a0))
  let e22 (u0 : M) : M := (t44 (e11 u0) (a0))
  let e23 (u0 : M) : Prop := (t10 (e1 u0) (e3 u0))
  let e24  : Prop := (t10 (e2) (e4))
  let e25 (u0 : M) : Prop := (t10 (e14 u0) (e15 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => a0) 1 (fun v => e23 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.fvar 0)])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p805 (a0) z0 (a1)
  have v1 := fun z0 : M => p803 z0 (a1) (a0)
  have v2 := fun z0 : M => p350 (e0 z0) (e1 z0) (e2) (e3 z0) (e4) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p805 (a0) z0 (e5)
  have v4 := fun z0 : M => p803 z0 (e5) (a0)
  have v5 := fun z0 : M => p350 (e6 z0) (e1 z0) (e7) (e3 z0) (e8) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p805 (a0) z0 z1
  have v7 := fun z0 : M => fun z1 : M => p803 z0 z1 (a0)
  have v8 := fun z0 : M => fun z1 : M => p350 (e9 z0 z1) (e1 z0) (e10 z1) (e3 z0) (e11 z1) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p805 (a0) z0 (e12 z1)
  have v10 := fun z0 : M => fun z1 : M => p803 z0 (e12 z1) (a0)
  have v11 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e1 z0) (e14 z1) (e3 z0) (e15 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := p344 (e7) (e5) (e8)
  have v13 := b794 (a0)
  have v14 := ((v12) (v13))
  have v15 := p824 (a0)
  have v16 := ((v14) (v15))
  have v17 := fun z0 : M => b795 (a0) z0
  have v18 := fun z0 : M => p826 z0 (a0)
  have v19 := fun z0 : M => p799 (e10 z0) (e11 z0) (a0)
  have v20 := fun z0 : M => p365 (e20 z0) (e21 z0) (e22 z0) (e14 z0) (e15 z0) (v17 z0) (v18 z0) (v19 z0)
  have v21 := p741 (fun _ : Nat => a0) (fun w1 : M => (a1)) (fun w0 : M => (e23 w0)) (fun w1 : M => (e18)) (fun w1 : M => (e24)) (fun w1 : M => (e20 w1)) (fun w1 : M => (e25 w1)) certificate ((fun w0 : M => (fun w1 : M => v2 w0))) ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v8 w0 w1))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w1 : M => v16)) ((fun w1 : M => v20 w1)) 0
  exact v21
-- Actual MMB 828 mul12
theorem p828 (a0 : M)  : (t10 (t45 (a0) (t30)) (a0)) := by
  let e1  : M := (t45 (a0) ((show M from (t30))))
  let e2  : M := (t28)
  let e3  : M := (t45 (a0) (e2))
  let e4  : M := (t44 (e3) (a0))
  let e5  : Prop := (t10 (e1) (e4))
  have v0 := p342 (e1) (e4) (a0)
  have v1 := b795 (a0) (e2)
  have v2 : (e5) := (show (e5) from v1)
  have v3 := ((v0) (v2))
  have v4 := p342 (e4) ((show M from (t44 (e2) (a0)))) (a0)
  have v5 := p799 (e3) (e2) (a0)
  have v6 := b794 (a0)
  have v7 := ((v5) (v6))
  have v8 := ((v4) (v7))
  have v9 := p809 (a0)
  have v10 := ((v8) (v9))
  have v11 := ((v3) (v10))
  exact v11
-- Actual MMB 829 mul11
theorem p829 (a0 : M)  : (t10 (t45 (t30) (a0)) (a0)) := by
  let e0  : M := (t30)
  let e1  : M := (t45 (e0) (a0))
  let e2  : M := (t45 (a0) (e0))
  let e4  : Prop := (t10 (e2) (a0))
  let e5  : Prop := (t10 (e1) (a0))
  have v0 := p342 (e1) (e2) (a0)
  have v1 := p827 (e0) (a0)
  have v2 := b3 ((show Prop from (t10 (e1) (e2)))) ((show Prop from (t0 (e4) (e5)))) (v0) (v1)
  have v3 := p828 (a0)
  have v4 := b3 (e4) (e5) (v2) (v3)
  exact v4
-- Actual MMB 830 mul22
theorem p830 (a0 : M)  : (t10 (t45 (a0) (t31)) (t44 (a0) (a0))) := by
  let e1  : M := (t45 (a0) ((show M from (t31))))
  let e2  : M := (t30)
  let e3  : M := (t45 (a0) (e2))
  let e4  : M := (t44 (e3) (a0))
  let e6  : Prop := (t10 (e1) (e4))
  have v0 := p342 (e1) (e4) ((show M from (t44 (a0) (a0))))
  have v1 := b795 (a0) (e2)
  have v2 : (e6) := (show (e6) from v1)
  have v3 := ((v0) (v2))
  have v4 := p799 (e3) (a0) (a0)
  have v5 := p828 (a0)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  exact v7
-- Actual MMB 831 mul21
theorem p831 (a0 : M)  : (t10 (t45 (t31) (a0)) (t44 (a0) (a0))) := by
  let e0  : M := (t31)
  let e1  : M := (t45 (e0) (a0))
  let e2  : M := (t45 (a0) (e0))
  let e3  : M := (t44 (a0) (a0))
  let e5  : Prop := (t10 (e2) (e3))
  let e6  : Prop := (t10 (e1) (e3))
  have v0 := p342 (e1) (e2) (e3)
  have v1 := p827 (e0) (a0)
  have v2 := b3 ((show Prop from (t10 (e1) (e2)))) ((show Prop from (t0 (e5) (e6)))) (v0) (v1)
  have v3 := p830 (a0)
  have v4 := b3 (e5) (e6) (v2) (v3)
  exact v4
-- Actual MMB 832 muladd
theorem p832 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t45 (a0) (t44 (a1) (a2))) (t44 (t45 (a0) (a1)) (t45 (a0) (a2)))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a2))
  let e1 (u0 : M) : M := (t44 (a1) u0)
  let e2  : M := (t44 (a1) (a2))
  let e3  : M := (t45 (a0) (a1))
  let e4 (u0 : M) : M := (t45 (a0) u0)
  let e5  : M := (t45 (a0) (a2))
  let e6 (u0 : M) : M := (t45 (a0) (e1 u0))
  let e7  : M := (t45 (a0) (e2))
  let e8 (u0 : M) : M := (t44 (e3) (e4 u0))
  let e9  : M := (t44 (e3) (e5))
  let e10  : M := (t28)
  let e11 (u0 : M) : Prop := (t10 u0 (e10))
  let e12  : M := (t44 (a1) (e10))
  let e13  : M := (t45 (a0) (e10))
  let e14  : M := (t45 (a0) (e12))
  let e15  : M := (t44 (e3) (e13))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e17 (u0 : M) : M := (t44 (a1) u0)
  let e18 (u0 : M) : M := (t45 (a0) u0)
  let e19 (u0 : M) : M := (t45 (a0) (e17 u0))
  let e20 (u0 : M) : M := (t44 (e3) (e18 u0))
  let e21 (u0 : M) : M := (t29 u0)
  let e22 (u0 : M) (u1 : M) : Prop := (t10 u0 (e21 u1))
  let e23 (u0 : M) : M := (t44 (a1) (e21 u0))
  let e24 (u0 : M) : M := (t45 (a0) (e21 u0))
  let e25 (u0 : M) : M := (t45 (a0) (e23 u0))
  let e26 (u0 : M) : M := (t44 (e3) (e24 u0))
  let e27  : Prop := (t10 (e12) (a1))
  let e28  : Prop := (t10 (e14) (e3))
  let e29  : Prop := (t10 (e15) (e3))
  let e30  : Prop := (t10 (e14) (e15))
  let e31  : Prop := (t0 (e29) (e30))
  let e32  : M := (t44 (e3) (e10))
  let e33  : Prop := (t10 (e13) (e10))
  let e34  : Prop := (t10 (e15) (e32))
  let e35  : Prop := (t10 (e32) (e3))
  let e36  : Prop := (t0 (e35) (e29))
  let e37 (u0 : M) : M := (t29 (e17 u0))
  let e38 (u0 : M) : M := (t45 (a0) (e37 u0))
  let e39 (u0 : M) : M := (t44 (e19 u0) (a0))
  let e40 (u0 : M) : Prop := (t10 (e23 u0) (e37 u0))
  let e41 (u0 : M) : Prop := (t10 (e25 u0) (e38 u0))
  let e42 (u0 : M) : Prop := (t10 (e38 u0) (e39 u0))
  let e43 (u0 : M) : Prop := (t10 (e25 u0) (e39 u0))
  let e44 (u0 : M) : Prop := (t0 (e42 u0) (e43 u0))
  let e45 (u0 : M) : M := (t44 (e18 u0) (a0))
  let e46 (u0 : M) : M := (t44 (e3) (e45 u0))
  let e47 (u0 : M) : M := (t44 (e20 u0) (a0))
  let e48 (u0 : M) : Prop := (t10 (e24 u0) (e45 u0))
  let e49 (u0 : M) : Prop := (t10 (e26 u0) (e46 u0))
  let e50 (u0 : M) : Prop := (t10 (e47 u0) (e46 u0))
  let e51 (u0 : M) : Prop := (t10 (e26 u0) (e47 u0))
  let e52 (u0 : M) : Prop := (t0 (e50 u0) (e51 u0))
  let e53 (u0 : M) : Prop := (t10 (e19 u0) (e20 u0))
  let e54 (u0 : M) : Prop := (t10 (e6 u0) (e8 u0))
  let e55  : Prop := (t10 (e7) (e9))
  let e56 (u0 : M) : Prop := (t10 (e25 u0) (e26 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e54 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 1), (Semiterm.bvar 0)])]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.fvar 1)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)])])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p801 (a1) z0 (a2)
  have v1 := fun z0 : M => p804 (e0 z0) (a0) (e1 z0) (e2) (v0 z0)
  have v2 := fun z0 : M => p805 (a0) z0 (a2)
  have v3 := fun z0 : M => p800 (e0 z0) (e3) (e4 z0) (e5) (v2 z0)
  have v4 := fun z0 : M => p350 (e0 z0) (e6 z0) (e7) (e8 z0) (e9) (v1 z0) (v3 z0)
  have v5 := fun z0 : M => p801 (a1) z0 (e10)
  have v6 := fun z0 : M => p804 (e11 z0) (a0) (e1 z0) (e12) (v5 z0)
  have v7 := fun z0 : M => p805 (a0) z0 (e10)
  have v8 := fun z0 : M => p800 (e11 z0) (e3) (e4 z0) (e13) (v7 z0)
  have v9 := fun z0 : M => p350 (e11 z0) (e6 z0) (e14) (e8 z0) (e15) (v6 z0) (v8 z0)
  have v10 := fun z0 : M => fun z1 : M => p801 (a1) z0 z1
  have v11 := fun z0 : M => fun z1 : M => p804 (e16 z0 z1) (a0) (e1 z0) (e17 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p805 (a0) z0 z1
  have v13 := fun z0 : M => fun z1 : M => p800 (e16 z0 z1) (e3) (e4 z0) (e18 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p350 (e16 z0 z1) (e6 z0) (e19 z1) (e8 z0) (e20 z1) (v11 z0 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p801 (a1) z0 (e21 z1)
  have v16 := fun z0 : M => fun z1 : M => p804 (e22 z0 z1) (a0) (e1 z0) (e23 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p805 (a0) z0 (e21 z1)
  have v18 := fun z0 : M => fun z1 : M => p800 (e22 z0 z1) (e3) (e4 z0) (e24 z1) (v17 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p350 (e22 z0 z1) (e6 z0) (e25 z1) (e8 z0) (e26 z1) (v16 z0 z1) (v18 z0 z1)
  have v20 := p344 (e14) (e3) (e15)
  have v21 := p805 (a0) (e12) (a1)
  have v22 := b792 (a1)
  have v23 := ((v21) (v22))
  have v24 := ((v20) (v23))
  have v25 := p342 (e15) (e32) (e3)
  have v26 := p801 (e3) (e13) (e10)
  have v27 := b794 (a0)
  have v28 := ((v26) (v27))
  have v29 := ((v25) (v28))
  have v30 := b792 (e3)
  have v31 := ((v29) (v30))
  have v32 := ((v24) (v31))
  have v33 := fun z0 : M => p342 (e25 z0) (e38 z0) (e39 z0)
  have v34 := fun z0 : M => p805 (a0) (e23 z0) (e37 z0)
  have v35 := fun z0 : M => b793 (a1) z0
  have v36 := fun z0 : M => ((v34 z0) (v35 z0))
  have v37 := fun z0 : M => ((v33 z0) (v36 z0))
  have v38 := fun z0 : M => b795 (a0) (e17 z0)
  have v39 := fun z0 : M => ((v37 z0) (v38 z0))
  have v40 := fun z0 : M => p344 (e26 z0) (e46 z0) (e47 z0)
  have v41 := fun z0 : M => p801 (e3) (e24 z0) (e45 z0)
  have v42 := fun z0 : M => b795 (a0) z0
  have v43 := fun z0 : M => ((v41 z0) (v42 z0))
  have v44 := fun z0 : M => ((v40 z0) (v43 z0))
  have v45 := fun z0 : M => p817 (e3) (e18 z0) (a0)
  have v46 := fun z0 : M => ((v44 z0) (v45 z0))
  have v47 := fun z0 : M => p799 (e19 z0) (e20 z0) (a0)
  have v48 := fun z0 : M => p365 (e53 z0) (e39 z0) (e47 z0) (e25 z0) (e26 z0) (v39 z0) (v46 z0) (v47 z0)
  have v49 := p741 (fun i : Nat => if i=0 then a0 else a1) (fun w1 : M => (a2)) (fun w0 : M => (e54 w0)) (fun w1 : M => (e30)) (fun w1 : M => (e55)) (fun w1 : M => (e53 w1)) (fun w1 : M => (e56 w1)) certificate ((fun w0 : M => (fun w1 : M => v4 w0))) ((fun w0 : M => (fun w1 : M => v9 w0))) ((fun w0 : M => (fun w1 : M => v14 w0 w1))) ((fun w0 : M => (fun w1 : M => v19 w0 w1))) ((fun w1 : M => v32)) ((fun w1 : M => v48 w1)) 0
  exact v49
-- Actual MMB 833 addmul
theorem p833 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t45 (t44 (a0) (a1)) (a2)) (t44 (t45 (a0) (a2)) (t45 (a1) (a2)))) := by
  let e0  : M := (t44 (a0) (a1))
  let e2  : M := (t45 (a2) (e0))
  let e3  : M := (t45 (a0) (a2))
  let e4  : M := (t45 (a1) (a2))
  let e5  : M := (t44 (e3) (e4))
  let e10  : M := (t45 (a2) (a0))
  let e11  : M := (t45 (a2) (a1))
  have v0 := p342 ((show M from (t45 (e0) (a2)))) (e2) (e5)
  have v1 := p827 (e0) (a2)
  have v2 := ((v0) (v1))
  have v3 := p342 (e2) ((show M from (t44 (e10) (e11)))) (e5)
  have v4 := p832 (a2) (a0) (a1)
  have v5 := ((v3) (v4))
  have v6 := b790 (e10) (e3) (e11) (e4)
  have v7 := p827 (a2) (a0)
  have v8 := ((v6) (v7))
  have v9 := p827 (a2) (a1)
  have v10 := ((v8) (v9))
  have v11 := ((v5) (v10))
  have v12 := ((v2) (v11))
  exact v12
-- Actual MMB 834 mulass
theorem p834 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t45 (t45 (a0) (a1)) (a2)) (t45 (a0) (t45 (a1) (a2)))) := by
  let e0  : M := (t45 (a0) (a1))
  let e1 (u0 : M) : Prop := (t10 u0 (a2))
  let e2 (u0 : M) : M := (t45 (a1) u0)
  let e3  : M := (t45 (a1) (a2))
  let e4 (u0 : M) : M := (t45 (e0) u0)
  let e5  : M := (t45 (e0) (a2))
  let e6 (u0 : M) : M := (t45 (a0) (e2 u0))
  let e7  : M := (t45 (a0) (e3))
  let e8  : M := (t28)
  let e9 (u0 : M) : Prop := (t10 u0 (e8))
  let e10  : M := (t45 (a1) (e8))
  let e11  : M := (t45 (e0) (e8))
  let e12  : M := (t45 (a0) (e10))
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e14 (u0 : M) : M := (t45 (a1) u0)
  let e15 (u0 : M) : M := (t45 (e0) u0)
  let e16 (u0 : M) : M := (t45 (a0) (e14 u0))
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) : M := (t45 (a1) (e17 u0))
  let e20 (u0 : M) : M := (t45 (e0) (e17 u0))
  let e21 (u0 : M) : M := (t45 (a0) (e19 u0))
  let e22  : Prop := (t10 (e11) (e8))
  let e23  : Prop := (t10 (e12) (e8))
  let e24  : Prop := (t10 (e11) (e12))
  let e25  : Prop := (t0 (e23) (e24))
  let e26  : M := (t45 (a0) (e8))
  let e27  : Prop := (t10 (e10) (e8))
  let e28  : Prop := (t10 (e12) (e26))
  let e29  : Prop := (t10 (e26) (e8))
  let e30  : Prop := (t0 (e29) (e23))
  let e31 (u0 : M) : M := (t44 (e14 u0) (a1))
  let e32 (u0 : M) : M := (t45 (a0) (e31 u0))
  let e33 (u0 : M) : M := (t44 (e16 u0) (e0))
  let e34 (u0 : M) : Prop := (t10 (e19 u0) (e31 u0))
  let e35 (u0 : M) : Prop := (t10 (e21 u0) (e32 u0))
  let e36 (u0 : M) : Prop := (t10 (e32 u0) (e33 u0))
  let e37 (u0 : M) : Prop := (t10 (e21 u0) (e33 u0))
  let e38 (u0 : M) : Prop := (t0 (e36 u0) (e37 u0))
  let e39 (u0 : M) : Prop := (t10 (e15 u0) (e16 u0))
  let e40 (u0 : M) : M := (t44 (e15 u0) (e0))
  let e41 (u0 : M) : Prop := (t10 (e4 u0) (e6 u0))
  let e42  : Prop := (t10 (e5) (e7))
  let e43 (u0 : M) : Prop := (t10 (e20 u0) (e21 u0))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e41 (v 0)) := {
    formula := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.fvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 1), (Semiterm.bvar 0)])])])
    correct := by intro v; classical
      simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,t0,t1,t2,t3,t8,t9,t10,t13,t28,t29,t44,t45]
  }
  have v0 := fun z0 : M => p805 (e0) z0 (a2)
  have v1 := fun z0 : M => p805 (a1) z0 (a2)
  have v2 := fun z0 : M => p804 (e1 z0) (a0) (e2 z0) (e3) (v1 z0)
  have v3 := fun z0 : M => p350 (e1 z0) (e4 z0) (e5) (e6 z0) (e7) (v0 z0) (v2 z0)
  have v4 := fun z0 : M => p805 (e0) z0 (e8)
  have v5 := fun z0 : M => p805 (a1) z0 (e8)
  have v6 := fun z0 : M => p804 (e9 z0) (a0) (e2 z0) (e10) (v5 z0)
  have v7 := fun z0 : M => p350 (e9 z0) (e4 z0) (e11) (e6 z0) (e12) (v4 z0) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p805 (e0) z0 z1
  have v9 := fun z0 : M => fun z1 : M => p805 (a1) z0 z1
  have v10 := fun z0 : M => fun z1 : M => p804 (e13 z0 z1) (a0) (e2 z0) (e14 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p350 (e13 z0 z1) (e4 z0) (e15 z1) (e6 z0) (e16 z1) (v8 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p805 (e0) z0 (e17 z1)
  have v13 := fun z0 : M => fun z1 : M => p805 (a1) z0 (e17 z1)
  have v14 := fun z0 : M => fun z1 : M => p804 (e18 z0 z1) (a0) (e2 z0) (e19 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p350 (e18 z0 z1) (e4 z0) (e20 z1) (e6 z0) (e21 z1) (v12 z0 z1) (v14 z0 z1)
  have v16 := p344 (e11) (e8) (e12)
  have v17 := b794 (e0)
  have v18 := ((v16) (v17))
  have v19 := p342 (e12) (e26) (e8)
  have v20 := p805 (a0) (e10) (e8)
  have v21 := b794 (a1)
  have v22 := ((v20) (v21))
  have v23 := ((v19) (v22))
  have v24 := b794 (a0)
  have v25 := ((v23) (v24))
  have v26 := ((v18) (v25))
  have v27 := fun z0 : M => b795 (e0) z0
  have v28 := fun z0 : M => p342 (e21 z0) (e32 z0) (e33 z0)
  have v29 := fun z0 : M => p805 (a0) (e19 z0) (e31 z0)
  have v30 := fun z0 : M => b795 (a1) z0
  have v31 := fun z0 : M => ((v29 z0) (v30 z0))
  have v32 := fun z0 : M => ((v28 z0) (v31 z0))
  have v33 := fun z0 : M => p832 (a0) (e14 z0) (a1)
  have v34 := fun z0 : M => ((v32 z0) (v33 z0))
  have v35 := fun z0 : M => p799 (e15 z0) (e16 z0) (e0)
  have v36 := fun z0 : M => p365 (e39 z0) (e40 z0) (e33 z0) (e20 z0) (e21 z0) (v27 z0) (v34 z0) (v35 z0)
  have v37 := p741 (fun i : Nat => if i=0 then a0 else a1) (fun w1 : M => (a2)) (fun w0 : M => (e41 w0)) (fun w1 : M => (e24)) (fun w1 : M => (e42)) (fun w1 : M => (e39 w1)) (fun w1 : M => (e43 w1)) certificate ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v26)) ((fun w1 : M => v36 w1)) 0
  exact v37
-- Actual MMB 835 mullass
theorem p836 (a0 : M) (a1 : M) (a2 : M)  : (t10 (t45 (t45 (a0) (a1)) (a2)) (t45 (t45 (a0) (a2)) (a1))) := by
  let e2  : M := (t45 (a1) (a2))
  let e3  : M := (t45 (a0) (e2))
  let e5  : M := (t45 ((show M from (t45 (a0) (a2)))) (a1))
  let e10  : M := (t45 (a2) (a1))
  have v0 := p342 ((show M from (t45 ((show M from (t45 (a0) (a1)))) (a2)))) (e3) (e5)
  have v1 := p834 (a0) (a1) (a2)
  have v2 := ((v0) (v1))
  have v3 := p344 (e3) ((show M from (t45 (a0) (e10)))) (e5)
  have v4 := p805 (a0) (e2) (e10)
  have v5 := p827 (a1) (a2)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  have v8 := p834 (a0) (a2) (a1)
  have v9 := ((v7) (v8))
  have v10 := ((v2) (v9))
  exact v10
-- Actual MMB 837 subeqd
theorem p837 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) (h1 : (t0 (a0) (t10 (a3) (a4)))) : (t0 (a0) (t10 (t46 (a1) (a3)) (t46 (a2) (a4)))) := by
  let e0 (u0 : M) : M := (t44 (a3) u0)
  let e1 (u0 : M) : M := (t44 (a4) u0)
  let e2 (u0 : M) : Prop := (t10 (e0 u0) (a1))
  let e3 (u0 : M) : Prop := (t10 (e1 u0) (a2))
  let e9  : Prop := (t0 (a0) ((show Prop from (t10 ((show M from (t46 (a1) (a3)))) ((show M from (t46 (a2) (a4))))))))
  have v0 := fun z0 : M => p798 (a0) (a3) (a4) z0 (h1)
  have v1 := fun z0 : M => p350 (a0) (e0 z0) (e1 z0) (a1) (a2) (v0 z0) (h0)
  have v2 := p584 (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v1 w1))
  have v3 := p748 (a0) ((show (M → Prop) from (t15 (fun x0_0 : M => (e2 x0_0))))) ((show (M → Prop) from (t15 (fun x0_0 : M => (e3 x0_0))))) (v2)
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 838 subeq
theorem p839 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) : (t0 (a0) (t10 (t46 (a1) (a3)) (t46 (a2) (a3)))) := by
  have v0 := p354 (a0) (a3)
  have v1 := p837 (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 840 subeq1
theorem p840 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a0) (a1)) (t10 (t46 (a0) (a2)) (t46 (a1) (a2)))) := by
  let e0  : Prop := (t10 (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p839 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 841 subeq2d
theorem p841 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a2) (a3)))) : (t0 (a0) (t10 (t46 (a1) (a2)) (t46 (a1) (a3)))) := by
  have v0 := p354 (a0) (a1)
  have v1 := p837 (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 842 subeq2
theorem p842 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a1) (a2)) (t10 (t46 (a0) (a1)) (t46 (a0) (a2)))) := by
  let e0  : Prop := (t10 (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p841 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 843 eqsub2
theorem p843 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (t44 (a0) (a1)) (a2)) (t10 (t46 (a2) (a0)) (a1))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2 (u0 : M) : M := (t44 (a0) u0)
  let e3 (u0 : M) : Prop := (t10 (e1 u0) (a2))
  let e4 (u0 : M) : Prop := (t10 (e2 u0) (a2))
  let e5  : M := (t44 (a0) (a1))
  let e6  : Prop := (t10 (e5) (a2))
  let e7 (u0 : M) : Prop := (t10 (e2 u0) (e5))
  let e8 (u0 : M) : Prop := (t10 u0 (a1))
  let e9  : (M → Prop) := (t15 (fun x0_0 : M => (e3 x0_0)))
  let e10 (u0 : M) : Prop := (t16 u0 (e9))
  let e13  : Prop := (t0 (e6) ((show Prop from (t10 ((show M from (t46 (a2) (a0)))) (a1)))))
  have v0 := fun z0 : M => fun z1 : M => p801 (a0) z0 z1
  have v1 := fun z0 : M => fun z1 : M => p348 (e0 z0 z1) (e1 z0) (e2 z1) (a2) (v0 z0 z1)
  have v2 := fun z0 : M => p593 z0 (fun w0 : M => (e3 w0)) (e4 z0) ((fun w0 : M => v1 w0 z0))
  have v3 := fun z0 : M => p822 (a0) z0 (a1)
  have v4 := fun z0 : M => p347 (e2 z0) (e5) (a2)
  have v5 := fun z0 : M => p144 (e6) (e7 z0) (e4 z0) (v4 z0)
  have v6 := fun z0 : M => p159 (e6) (e4 z0) (e7 z0) (e8 z0) (v3 z0) (v5 z0)
  have v7 := fun z0 : M => p157 (e6) (e10 z0) (e4 z0) (e8 z0) (v2 z0) (v6 z0)
  have v8 := p750 (e9) (e6) (a1) ((fun w3 : M => v7 w3))
  have v9 : (e13) := (show (e13) from v8)
  exact v9
-- Actual MMB 844 eqsub1
theorem p844 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (t44 (a0) (a1)) (a2)) (t10 (t46 (a2) (a1)) (a0))) := by
  let e0  : M := (t44 (a0) (a1))
  let e1  : M := (t44 (a1) (a0))
  let e3  : Prop := (t10 (e0) (a2))
  let e4  : Prop := (t10 (e1) (a2))
  have v0 := p346 (e0) (e1) (a2)
  have v1 := p816 (a0) (a1)
  have v2 := b3 ((show Prop from (t10 (e0) (e1)))) ((show Prop from (t3 (e3) (e4)))) (v0) (v1)
  have v3 := p843 (a1) (a0) (a2)
  have v4 := p155 (e3) (e4) ((show Prop from (t10 ((show M from (t46 (a2) (a1)))) (a0)))) (v2) (v3)
  exact v4
-- Actual MMB 845 pncan
theorem p845 (a0 : M) (a1 : M)  : (t10 (t46 (t44 (a0) (a1)) (a1)) (a0)) := by
  let e0  : M := (t44 (a0) (a1))
  have v0 := p844 (a0) (a1) (e0)
  have v1 := p340 (e0)
  have v2 := b3 ((show Prop from (t10 (e0) (e0)))) ((show Prop from (t10 ((show M from (t46 (e0) (a1)))) (a0)))) (v0) (v1)
  exact v2
-- Actual MMB 846 pncan2
theorem p846 (a0 : M) (a1 : M)  : (t10 (t46 (t44 (a0) (a1)) (a0)) (a1)) := by
  let e0  : M := (t44 (a0) (a1))
  have v0 := p843 (a0) (a1) (e0)
  have v1 := p340 (e0)
  have v2 := b3 ((show Prop from (t10 (e0) (e0)))) ((show Prop from (t10 ((show M from (t46 (e0) (a0)))) (a1)))) (v0) (v1)
  exact v2
-- Actual MMB 847 sub02
theorem p847 (a0 : M)  : (t10 (t46 (a0) (t28)) (a0)) := by
  let e0  : M := (t28)
  have v0 := p844 (a0) (e0) (a0)
  have v1 := b792 (a0)
  have v2 := b3 ((show Prop from (t10 ((show M from (t44 (a0) (e0)))) (a0)))) ((show Prop from (t10 ((show M from (t46 (a0) (e0)))) (a0)))) (v0) (v1)
  exact v2
-- Actual MMB 848 subid
theorem p848 (a0 : M)  : (t10 (t46 (a0) (a0)) (t28)) := by
  let e0  : M := (t28)
  have v0 := p844 (e0) (a0) (a0)
  have v1 := p809 (a0)
  have v2 := b3 ((show Prop from (t10 ((show M from (t44 (e0) (a0)))) (a0)))) ((show Prop from (t10 ((show M from (t46 (a0) (a0)))) (e0)))) (v0) (v1)
  exact v2
-- Actual MMB 849 sucsub1
theorem p849 (a0 : M)  : (t10 (t46 (t29 (a0)) (t30)) (a0)) := by
  let e0  : M := (t29 (a0))
  let e1  : M := (t30)
  let e3  : M := (t44 (a0) (e1))
  have v0 := p332 ((show M from (t46 (e0) (e1)))) ((show M from (t46 (e3) (e1)))) (a0)
  have v1 := p840 (e3) (e0) (e1)
  have v2 := p813 (a0)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p845 (a0) (e1)
  have v6 := ((v4) (v5))
  exact v6
-- Actual MMB 850 leeqd
theorem p850 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) (h1 : (t0 (a0) (t10 (a3) (a4)))) : (t0 (a0) (t3 (t47 (a1) (a3)) (t47 (a2) (a4)))) := by
  let e0 (u0 : M) : M := (t44 (a1) u0)
  let e1 (u0 : M) : M := (t44 (a2) u0)
  let e2 (u0 : M) : Prop := (t10 (e0 u0) (a3))
  let e3 (u0 : M) : Prop := (t10 (e1 u0) (a4))
  let e7  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t47 (a1) (a3)))) ((show Prop from (t47 (a2) (a4))))))))
  have v0 := fun z0 : M => p798 (a0) (a1) (a2) z0 (h0)
  have v1 := fun z0 : M => p350 (a0) (e0 z0) (e1 z0) (a3) (a4) (v0 z0) (h1)
  have v2 := p379 (a0) (fun w1 : M => (e2 w1)) (fun w1 : M => (e3 w1)) ((fun w1 : M => v1 w1))
  have v3 : (e7) := (show (e7) from v2)
  exact v3
-- Actual MMB 851 leeq
theorem p851 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : (t0 (t10 (a0) (a1)) (t0 (t10 (a2) (a3)) (t3 (t47 (a0) (a2)) (t47 (a1) (a3))))) := by
  let e0  : Prop := (t10 (a0) (a1))
  let e1  : Prop := (t10 (a2) (a3))
  have v0 := p53 (e0) (e1)
  have v1 := p54 (e0) (e1)
  have v2 := p850 ((show Prop from (t2 (e0) (e1)))) (a0) (a1) (a2) (a3) (v0) (v1)
  have v3 := p84 (e0) (e1) ((show Prop from (t3 ((show Prop from (t47 (a0) (a2)))) ((show Prop from (t47 (a1) (a3))))))) (v2)
  exact v3
-- Actual MMB 852 leeq1d
theorem p852 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) : (t0 (a0) (t3 (t47 (a1) (a3)) (t47 (a2) (a3)))) := by
  have v0 := p354 (a0) (a3)
  have v1 := p850 (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 853 leeq1
theorem p853 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a0) (a1)) (t3 (t47 (a0) (a2)) (t47 (a1) (a2)))) := by
  let e0  : Prop := (t10 (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p852 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 854 leeq2d
theorem p854 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a2) (a3)))) : (t0 (a0) (t3 (t47 (a1) (a2)) (t47 (a1) (a3)))) := by
  have v0 := p354 (a0) (a1)
  have v1 := p850 (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 855 leeq2
theorem p855 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a1) (a2)) (t3 (t47 (a0) (a1)) (t47 (a0) (a2)))) := by
  let e0  : Prop := (t10 (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p854 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 856 dfle
theorem p856 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t9 (fun x1_0 : M => (t10 (t44 (a0) x1_0) (a1))))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2 (u0 : M) : M := (t44 (a0) u0)
  let e3 (u0 : M) : Prop := (t10 (e1 u0) (a1))
  let e4 (u0 : M) : Prop := (t10 (e2 u0) (a1))
  let e7  : Prop := (t3 ((show Prop from (t47 (a0) (a1)))) ((show Prop from (t9 (fun x0_0 : M => (e4 x0_0))))))
  have v0 := fun z0 : M => fun z1 : M => p801 (a0) z0 z1
  have v1 := fun z0 : M => fun z1 : M => p348 (e0 z0 z1) (e1 z0) (e2 z1) (a1) (v0 z0 z1)
  have v2 := p483 (fun w0 : M => (e3 w0)) (fun w1 : M => (e4 w1)) ((fun w0 : M => (fun w1 : M => v1 w0 w1)))
  have v3 : (e7) := (show (e7) from v2)
  exact v3
-- Actual MMB 857 leid
theorem p857 (a0 : M)  : (t47 (a0) (a0)) := by
  let e0  : M := (t28)
  let e1 (u0 : M) : Prop := (t10 u0 (e0))
  let e2 (u0 : M) : M := (t44 (a0) u0)
  let e3  : M := (t44 (a0) (e0))
  let e4 (u0 : M) : Prop := (t10 (e2 u0) (a0))
  let e5  : Prop := (t10 (e3) (a0))
  let e6  : Prop := (t47 (a0) (a0))
  let e7  : Prop := (t0 (e5) (e6))
  have v0 := fun z0 : M => p801 (a0) z0 (e0)
  have v1 := fun z0 : M => p348 (e1 z0) (e2 z0) (e3) (a0) (v0 z0)
  have v2 := p445 (e0) (fun w0 : M => (e4 w0)) (e5) ((fun w0 : M => v1 w0))
  have v3 : (e7) := (show (e7) from v2)
  have v4 := b792 (a0)
  have v5 := b3 (e5) (e6) (v3) (v4)
  exact v5
-- Actual MMB 858 eqle
theorem p858 (a0 : M) (a1 : M)  : (t0 (t10 (a0) (a1)) (t47 (a0) (a1))) := by
  have v0 := p857 (a0)
  have v1 := p855 (a0) (a0) (a1)
  have v2 := p121 ((show Prop from (t10 (a0) (a1)))) ((show Prop from (t47 (a0) (a0)))) ((show Prop from (t47 (a0) (a1)))) (v0) (v1)
  exact v2
-- Actual MMB 859 eqler
theorem p859 (a0 : M) (a1 : M)  : (t0 (t10 (a0) (a1)) (t47 (a1) (a0))) := by
  have v0 := p858 (a1) (a0)
  have v1 := p341 (a0) (a1)
  have v2 := p10 ((show Prop from (t10 (a0) (a1)))) ((show Prop from (t10 (a1) (a0)))) ((show Prop from (t47 (a1) (a0)))) (v0) (v1)
  exact v2
-- Actual MMB 860 pncan3
theorem p860 (a0 : M) (a1 : M)  : (t0 (t47 (a0) (a1)) (t10 (t44 (a0) (t46 (a1) (a0))) (a1))) := by
  let e0 (u0 : M) : M := (t44 (a0) u0)
  let e1 (u0 : M) : M := (t46 (e0 u0) (a0))
  let e2 (u0 : M) : Prop := (t10 (e1 u0) u0)
  let e3 (u0 : M) : M := (t44 (a0) (e1 u0))
  let e4 (u0 : M) : Prop := (t10 (e3 u0) (e0 u0))
  let e5 (u0 : M) : Prop := (t10 (e0 u0) (a1))
  let e6  : M := (t46 (a1) (a0))
  let e7  : M := (t44 (a0) (e6))
  let e8  : Prop := (t10 (e7) (a1))
  let e10  : Prop := (t0 ((show Prop from (t47 (a0) (a1)))) (e8))
  have v0 := fun z0 : M => p801 (a0) (e1 z0) z0
  have v1 := fun z0 : M => p846 (a0) z0
  have v2 := fun z0 : M => b3 (e2 z0) (e4 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p840 (e0 z0) (a1) (a0)
  have v4 := fun z0 : M => p800 (e5 z0) (a0) (e1 z0) (e6) (v3 z0)
  have v5 := fun z0 : M => p8 (e5 z0)
  have v6 := fun z0 : M => p350 (e5 z0) (e3 z0) (e7) (e0 z0) (a1) (v4 z0) (v5 z0)
  have v7 := fun z0 : M => p121 (e5 z0) (e4 z0) (e8) (v2 z0) (v6 z0)
  have v8 := p339 (fun w0 : M => (e5 w0)) (e8) ((fun w0 : M => v7 w0))
  have v9 : (e10) := (show (e10) from v8)
  exact v9
-- Actual MMB 861 npcan
theorem p861 (a0 : M) (a1 : M)  : (t0 (t47 (a1) (a0)) (t10 (t44 (t46 (a0) (a1)) (a1)) (a0))) := by
  let e0  : M := (t46 (a0) (a1))
  have v0 := p816 (e0) (a1)
  have v1 := p860 (a1) (a0)
  have v2 := p360 ((show Prop from (t47 (a1) (a0)))) ((show M from (t44 (e0) (a1)))) ((show M from (t44 (a1) (e0)))) (a0) (v0) (v1)
  exact v2
-- Actual MMB 862 subadd
theorem p865 (a0 : M) (a1 : M)  : (t47 (a0) (t44 (a0) (a1))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a1))
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2  : M := (t44 (a0) (a1))
  let e3 (u0 : M) : Prop := (t10 (e1 u0) (e2))
  let e4  : Prop := (t10 (e2) (e2))
  let e5  : Prop := (t47 (a0) (e2))
  let e6  : Prop := (t0 (e4) (e5))
  have v0 := fun z0 : M => p801 (a0) z0 (a1)
  have v1 := fun z0 : M => p348 (e0 z0) (e1 z0) (e2) (e2) (v0 z0)
  have v2 := p445 (a1) (fun w0 : M => (e3 w0)) (e4) ((fun w0 : M => v1 w0))
  have v3 : (e6) := (show (e6) from v2)
  have v4 := p340 (e2)
  have v5 := b3 (e4) (e5) (v3) (v4)
  exact v5
-- Actual MMB 866 leaddid2
theorem p866 (a0 : M) (a1 : M)  : (t47 (a0) (t44 (a1) (a0))) := by
  let e0  : M := (t44 (a0) (a1))
  let e1  : M := (t44 (a1) (a0))
  let e3  : Prop := (t10 (e0) (e1))
  let e4  : Prop := (t47 (a0) (e0))
  let e5  : Prop := (t47 (a0) (e1))
  let e6  : Prop := (t3 (e4) (e5))
  have v0 := p851 (a0) (a0) (e0) (e1)
  have v1 := p340 (a0)
  have v2 := b3 ((show Prop from (t10 (a0) (a0)))) ((show Prop from (t0 (e3) (e6)))) (v0) (v1)
  have v3 := p816 (a0) (a1)
  have v4 := b3 (e3) (e6) (v2) (v3)
  have v5 := p865 (a0) (a1)
  have v6 := p117 (e4) (e5) (v4) (v5)
  exact v6
-- Actual MMB 867 lesucid
theorem p867 (a0 : M)  : (t47 (a0) (t29 (a0))) := by
  let e0  : M := (t30)
  let e1  : M := (t44 (a0) (e0))
  let e2  : M := (t29 (a0))
  let e4  : Prop := (t47 (a0) (e1))
  let e5  : Prop := (t47 (a0) (e2))
  have v0 := p855 (a0) (e1) (e2)
  have v1 := p813 (a0)
  have v2 := b3 ((show Prop from (t10 (e1) (e2)))) ((show Prop from (t3 (e4) (e5)))) (v0) (v1)
  have v3 := p865 (a0) (e0)
  have v4 := p117 (e4) (e5) (v2) (v3)
  exact v4
-- Actual MMB 868 le01
theorem p868 (a0 : M)  : (t47 (t28) (a0)) := by
  let e0  : M := (t28)
  let e1  : M := (t44 (a0) (e0))
  let e3  : Prop := (t47 (e0) (e1))
  let e4  : Prop := (t47 (e0) (a0))
  have v0 := p855 (e0) (e1) (a0)
  have v1 := b792 (a0)
  have v2 := b3 ((show Prop from (t10 (e1) (a0)))) ((show Prop from (t3 (e3) (e4)))) (v0) (v1)
  have v3 := p866 (e0) (a0)
  have v4 := p117 (e3) (e4) (v2) (v3)
  exact v4
-- Actual MMB 869 leadd1
theorem p869 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t47 (a0) (a1)) (t47 (t44 (a0) (a2)) (t44 (a1) (a2)))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2 (u0 : M) : Prop := (t10 (e1 u0) (a1))
  let e3  : Prop := (t9 (fun x0_0 : M => (e2 x0_0)))
  let e4  : M := (t44 (a0) (a2))
  let e5  : M := (t44 (a1) (a2))
  let e6  : Prop := (t47 (e4) (e5))
  let e8  : Prop := (t3 (e3) (e6))
  let e9  : Prop := (t3 (e0) (e6))
  let e11 (u0 : M) : M := (t44 (e1 u0) (a2))
  let e12 (u0 : M) : Prop := (t10 (e11 u0) (e5))
  let e13 (u0 : M) : M := (t44 (e4) u0)
  let e14 (u0 : M) : Prop := (t10 (e13 u0) (e5))
  let e15 (u0 : M) : Prop := (t3 (e12 u0) (e2 u0))
  let e16 (u0 : M) : Prop := (t3 (e12 u0) (e14 u0))
  let e17 (u0 : M) : Prop := (t3 (e2 u0) (e14 u0))
  let e18 (u0 : M) : Prop := (t0 (e16 u0) (e17 u0))
  let e19 (u0 : M) : Prop := (t10 (e11 u0) (e13 u0))
  have v0 := p149 (e0) (e3) (e6)
  have v1 := p856 (a0) (a1)
  have v2 := b3 ((show Prop from (t3 (e0) (e3)))) ((show Prop from (t0 (e8) (e9)))) (v0) (v1)
  have v3 := fun z0 : M => p151 (e2 z0) (e12 z0) (e14 z0)
  have v4 := fun z0 : M => p821 (e1 z0) (a1) (a2)
  have v5 := fun z0 : M => b3 (e15 z0) (e18 z0) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => p346 (e11 z0) (e13 z0) (e5)
  have v7 := fun z0 : M => p819 (a0) z0 (a2)
  have v8 := fun z0 : M => b3 (e19 z0) (e16 z0) (v6 z0) (v7 z0)
  have v9 := fun z0 : M => b3 (e16 z0) (e17 z0) (v5 z0) (v8 z0)
  have v10 := p380 (fun w0 : M => (e2 w0)) (fun w0 : M => (e14 w0)) ((fun w0 : M => v9 w0))
  have v11 : (e8) := (show (e8) from v10)
  have v12 := b3 (e8) (e9) (v2) (v11)
  exact v12
-- Actual MMB 870 leadd2
theorem p870 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t47 (a1) (a2)) (t47 (t44 (a0) (a1)) (t44 (a0) (a2)))) := by
  let e1  : M := (t44 (a1) (a0))
  let e2  : M := (t44 (a2) (a0))
  let e4  : M := (t44 (a0) (a1))
  let e5  : M := (t44 (a0) (a2))
  have v0 := p149 ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t47 (e1) (e2)))) ((show Prop from (t47 (e4) (e5))))
  have v1 := p869 (a1) (a2) (a0)
  have v2 := ((v0) (v1))
  have v3 := p851 (e1) (e4) (e2) (e5)
  have v4 := p816 (a1) (a0)
  have v5 := ((v3) (v4))
  have v6 := p816 (a2) (a0)
  have v7 := ((v5) (v6))
  have v8 := ((v2) (v7))
  exact v8
-- Actual MMB 871 lesuc
theorem p871 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t47 (t29 (a0)) (t29 (a1)))) := by
  let e1  : M := (t30)
  let e2  : M := (t44 (a0) (e1))
  let e3  : M := (t44 (a1) (e1))
  let e5  : M := (t29 (a0))
  let e6  : M := (t29 (a1))
  have v0 := p149 ((show Prop from (t47 (a0) (a1)))) ((show Prop from (t47 (e2) (e3)))) ((show Prop from (t47 (e5) (e6))))
  have v1 := p869 (a0) (a1) (e1)
  have v2 := ((v0) (v1))
  have v3 := p851 (e2) (e5) (e3) (e6)
  have v4 := p813 (a0)
  have v5 := ((v3) (v4))
  have v6 := p813 (a1)
  have v7 := ((v5) (v6))
  have v8 := ((v2) (v7))
  exact v8
-- Actual MMB 872 letrd
theorem p872 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t47 (a1) (a2)))) (h1 : (t0 (a0) (t47 (a2) (a3)))) : (t0 (a0) (t47 (a1) (a3))) := by
  let e0 (u0 : M) : M := (t44 (a1) u0)
  let e1 (u0 : M) : Prop := (t10 (e0 u0) (a2))
  let e2  : Prop := (t47 (a2) (a3))
  let e3 (u0 : M) (u1 : M) : M := (t44 u0 u1)
  let e4 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 u2 (e3 u0 u1))
  let e5 (u0 : M) : M := (t44 (a1) u0)
  let e6 (u0 : M) (u1 : M) : M := (t44 (a1) (e3 u0 u1))
  let e7 (u0 : M) : Prop := (t10 (e5 u0) (a3))
  let e8 (u0 : M) (u1 : M) : Prop := (t10 (e6 u0 u1) (a3))
  let e9  : Prop := (t47 (a1) (a3))
  let e10 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (e9))
  let e11 (u0 : M) : M := (t44 (a2) u0)
  let e12 (u0 : M) : Prop := (t10 (e11 u0) (a3))
  let e13 (u0 : M) : Prop := (t2 (a0) (e1 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t2 (e13 u0) (e12 u1))
  let e15 (u0 : M) (u1 : M) : M := (t44 (e0 u0) u1)
  let e17 (u0 : M) : Prop := (t0 (e13 u0) ((show Prop from (t0 (e2) (e9)))))
  let e18  : Prop := (t47 (a1) (a2))
  let e20  : Prop := (t0 (a0) ((show Prop from (t0 (e18) (e9)))))
  have v0 := fun z0 : M => p62 (a0) (e1 z0) (e2) (h1)
  have v1 := fun z0 : M => fun z1 : M => fun z2 : M => p801 (a1) z2 (e3 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => fun z2 : M => p348 (e4 z0 z1 z2) (e5 z2) (e6 z0 z1) (a3) (v1 z0 z1 z2)
  have v3 := fun z0 : M => fun z1 : M => p445 (e3 z0 z1) (fun w0 : M => (e7 w0)) (e8 z0 z1) ((fun w0 : M => v2 z0 z1 w0))
  have v4 : (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) from v3)
  have v5 := fun z0 : M => fun z1 : M => p817 (a1) z0 z1
  have v6 := fun z0 : M => fun z1 : M => p65 (a0) (e1 z0) (e12 z1)
  have v7 := fun z0 : M => fun z1 : M => p798 (e14 z0 z1) (e0 z0) (a2) z1 (v6 z0 z1)
  have v8 := fun z0 : M => fun z1 : M => p54 (e13 z0) (e12 z1)
  have v9 := fun z0 : M => fun z1 : M => p357 (e14 z0 z1) (e15 z0 z1) (e11 z1) (a3) (v7 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p361 (e14 z0 z1) (e6 z0 z1) (e15 z0 z1) (a3) (v5 z0 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p10 (e14 z0 z1) (e8 z0 z1) (e9) (v4 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => p425 (e13 z0) (fun w0 : M => (e12 w0)) (e9) ((fun w0 : M => v11 z0 w0))
  have v13 : (∀ z0 : M, (e17 z0)) := (show (∀ z0 : M, (e17 z0)) from v12)
  have v14 := fun z0 : M => p6 (e13 z0) (e2) (e9) (v0 z0) (v13 z0)
  have v15 := p425 (a0) (fun w0 : M => (e1 w0)) (e9) ((fun w0 : M => v14 w0))
  have v16 : (e20) := (show (e20) from v15)
  have v17 := p6 (a0) (e18) (e9) (h0) (v16)
  exact v17
-- Actual MMB 873 letr
theorem p873 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (a0) (a1)) (t0 (t47 (a1) (a2)) (t47 (a0) (a2)))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e1  : Prop := (t47 (a1) (a2))
  have v0 := p53 (e0) (e1)
  have v1 := p54 (e0) (e1)
  have v2 := p872 ((show Prop from (t2 (e0) (e1)))) (a0) (a1) (a2) (v0) (v1)
  have v3 := p84 (e0) (e1) ((show Prop from (t47 (a0) (a2)))) (v2)
  exact v3
-- Actual MMB 874 leasymd
theorem p874 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (t0 (a0) (t47 (a1) (a2)))) (h1 : (t0 (a0) (t47 (a2) (a1)))) : (t0 (a0) (t10 (a1) (a2))) := by
  let e0  : M := (t28)
  let e1 (u0 : M) : M := (t44 (a1) u0)
  let e2 (u0 : M) : Prop := (t10 (e1 u0) (a2))
  let e3 (u0 : M) : Prop := (t2 (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t10 u0 (e0))
  let e5  : M := (t44 (a1) (e0))
  let e6 (u0 : M) : Prop := (t10 (e1 u0) (e5))
  let e7 (u0 : M) : Prop := (t2 (e3 u0) (e4 u0))
  let e8 (u0 : M) : Prop := (t1 (e4 u0))
  let e9 (u0 : M) : M := (t29 u0)
  let e10 (u0 : M) (u1 : M) : Prop := (t10 u0 (e9 u1))
  let e11 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e10 u0 x0_0)))
  let e12 (u0 : M) : Prop := (t3 (e8 u0) (e11 u0))
  let e13  : Prop := (t47 (a2) (a1))
  let e14 (u0 : M) (u1 : M) : M := (t44 u0 u1)
  let e15 (u0 : M) (u1 : M) : M := (t29 (e14 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (e15 u0 u1) (e0))
  let e17  : Prop := (t10 (a1) (a2))
  let e18 (u0 : M) (u1 : M) : Prop := (t1 (e16 u0 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t2 (e3 u0) (e10 u0 u1))
  let e20 (u0 : M) : M := (t44 (a2) u0)
  let e21 (u0 : M) : Prop := (t10 (e20 u0) (a1))
  let e22 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e19 u0 u1) (e21 u2))
  let e23 (u0 : M) (u1 : M) : M := (t44 u0 u1)
  let e24 (u0 : M) (u1 : M) : M := (t44 (e1 u0) u1)
  let e25 (u0 : M) (u1 : M) : M := (t44 (a1) (e23 u0 u1))
  let e26 (u0 : M) (u1 : M) : Prop := (t10 (e24 u0 u1) (e25 u0 u1))
  let e27 (u0 : M) (u1 : M) : Prop := (t10 (e25 u0 u1) (e24 u0 u1))
  let e28 (u0 : M) (u1 : M) : Prop := (t10 (e25 u0 u1) (e5))
  let e29 (u0 : M) (u1 : M) : Prop := (t10 (e23 u0 u1) (e0))
  let e30 (u0 : M) (u1 : M) : M := (t44 (e9 u0) u1)
  let e32 (u0 : M) (u1 : M) : Prop := (t0 (e19 u0 u1) ((show Prop from (t0 (e13) (e17)))))
  let e33  : Prop := (t47 (a1) (a2))
  let e35  : Prop := (t0 (a0) ((show Prop from (t0 (e33) (e17)))))
  have v0 := b792 (a1)
  have v1 := fun z0 : M => p801 (a1) z0 (e0)
  have v2 := fun z0 : M => p63 (e3 z0) (e4 z0) (e6 z0) (v1 z0)
  have v3 := fun z0 : M => p65 (a0) (e2 z0) (e4 z0)
  have v4 := fun z0 : M => p353 (e7 z0) (e5) (e1 z0) (a2) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => p361 (e7 z0) (a1) (e5) (a2) (v0) (v4 z0)
  have v6 := fun z0 : M => p744 z0
  have v7 : (∀ z0 : M, (e12 z0)) := (show (∀ z0 : M, (e12 z0)) from v6)
  have v8 := fun z0 : M => p62 (a0) (e2 z0) (e13) (h1)
  have v9 := fun z0 : M => fun z1 : M => p62 (e3 z0) (e10 z0 z1) (e13) (v8 z0)
  have v10 := fun z0 : M => fun z1 : M => p22 (e16 z0 z1) (e17)
  have v11 := fun z0 : M => fun z1 : M => b734 (e14 z0 z1)
  have v12 : (∀ z0 : M, (∀ z1 : M, (e18 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e18 z0 z1))) from v11)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e22 z0 z1 z2) (e18 z1 z2) (v12 z1 z2)
  have v14 := fun z0 : M => fun z1 : M => p811 z0 z1
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e3 z0) (e10 z0 z1) (e21 z2)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p798 (e22 z0 z1 z2) z0 (e9 z1) z2 (v15 z0 z1 z2)
  have v17 := fun z0 : M => fun z1 : M => p822 (a1) (e23 z0 z1) (e0)
  have v18 := fun z0 : M => fun z1 : M => p341 (e24 z0 z1) (e25 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p817 (a1) z0 z1
  have v20 := fun z0 : M => fun z1 : M => b3 (e26 z0 z1) (e27 z0 z1) (v18 z0 z1) (v19 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p65 (a0) (e2 z0) (e10 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e19 z0 z1) (e21 z2) (e2 z0) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p798 (e22 z0 z1 z2) (e1 z0) (a2) z2 (v22 z0 z1 z2)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e19 z0 z1) (e21 z2)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => p357 (e22 z0 z1 z2) (e24 z0 z2) (e20 z2) (a1) (v23 z0 z1 z2) (v24 z0 z1 z2)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => p365 (e22 z0 z1 z2) (e24 z0 z2) (a1) (e25 z0 z2) (e5) (v20 z0 z2) (v0) (v25 z0 z1 z2)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e22 z0 z1 z2) (e28 z0 z2) (e29 z0 z2) (v17 z0 z2) (v26 z0 z1 z2)
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => p353 (e22 z0 z1 z2) (e30 z1 z2) (e23 z0 z2) (e0) (v16 z0 z1 z2) (v27 z0 z1 z2)
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => p361 (e22 z0 z1 z2) (e15 z1 z2) (e30 z1 z2) (e0) (v14 z1 z2) (v28 z0 z1 z2)
  have v30 := fun z0 : M => fun z1 : M => fun z2 : M => p15 (e22 z0 z1 z2) (e18 z1 z2) (e16 z1 z2) (e17) (v10 z1 z2) (v13 z0 z1 z2) (v29 z0 z1 z2)
  have v31 := fun z0 : M => fun z1 : M => p425 (e19 z0 z1) (fun w0 : M => (e21 w0)) (e17) ((fun w0 : M => v30 z0 z1 w0))
  have v32 : (∀ z0 : M, (∀ z1 : M, (e32 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e32 z0 z1))) from v31)
  have v33 := fun z0 : M => fun z1 : M => p6 (e19 z0 z1) (e13) (e17) (v9 z0 z1) (v32 z0 z1)
  have v34 := fun z0 : M => p425 (e3 z0) (fun w0 : M => (e10 z0 w0)) (e17) ((fun w0 : M => v33 z0 w0))
  have v35 := fun z0 : M => p161 (e3 z0) (e8 z0) (e11 z0) (e17) (v7 z0) (v34 z0)
  have v36 := fun z0 : M => p83 (e3 z0) (e8 z0) (e17) (v35 z0)
  have v37 := fun z0 : M => p99 (e3 z0) (e4 z0) (e17) (v5 z0) (v36 z0)
  have v38 := p425 (a0) (fun w0 : M => (e2 w0)) (e17) ((fun w0 : M => v37 w0))
  have v39 : (e35) := (show (e35) from v38)
  have v40 := p6 (a0) (e33) (e17) (h0) (v39)
  exact v40
-- Actual MMB 875 leasym
theorem p875 (a0 : M) (a1 : M)  : (t0 (t47 (a0) (a1)) (t0 (t47 (a1) (a0)) (t10 (a0) (a1)))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e1  : Prop := (t47 (a1) (a0))
  have v0 := p53 (e0) (e1)
  have v1 := p54 (e0) (e1)
  have v2 := p874 ((show Prop from (t2 (e0) (e1)))) (a0) (a1) (v0) (v1)
  have v3 := p84 (e0) (e1) ((show Prop from (t10 (a0) (a1)))) (v2)
  exact v3
-- Actual MMB 876 eqlele
theorem p876 (a0 : M) (a1 : M)  : (t3 (t10 (a0) (a1)) (t2 (t47 (a0) (a1)) (t47 (a1) (a0)))) := by
  let e0  : Prop := (t10 (a0) (a1))
  let e1  : Prop := (t47 (a0) (a1))
  let e2  : Prop := (t47 (a1) (a0))
  have v0 := p858 (a0) (a1)
  have v1 := p859 (a0) (a1)
  have v2 := p58 (e0) (e1) (e2) (v0) (v1)
  have v3 := p875 (a0) (a1)
  have v4 := p83 (e1) (e2) (e0) (v3)
  have v5 := p112 (e0) ((show Prop from (t2 (e1) (e2)))) (v2) (v4)
  exact v5
-- Actual MMB 877 le02
theorem p877 (a0 : M)  : (t3 (t47 (a0) (t28)) (t10 (a0) (t28))) := by
  let e0  : M := (t28)
  let e1  : Prop := (t47 (a0) (e0))
  let e3  : Prop := (t10 (a0) (e0))
  have v0 := p868 (a0)
  have v1 := p875 (a0) (e0)
  have v2 := p7 (e1) ((show Prop from (t47 (e0) (a0)))) (e3) (v0) (v1)
  have v3 := p858 (a0) (e0)
  have v4 := p112 (e1) (e3) (v2) (v3)
  exact v4
-- Actual MMB 878 le11
theorem p878 (a0 : M)  : (t3 (t47 (t30) (a0)) (t13 (a0) (t28))) := by
  let e0  : M := (t30)
  let e1  : Prop := (t47 (e0) (a0))
  let e2 (u0 : M) : M := (t29 u0)
  let e3 (u0 : M) : Prop := (t10 (a0) (e2 u0))
  let e4  : Prop := (t9 (fun x0_0 : M => (e3 x0_0)))
  let e6  : Prop := (t13 (a0) ((show M from (t28))))
  let e7 (u0 : M) : M := (t44 (e0) u0)
  let e8 (u0 : M) : Prop := (t10 (e7 u0) (a0))
  let e9 (u0 : M) : Prop := (t10 (a0) (e7 u0))
  let e10 (u0 : M) : Prop := (t3 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e3 u0))
  let e12 (u0 : M) : Prop := (t3 (e8 u0) (e3 u0))
  let e13 (u0 : M) : Prop := (t0 (e11 u0) (e12 u0))
  let e14 (u0 : M) : Prop := (t10 (e7 u0) (e2 u0))
  let e15  : Prop := (t3 (e1) (e4))
  let e16  : Prop := (t3 (e6) (e4))
  let e17  : Prop := (t3 (e1) (e6))
  have v0 := p152 (e1) (e4) (e6)
  have v1 := fun z0 : M => p149 (e8 z0) (e9 z0) (e3 z0)
  have v2 := fun z0 : M => p345 (e7 z0) (a0)
  have v3 := fun z0 : M => b3 (e10 z0) (e13 z0) (v1 z0) (v2 z0)
  have v4 := fun z0 : M => p347 (a0) (e7 z0) (e2 z0)
  have v5 := fun z0 : M => p814 z0
  have v6 := fun z0 : M => b3 (e14 z0) (e11 z0) (v4 z0) (v5 z0)
  have v7 := fun z0 : M => b3 (e11 z0) (e12 z0) (v3 z0) (v6 z0)
  have v8 := p380 (fun w0 : M => (e8 w0)) (fun w0 : M => (e3 w0)) ((fun w0 : M => v7 w0))
  have v9 : (e15) := (show (e15) from v8)
  have v10 := b3 (e15) ((show Prop from (t0 (e16) (e17)))) (v0) (v9)
  have v11 := p744 (a0)
  have v12 := b3 (e16) (e17) (v10) (v11)
  exact v12
-- Actual MMB 879 addeq0
theorem p880 (a0 : M)  : (t0 (t13 (a0) (t28)) (t10 (t29 (t46 (a0) (t30))) (a0))) := by
  let e0  : M := (t30)
  let e1  : M := (t46 (a0) (e0))
  let e2  : Prop := (t47 (e0) (a0))
  let e3  : M := (t29 (e1))
  have v0 := p878 (a0)
  have v1 := p813 (e1)
  have v2 := p861 (a0) (e0)
  have v3 := p361 (e2) (e3) ((show M from (t44 (e1) (e0)))) (a0) (v1) (v2)
  have v4 := p156 ((show Prop from (t13 (a0) ((show M from (t28)))))) (e2) ((show Prop from (t10 (e3) (a0)))) (v0) (v3)
  exact v4
-- Actual MMB 881 leaddd
theorem p881 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t47 (a1) (a2)))) (h1 : (t0 (a0) (t47 (a3) (a4)))) : (t0 (a0) (t47 (t44 (a1) (a3)) (t44 (a2) (a4)))) := by
  let e1  : M := (t44 (a1) (a3))
  let e2  : M := (t44 (a2) (a3))
  let e5  : M := (t44 (a2) (a4))
  have v0 := p869 (a1) (a2) (a3)
  have v1 := p153 (a0) ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t47 (e1) (e2)))) (v0) (h0)
  have v2 := p870 (a2) (a3) (a4)
  have v3 := p153 (a0) ((show Prop from (t47 (a3) (a4)))) ((show Prop from (t47 (e2) (e5)))) (v2) (h1)
  have v4 := p872 (a0) (e1) (e2) (e5) (v1) (v3)
  exact v4
-- Actual MMB 882 leadd

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay966 (from ProofSources/ModelReplay966.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 883 lemul1a
theorem p883 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (a0) (a1)) (t47 (t45 (a0) (a2)) (t45 (a1) (a2)))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a2))
  let e1 (u0 : M) : M := (t45 (a0) u0)
  let e2  : M := (t45 (a0) (a2))
  let e3 (u0 : M) : M := (t45 (a1) u0)
  let e4  : M := (t45 (a1) (a2))
  let e5  : M := (t28)
  let e6 (u0 : M) : Prop := (t10 u0 (e5))
  let e7  : M := (t45 (a0) (e5))
  let e8  : M := (t45 (a1) (e5))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e10 (u0 : M) : M := (t45 (a0) u0)
  let e11 (u0 : M) : M := (t45 (a1) u0)
  let e12 (u0 : M) : M := (t29 u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 (e12 u1))
  let e14 (u0 : M) : M := (t45 (a0) (e12 u0))
  let e15 (u0 : M) : M := (t45 (a1) (e12 u0))
  let e16  : Prop := (t10 (e7) (e5))
  let e17  : Prop := (t10 (e8) (e5))
  let e18  : Prop := (t10 (e7) (e8))
  let e19  : Prop := (t0 (e17) (e18))
  let e20  : Prop := (t47 (e7) (e8))
  let e21  : Prop := (t47 (a0) (a1))
  let e22 (u0 : M) : M := (t44 (e10 u0) (a0))
  let e23 (u0 : M) : M := (t44 (e11 u0) (a1))
  let e24 (u0 : M) : Prop := (t10 (e14 u0) (e22 u0))
  let e25 (u0 : M) : Prop := (t10 (e15 u0) (e23 u0))
  let e26 (u0 : M) : Prop := (t47 (e14 u0) (e15 u0))
  let e27 (u0 : M) : Prop := (t47 (e22 u0) (e23 u0))
  let e28 (u0 : M) : Prop := (t3 (e26 u0) (e27 u0))
  let e29 (u0 : M) : Prop := (t0 (e25 u0) (e28 u0))
  let e30 (u0 : M) : Prop := (t47 (e10 u0) (e11 u0))
  let e31 (u0 : M) : Prop := (t2 (e21) (e30 u0))
  let e32 (u0 : M) : Prop := (t47 (e1 u0) (e3 u0))
  let e33  : Prop := (t47 (e2) (e4))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e32 (v 0)) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 1), (Semiterm.bvar 1)])]))
    correct := by intro v; classical
                  simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,t0,t1,t2,t3,t4,t8,t9,t10,t13,t28,t29,t44,t45,t47,t48]
  }
  let anteCertificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e21) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.bvar 0)]), (Semiterm.fvar 1)]))
    correct := by intro v; classical
                  simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,t0,t1,t2,t3,t4,t8,t9,t10,t13,t28,t29,t44,t45,t47,t48]
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p804 (e0 z0) (a0) z0 (a2) (v0 z0)
  have v2 := fun z0 : M => p804 (e0 z0) (a1) z0 (a2) (v0 z0)
  have v3 := fun z0 : M => p850 (e0 z0) (e1 z0) (e2) (e3 z0) (e4) (v1 z0) (v2 z0)
  have v4 := fun z0 : M => p8 (e6 z0)
  have v5 := fun z0 : M => p804 (e6 z0) (a0) z0 (e5) (v4 z0)
  have v6 := fun z0 : M => p804 (e6 z0) (a1) z0 (e5) (v4 z0)
  have v7 := fun z0 : M => p850 (e6 z0) (e1 z0) (e7) (e3 z0) (e8) (v5 z0) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p804 (e9 z0 z1) (a0) z0 z1 (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p804 (e9 z0 z1) (a1) z0 z1 (v8 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p850 (e9 z0 z1) (e1 z0) (e10 z1) (e3 z0) (e11 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p8 (e13 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p804 (e13 z0 z1) (a0) z0 (e12 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p804 (e13 z0 z1) (a1) z0 (e12 z1) (v12 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p850 (e13 z0 z1) (e1 z0) (e14 z1) (e3 z0) (e15 z1) (v13 z0 z1) (v14 z0 z1)
  have v16 := p858 (e7) (e8)
  have v17 := p344 (e7) (e5) (e8)
  have v18 := b794 (a0)
  have v19 := ((v17) (v18))
  have v20 := b794 (a1)
  have v21 := ((v19) (v20))
  have v22 := ((v16) (v21))
  have v23 := p4 (e21) (e20) (v22)
  have v24 := fun z0 : M => p851 (e14 z0) (e22 z0) (e15 z0) (e23 z0)
  have v25 := fun z0 : M => b795 (a0) z0
  have v26 := fun z0 : M => ((v24 z0) (v25 z0))
  have v27 := fun z0 : M => b795 (a1) z0
  have v28 := fun z0 : M => ((v26 z0) (v27 z0))
  have v29 := fun z0 : M => p54 (e21) (e30 z0)
  have v30 := fun z0 : M => p53 (e21) (e30 z0)
  have v31 := fun z0 : M => p881 (e31 z0) (e10 z0) (e11 z0) (a0) (a1) (v29 z0) (v30 z0)
  have v32 := fun z0 : M => p154 (e31 z0) (e27 z0) (e26 z0) (v28 z0) (v31 z0)
  have v33 := p742 (fun i : Nat => if i=0 then a0 else a1) (e21) (fun w2 : M => (a2)) (fun w1 : M => (e32 w1)) (fun w2 : M => (e20)) (fun w2 : M => (e33)) (fun w2 : M => (e30 w2)) (fun w2 : M => (e26 w2)) anteCertificate certificate ((fun w1 : M => (fun w2 : M => v3 w1))) ((fun w1 : M => (fun w2 : M => v7 w1))) ((fun w1 : M => (fun w2 : M => v11 w1 w2))) ((fun w1 : M => (fun w2 : M => v15 w1 w2))) ((fun w2 : M => v23)) ((fun w2 : M => v32 w2)) 0
  exact v33
-- Actual MMB 884 lemul2a
theorem p884 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (a1) (a2)) (t47 (t45 (a0) (a1)) (t45 (a0) (a2)))) := by
  let e0  : M := (t45 (a1) (a0))
  let e1  : M := (t45 (a0) (a1))
  let e2  : M := (t45 (a2) (a0))
  let e3  : M := (t45 (a0) (a2))
  have v0 := p851 (e0) (e1) (e2) (e3)
  have v1 := p827 (a1) (a0)
  have v2 := ((v0) (v1))
  have v3 := p827 (a2) (a0)
  have v4 := ((v2) (v3))
  have v5 := p883 (a1) (a2) (a0)
  have v6 := p153 ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t47 (e0) (e2)))) ((show Prop from (t47 (e1) (e3)))) (v4) (v5)
  exact v6
-- Actual MMB 885 lemuld
theorem p885 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t47 (a1) (a2)))) (h1 : (t0 (a0) (t47 (a3) (a4)))) : (t0 (a0) (t47 (t45 (a1) (a3)) (t45 (a2) (a4)))) := by
  let e1  : M := (t45 (a1) (a3))
  let e2  : M := (t45 (a2) (a3))
  let e5  : M := (t45 (a2) (a4))
  have v0 := p883 (a1) (a2) (a3)
  have v1 := p10 (a0) ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t47 (e1) (e2)))) (v0) (h0)
  have v2 := p884 (a2) (a3) (a4)
  have v3 := p10 (a0) ((show Prop from (t47 (a3) (a4)))) ((show Prop from (t47 (e2) (e5)))) (v2) (h1)
  have v4 := p872 (a0) (e1) (e2) (e5) (v1) (v3)
  exact v4
-- Actual MMB 886 lteqd
theorem p886 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) (h1 : (t0 (a0) (t10 (a3) (a4)))) : (t0 (a0) (t3 (t48 (a1) (a3)) (t48 (a2) (a4)))) := by
  let e5  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t48 (a1) (a3)))) ((show Prop from (t48 (a2) (a4))))))))
  have v0 := p740 (a0) (a1) (a2) (h0)
  have v1 := p850 (a0) ((show M from (t29 (a1)))) ((show M from (t29 (a2)))) (a3) (a4) (v0) (h1)
  have v2 : (e5) := (show (e5) from v1)
  exact v2
-- Actual MMB 887 lteq
theorem p887 (a0 : M) (a1 : M) (a2 : M) (a3 : M)  : (t0 (t10 (a0) (a1)) (t0 (t10 (a2) (a3)) (t3 (t48 (a0) (a2)) (t48 (a1) (a3))))) := by
  let e0  : Prop := (t10 (a0) (a1))
  let e1  : Prop := (t10 (a2) (a3))
  have v0 := p53 (e0) (e1)
  have v1 := p54 (e0) (e1)
  have v2 := p886 ((show Prop from (t2 (e0) (e1)))) (a0) (a1) (a2) (a3) (v0) (v1)
  have v3 := p84 (e0) (e1) ((show Prop from (t3 ((show Prop from (t48 (a0) (a2)))) ((show Prop from (t48 (a1) (a3))))))) (v2)
  exact v3
-- Actual MMB 888 lteq1d
theorem p888 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a1) (a2)))) : (t0 (a0) (t3 (t48 (a1) (a3)) (t48 (a2) (a3)))) := by
  have v0 := p354 (a0) (a3)
  have v1 := p886 (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 889 lteq1
theorem p889 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a0) (a1)) (t3 (t48 (a0) (a2)) (t48 (a1) (a2)))) := by
  let e0  : Prop := (t10 (a0) (a1))
  have v0 := p8 (e0)
  have v1 := p888 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 890 lteq2d
theorem p890 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (a2) (a3)))) : (t0 (a0) (t3 (t48 (a1) (a2)) (t48 (a1) (a3)))) := by
  have v0 := p354 (a0) (a1)
  have v1 := p886 (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 891 lteq2
theorem p891 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t10 (a1) (a2)) (t3 (t48 (a0) (a1)) (t48 (a0) (a2)))) := by
  let e0  : Prop := (t10 (a1) (a2))
  have v0 := p8 (e0)
  have v1 := p890 (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 892 ltletr
theorem p892 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (a0) (a1)) (t0 (t47 (a1) (a2)) (t48 (a0) (a2)))) := by
  let e5  : Prop := (t0 ((show Prop from (t48 (a0) (a1)))) ((show Prop from (t0 ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t48 (a0) (a2))))))))
  have v0 := p873 ((show M from (t29 (a0)))) (a1) (a2)
  have v1 : (e5) := (show (e5) from v0)
  exact v1
-- Actual MMB 893 ltletrd
theorem p893 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t48 (a1) (a2)))) (h1 : (t0 (a0) (t47 (a2) (a3)))) : (t0 (a0) (t48 (a1) (a3))) := by
  let e0  : M := (t29 (a1))
  let e2  : Prop := (t0 (a0) ((show Prop from (t47 (e0) (a2)))))
  let e4  : Prop := (t0 (a0) ((show Prop from (t48 (a1) (a3)))))
  have v0 : (e2) := (show (e2) from h0)
  have v1 := p872 (a0) (e0) (a2) (a3) (v0) (h1)
  have v2 : (e4) := (show (e4) from v1)
  exact v2
-- Actual MMB 894 ltle
theorem p894 (a0 : M) (a1 : M)  : (t0 (t48 (a0) (a1)) (t47 (a0) (a1))) := by
  let e0  : Prop := (t48 (a0) (a1))
  let e1  : M := (t29 (a0))
  let e4  : Prop := (t0 (e0) ((show Prop from (t47 (e1) (a1)))))
  have v0 := p867 (a0)
  have v1 := p4 (e0) ((show Prop from (t47 (a0) (e1)))) (v0)
  have v2 := p8 (e0)
  have v3 : (e4) := (show (e4) from v2)
  have v4 := p872 (e0) (a0) (e1) (a1) (v1) (v3)
  exact v4
-- Actual MMB 895 ltlei
theorem p897 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t47 (a0) (a1)) (t0 (t48 (a1) (a2)) (t48 (a0) (a2)))) := by
  let e0  : M := (t29 (a0))
  let e1  : M := (t29 (a1))
  let e2  : Prop := (t47 (e0) (e1))
  let e5  : Prop := (t0 ((show Prop from (t48 (a1) (a2)))) ((show Prop from (t48 (a0) (a2)))))
  let e6  : Prop := (t0 (e2) (e5))
  have v0 := p871 (a0) (a1)
  have v1 := p873 (e0) (e1) (a2)
  have v2 : (e6) := (show (e6) from v1)
  have v3 := p155 ((show Prop from (t47 (a0) (a1)))) (e2) (e5) (v0) (v2)
  exact v3
-- Actual MMB 898 lelttrd
theorem p898 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t47 (a1) (a2)))) (h1 : (t0 (a0) (t48 (a2) (a3)))) : (t0 (a0) (t48 (a1) (a3))) := by
  have v0 := p897 (a1) (a2) (a3)
  have v1 := p15 (a0) ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t48 (a2) (a3)))) ((show Prop from (t48 (a1) (a3)))) (v0) (h0) (h1)
  exact v1
-- Actual MMB 899 lttr
theorem p899 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (a0) (a1)) (t0 (t48 (a1) (a2)) (t48 (a0) (a2)))) := by
  have v0 := p897 (a0) (a1) (a2)
  have v1 := p894 (a0) (a1)
  have v2 := p10 ((show Prop from (t48 (a0) (a1)))) ((show Prop from (t47 (a0) (a1)))) ((show Prop from (t0 ((show Prop from (t48 (a1) (a2)))) ((show Prop from (t48 (a0) (a2))))))) (v0) (v1)
  exact v2
-- Actual MMB 900 lttri
theorem p902 (a0 : M)  : (t48 (a0) (t29 (a0))) := by
  let e0  : M := (t29 (a0))
  let e1  : Prop := (t48 (a0) (e0))
  have v0 := p857 (e0)
  have v1 : (e1) := (show (e1) from v0)
  exact v1
-- Actual MMB 903 lt01
theorem p903 (a0 : M)  : (t3 (t48 (t28) (a0)) (t13 (a0) (t28))) := by
  let e0  : M := (t28)
  let e3  : Prop := (t3 ((show Prop from (t48 (e0) (a0)))) ((show Prop from (t13 (a0) (e0)))))
  have v0 := p878 (a0)
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 904 lt02
theorem p904 (a0 : M)  : (t1 (t48 (a0) (t28))) := by
  let e0  : M := (t28)
  let e1  : Prop := (t48 (a0) (e0))
  let e2  : M := (t29 (a0))
  let e3  : Prop := (t10 (e2) (e0))
  let e4  : Prop := (t3 (e1) (e3))
  let e5  : Prop := (t0 (e1) (e3))
  let e6  : Prop := (t1 (e3))
  let e7  : Prop := (t1 (e1))
  have v0 := p40 (e1) (e3)
  have v1 := p104 (e1) (e3)
  have v2 := p877 (e2)
  have v3 : (e4) := (show (e4) from v2)
  have v4 := b3 (e4) (e5) (v1) (v3)
  have v5 := b3 (e5) ((show Prop from (t0 (e6) (e7)))) (v0) (v4)
  have v6 := b734 (a0)
  have v7 : (e6) := (show (e6) from v6)
  have v8 := b3 (e6) (e7) (v5) (v7)
  exact v8
-- Actual MMB 905 lt01S
theorem p905 (a0 : M)  : (t48 (t28) (t29 (a0))) := by
  let e0  : M := (t29 (a0))
  let e1  : M := (t28)
  have v0 := p903 (e0)
  have v1 := b734 (a0)
  have v2 := p118 ((show Prop from (t13 (e0) (e1)))) ((show Prop from (t48 (e1) (e0)))) (v0) (v1)
  exact v2
-- Actual MMB 906 le11S
theorem p907 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t48 (a0) (a1)) (t48 (t44 (a0) (a2)) (t44 (a1) (a2)))) := by
  let e0  : Prop := (t48 (a0) (a1))
  let e1  : M := (t29 (a0))
  let e2  : M := (t44 (e1) (a2))
  let e3  : M := (t44 (a1) (a2))
  let e4  : Prop := (t47 (e2) (e3))
  let e5  : M := (t44 (a0) (a2))
  let e6  : Prop := (t48 (e5) (e3))
  let e7  : Prop := (t3 (e0) (e4))
  let e11  : M := (t29 (e5))
  let e13  : Prop := (t0 ((show Prop from (t10 (e2) (e11)))) ((show Prop from (t3 (e4) (e6)))))
  have v0 := p149 (e0) (e4) (e6)
  have v1 := p869 (e1) (a1) (a2)
  have v2 : (e7) := (show (e7) from v1)
  have v3 := ((v0) (v2))
  have v4 := p853 (e2) (e11) (e3)
  have v5 : (e13) := (show (e13) from v4)
  have v6 := p811 (a0) (a2)
  have v7 := ((v5) (v6))
  have v8 := ((v3) (v7))
  exact v8
-- Actual MMB 908 ltadd2
theorem p908 (a0 : M) (a1 : M) (a2 : M)  : (t3 (t48 (a1) (a2)) (t48 (t44 (a0) (a1)) (t44 (a0) (a2)))) := by
  let e1  : M := (t44 (a1) (a0))
  let e2  : M := (t44 (a2) (a0))
  let e4  : M := (t44 (a0) (a1))
  let e5  : M := (t44 (a0) (a2))
  have v0 := p149 ((show Prop from (t48 (a1) (a2)))) ((show Prop from (t48 (e1) (e2)))) ((show Prop from (t48 (e4) (e5))))
  have v1 := p907 (a1) (a2) (a0)
  have v2 := ((v0) (v1))
  have v3 := p887 (e1) (e4) (e2) (e5)
  have v4 := p816 (a1) (a0)
  have v5 := ((v3) (v4))
  have v6 := p816 (a2) (a0)
  have v7 := ((v5) (v6))
  have v8 := ((v2) (v7))
  exact v8
-- Actual MMB 909 ltsuc
theorem p909 (a0 : M) (a1 : M)  : (t3 (t48 (a0) (a1)) (t48 (t29 (a0)) (t29 (a1)))) := by
  let e1  : M := (t30)
  let e2  : M := (t44 (a0) (e1))
  let e3  : M := (t44 (a1) (e1))
  let e5  : M := (t29 (a0))
  let e6  : M := (t29 (a1))
  have v0 := p149 ((show Prop from (t48 (a0) (a1)))) ((show Prop from (t48 (e2) (e3)))) ((show Prop from (t48 (e5) (e6))))
  have v1 := p907 (a0) (a1) (e1)
  have v2 := ((v0) (v1))
  have v3 := p887 (e2) (e5) (e3) (e6)
  have v4 := p813 (a0)
  have v5 := ((v3) (v4))
  have v6 := p813 (a1)
  have v7 := ((v5) (v6))
  have v8 := ((v2) (v7))
  exact v8
-- Actual MMB 910 leltsuc
theorem p910 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t48 (a0) (t29 (a1)))) := by
  let e3  : Prop := (t3 ((show Prop from (t47 (a0) (a1)))) ((show Prop from (t48 (a0) ((show M from (t29 (a1))))))))
  have v0 := p871 (a0) (a1)
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 911 leltaddd
theorem p913 (a0 : M)  : (t1 (t48 (a0) (a0))) := by
  let e0  : M := (t28)
  let e1  : Prop := (t48 (e0) (e0))
  let e2  : M := (t44 (e0) (a0))
  let e4  : Prop := (t48 (a0) (a0))
  have v0 := p149 (e1) ((show Prop from (t48 (e2) (e2)))) (e4)
  have v1 := p907 (e0) (e0) (a0)
  have v2 := ((v0) (v1))
  have v3 := p887 (e2) (a0) (e2) (a0)
  have v4 := p809 (a0)
  have v5 := ((v3) (v4))
  have v6 := ((v5) (v4))
  have v7 := ((v2) (v6))
  have v8 := p904 (e0)
  have v9 := p123 (e1) (e4) (v7) (v8)
  exact v9
-- Actual MMB 914 ltne
theorem p914 (a0 : M) (a1 : M)  : (t0 (t48 (a0) (a1)) (t13 (a0) (a1))) := by
  let e0  : Prop := (t10 (a0) (a1))
  let e1  : Prop := (t48 (a0) (a1))
  let e2  : Prop := (t48 (a1) (a1))
  let e3  : Prop := (t1 (e2))
  let e4  : Prop := (t13 (a0) (a1))
  let e6  : Prop := (t0 (e1) ((show Prop from (t0 (e3) (e4)))))
  have v0 := p913 (a1)
  have v1 := p889 (a0) (a1) (a1)
  have v2 := p106 (e0) (e1) (e2) (v1)
  have v3 := p23 (e0) (e1) (e2) (v2)
  have v4 := p46 (e1) (e0) (e2) (v3)
  have v5 : (e6) := (show (e6) from v4)
  have v6 := p7 (e1) (e3) (e4) (v0) (v5)
  exact v6
-- Actual MMB 915 ltner
theorem p915 (a0 : M) (a1 : M)  : (t0 (t48 (a0) (a1)) (t13 (a1) (a0))) := by
  have v0 := p515 (a0) (a1)
  have v1 := p914 (a0) (a1)
  have v2 := p10 ((show Prop from (t48 (a0) (a1)))) ((show Prop from (t13 (a0) (a1)))) ((show Prop from (t13 (a1) (a0)))) (v0) (v1)
  exact v2
-- Actual MMB 916 ltnei
theorem p918   : (t48 (M := M) (t28) (t30)) := by
  let e0  : M := (t28)
  let e2  : Prop := (t48 (e0) ((show M from (t30))))
  have v0 := p905 (e0)
  have v1 : (e2) := (show (e2) from v0)
  exact v1
-- Actual MMB 919 d0lt2
theorem p919   : (t48 (M := M) (t28) (t31)) := by
  let e3  : Prop := (t48 ((show M from (t28))) ((show M from (t31))))
  have v0 := p905 ((show M from (t30)))
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 920 d1lt2
theorem p920   : (t48 (M := M) (t30) (t31)) := by
  let e0  : M := (t28)
  let e1  : M := (t30)
  let e2  : Prop := (t48 (e0) (e1))
  let e4  : Prop := (t48 (e1) ((show M from (t31))))
  let e5  : Prop := (t3 (e2) (e4))
  have v0 := p909 (e0) (e1)
  have v1 : (e5) := (show (e5) from v0)
  have v2 := p918 (M := M)
  have v3 := p117 (e2) (e4) (v1) (v2)
  exact v3
-- Actual MMB 921 lt12
theorem p921 (a0 : M)  : (t3 (t48 (a0) (t30)) (t10 (a0) (t28))) := by
  let e1  : Prop := (t48 (a0) ((show M from (t30))))
  let e2  : M := (t28)
  let e3  : Prop := (t47 (a0) (e2))
  let e4  : Prop := (t10 (a0) (e2))
  let e5  : Prop := (t3 (e3) (e1))
  let e6  : Prop := (t3 (e3) (e4))
  let e7  : Prop := (t3 (e1) (e4))
  have v0 := p151 (e1) (e3) (e4)
  have v1 := p910 (a0) (e2)
  have v2 : (e5) := (show (e5) from v1)
  have v3 := b3 (e5) ((show Prop from (t0 (e6) (e7)))) (v0) (v2)
  have v4 := p877 (a0)
  have v5 := b3 (e6) (e7) (v3) (v4)
  exact v5
-- Actual MMB 922 nlesubeq0
theorem p922 (a0 : M) (a1 : M)  : (t0 (t1 (t47 (a1) (a0))) (t10 (t46 (a0) (a1)) (t28))) := by
  let e0 (u0 : M) : M := (t44 (a1) u0)
  let e1 (u0 : M) : Prop := (t10 (e0 u0) (a0))
  let e2 (u0 : M) : Prop := (t47 (a1) (e0 u0))
  let e3  : Prop := (t47 (a1) (a0))
  let e4  : M := (t28)
  let e5 (u0 : M) : Prop := (t10 u0 (e4))
  let e6  : Prop := (t1 (e3))
  let e9  : Prop := (t0 (e6) ((show Prop from (t10 ((show M from (t46 (a0) (a1)))) (e4)))))
  have v0 := fun z0 : M => p865 (a1) z0
  have v1 := fun z0 : M => p855 (a1) (e0 z0) (a0)
  have v2 := fun z0 : M => p121 (e1 z0) (e2 z0) (e3) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p22 (e3) (e5 z0)
  have v4 := fun z0 : M => p17 (e6) (e1 z0) (e3) (e5 z0) (v2 z0) (v3 z0)
  have v5 := p753 (e6) (fun w1 : M => (e1 w1)) ((fun w1 : M => v4 w1))
  have v6 : (e9) := (show (e9) from v5)
  exact v6
-- Actual MMB 923 subleid
theorem p923 (a0 : M) (a1 : M)  : (t47 (t46 (a0) (a1)) (a0)) := by
  let e0  : M := (t46 (a0) (a1))
  let e1  : Prop := (t47 (a1) (a0))
  let e2  : M := (t44 (e0) (a1))
  let e4  : Prop := (t47 (e0) (a0))
  let e5  : Prop := (t1 (e1))
  let e6  : M := (t28)
  have v0 := p865 (e0) (a1)
  have v1 := p861 (a0) (a1)
  have v2 := p854 (e1) (e0) (e2) (a0) (v1)
  have v3 := p121 (e1) ((show Prop from (t47 (e0) (e2)))) (e4) (v0) (v2)
  have v4 := p868 (a0)
  have v5 := p922 (a0) (a1)
  have v6 := p852 (e5) (e0) (e6) (a0) (v5)
  have v7 := p122 (e5) ((show Prop from (t47 (e6) (a0)))) (e4) (v4) (v6)
  have v8 := p42 (e1) (e4) (v3) (v7)
  exact v8
-- Actual MMB 924 subltid
theorem p924 (a0 : M) (a1 : M)  : (t0 (t2 (t48 (t28) (a0)) (t48 (t28) (a1))) (t48 (t46 (a0) (a1)) (a0))) := by
  let e0  : M := (t46 (a0) (a1))
  let e1  : Prop := (t47 (a1) (a0))
  let e2  : M := (t44 (e0) (a1))
  let e3  : M := (t28)
  let e4  : M := (t44 (a0) (e3))
  let e5  : M := (t44 (a0) (a1))
  let e6  : Prop := (t48 (e3) (a0))
  let e7  : Prop := (t48 (e3) (a1))
  let e8  : Prop := (t2 (e6) (e7))
  let e9  : Prop := (t48 (e2) (e5))
  let e10  : Prop := (t48 (e4) (e5))
  let e12  : Prop := (t2 (e8) (e1))
  let e13  : Prop := (t48 (e0) (a0))
  let e14  : Prop := (t1 (e1))
  have v0 := p907 (e0) (a0) (a1)
  have v1 := b792 (a0)
  have v2 := p861 (a0) (a1)
  have v3 := p363 (e1) (e2) (a0) (e4) (v1) (v2)
  have v4 := p888 (e1) (e2) (e4) (e5) (v3)
  have v5 := p63 (e8) (e1) ((show Prop from (t3 (e9) (e10)))) (v4)
  have v6 := p908 (a0) (e3) (a1)
  have v7 := p65 (e6) (e7) (e1)
  have v8 := p153 (e12) (e7) (e10) (v6) (v7)
  have v9 := p120 (e12) (e10) (e9) (v5) (v8)
  have v10 := p154 (e12) (e9) (e13) (v0) (v9)
  have v11 := p922 (a0) (a1)
  have v12 := p888 (e14) (e0) (e3) (a0) (v11)
  have v13 := p63 (e8) (e14) ((show Prop from (t3 (e13) (e6)))) (v12)
  have v14 := p64 (e6) (e7) (e14)
  have v15 := p120 ((show Prop from (t2 (e8) (e14)))) (e6) (e13) (v13) (v14)
  have v16 := p99 (e8) (e1) (e13) (v10) (v15)
  exact v16
-- Actual MMB 925 lesub1i
theorem p926 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t4 (t48 (a0) (a1)) (t10 (a0) (a1)))) := by
  let e0  : M := (t28)
  let e1 (u0 : M) : M := (t44 (a0) u0)
  let e2 (u0 : M) : Prop := (t10 (e1 u0) (a1))
  let e3 (u0 : M) : Prop := (t10 u0 (e0))
  let e4  : M := (t44 (a0) (e0))
  let e5 (u0 : M) : Prop := (t10 (e1 u0) (e4))
  let e6 (u0 : M) : Prop := (t2 (e2 u0) (e3 u0))
  let e7  : Prop := (t48 (a0) (a1))
  let e8  : Prop := (t10 (a0) (a1))
  let e9  : Prop := (t4 (e7) (e8))
  let e10 (u0 : M) : Prop := (t1 (e3 u0))
  let e11 (u0 : M) : M := (t29 u0)
  let e12 (u0 : M) (u1 : M) : Prop := (t10 u0 (e11 u1))
  let e13 (u0 : M) : Prop := (t9 (fun x0_0 : M => (e12 u0 x0_0)))
  let e14 (u0 : M) : Prop := (t3 (e10 u0) (e13 u0))
  let e15  : M := (t29 (a0))
  let e16 (u0 : M) : M := (t44 (a0) (e11 u0))
  let e17 (u0 : M) (u1 : M) : Prop := (t10 (e1 u0) (e16 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t2 (e2 u0) (e12 u0 u1))
  let e19 (u0 : M) : M := (t44 (e15) u0)
  let e20 (u0 : M) : Prop := (t47 (e15) (e19 u0))
  let e21 (u0 : M) : Prop := (t3 (e20 u0) (e7))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e18 u0 u1) (e21 u1))
  let e23  : Prop := (t47 (a0) (a1))
  let e24  : Prop := (t0 (e23) (e9))
  have v0 := b792 (a0)
  have v1 := fun z0 : M => p801 (a0) z0 (e0)
  have v2 := fun z0 : M => p63 (e2 z0) (e3 z0) (e5 z0) (v1 z0)
  have v3 := fun z0 : M => p53 (e2 z0) (e3 z0)
  have v4 := fun z0 : M => p353 (e6 z0) (e4) (e1 z0) (a1) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => p361 (e6 z0) (a0) (e4) (a1) (v0) (v4 z0)
  have v6 := fun z0 : M => p255 (e6 z0) (e7) (e8) (v5 z0)
  have v7 := fun z0 : M => p84 (e2 z0) (e3 z0) (e9) (v6 z0)
  have v8 := fun z0 : M => p744 z0
  have v9 : (∀ z0 : M, (e14 z0)) := (show (∀ z0 : M, (e14 z0)) from v8)
  have v10 := fun z0 : M => p865 (e15) z0
  have v11 := fun z0 : M => p812 (a0) z0
  have v12 := fun z0 : M => fun z1 : M => p801 (a0) z0 (e11 z1)
  have v13 := fun z0 : M => fun z1 : M => p63 (e2 z0) (e12 z0 z1) (e17 z0 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p53 (e2 z0) (e12 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p353 (e18 z0 z1) (e16 z1) (e1 z0) (a1) (v13 z0 z1) (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p360 (e18 z0 z1) (e19 z1) (e16 z1) (a1) (v11 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p854 (e18 z0 z1) (e15) (e19 z1) (a1) (v16 z0 z1)
  have v18 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) from v17)
  have v19 := fun z0 : M => fun z1 : M => p121 (e18 z0 z1) (e20 z1) (e7) (v10 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p254 (e18 z0 z1) (e7) (e8) (v19 z0 z1)
  have v21 := fun z0 : M => p425 (e2 z0) (fun w0 : M => (e12 z0 w0)) (e9) ((fun w0 : M => v20 z0 w0))
  have v22 := fun z0 : M => p161 (e2 z0) (e10 z0) (e13 z0) (e9) (v9 z0) (v21 z0)
  have v23 := fun z0 : M => p43 (e2 z0) (e3 z0) (e9) (v7 z0) (v22 z0)
  have v24 := p339 (fun w0 : M => (e2 w0)) (e9) ((fun w0 : M => v23 w0))
  have v25 : (e24) := (show (e24) from v24)
  have v26 := p256 (e7) (e8) (e23)
  have v27 := p894 (a0) (a1)
  have v28 := ((v26) (v27))
  have v29 := p858 (a0) (a1)
  have v30 := ((v28) (v29))
  have v31 := p112 (e23) (e9) (v25) (v30)
  exact v31
-- Actual MMB 927 ltlene
theorem p927 (a0 : M) (a1 : M)  : (t3 (t48 (a0) (a1)) (t2 (t47 (a0) (a1)) (t13 (a0) (a1)))) := by
  let e0  : Prop := (t48 (a0) (a1))
  let e1  : Prop := (t47 (a0) (a1))
  let e2  : Prop := (t13 (a0) (a1))
  let e4  : Prop := (t10 (a0) (a1))
  let e5  : Prop := (t0 ((show Prop from (t1 (e0)))) (e4))
  let e6  : Prop := (t3 (e1) (e5))
  let e9  : Prop := (t0 (e1) ((show Prop from (t0 (e2) (e0)))))
  have v0 := p894 (a0) (a1)
  have v1 := p914 (a0) (a1)
  have v2 := p58 (e0) (e1) (e2) (v0) (v1)
  have v3 := p104 (e1) (e5)
  have v4 := p926 (a0) (a1)
  have v5 : (e6) := (show (e6) from v4)
  have v6 := ((v3) (v5))
  have v7 := p44 (e1) (e0) (e4) (v6)
  have v8 : (e9) := (show (e9) from v7)
  have v9 := p83 (e1) (e2) (e0) (v8)
  have v10 := p112 (e0) ((show Prop from (t2 (e1) (e2)))) (v2) (v9)
  exact v10
-- Actual MMB 928 ltlenle
theorem p928 (a0 : M) (a1 : M)  : (t3 (t48 (a0) (a1)) (t2 (t47 (a0) (a1)) (t1 (t47 (a1) (a0))))) := by
  let e0  : Prop := (t48 (a0) (a1))
  let e1  : Prop := (t48 (a0) (a0))
  let e3  : Prop := (t47 (a1) (a0))
  let e4  : Prop := (t47 (a0) (a1))
  let e5  : Prop := (t1 (e3))
  let e6  : Prop := (t10 (a0) (a1))
  let e8  : Prop := (t13 (a0) (a1))
  let e10  : Prop := (t0 ((show Prop from (t0 (e6) (e3)))) ((show Prop from (t0 (e5) (e8)))))
  let e11  : Prop := (t2 (e4) (e5))
  have v0 := p894 (a0) (a1)
  have v1 := p913 (a0)
  have v2 := p4 (e0) ((show Prop from (t1 (e1)))) (v1)
  have v3 := p892 (a0) (a1) (a0)
  have v4 := p50 (e0) (e1) (e3) (v2) (v3)
  have v5 := p58 (e0) (e4) (e5) (v0) (v4)
  have v6 := p927 (a0) (a1)
  have v7 := p53 (e4) (e5)
  have v8 := p40 (e6) (e3)
  have v9 : (e10) := (show (e10) from v8)
  have v10 := p859 (a0) (a1)
  have v11 := ((v9) (v10))
  have v12 := p63 (e4) (e5) (e8) (v11)
  have v13 := p58 (e11) (e4) (e8) (v7) (v12)
  have v14 := p154 (e11) ((show Prop from (t2 (e4) (e8)))) (e0) (v6) (v13)
  have v15 := p112 (e0) (e11) (v5) (v14)
  exact v15
-- Actual MMB 929 ltorle
theorem p929 (a0 : M) (a1 : M)  : (t4 (t48 (a0) (a1)) (t47 (a1) (a0))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a1))
  let e1 (u0 : M) : Prop := (t48 (a0) u0)
  let e2  : Prop := (t48 (a0) (a1))
  let e3 (u0 : M) : Prop := (t47 u0 (a0))
  let e4  : Prop := (t47 (a1) (a0))
  let e5  : M := (t28)
  let e6 (u0 : M) : Prop := (t10 u0 (e5))
  let e7  : Prop := (t48 (a0) (e5))
  let e8  : Prop := (t47 (e5) (a0))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e10 (u0 : M) : Prop := (t48 (a0) u0)
  let e11 (u0 : M) : Prop := (t47 u0 (a0))
  let e12 (u0 : M) : M := (t29 u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 u0 (e12 u1))
  let e14 (u0 : M) : Prop := (t48 (a0) (e12 u0))
  let e15 (u0 : M) : Prop := (t47 (e12 u0) (a0))
  let e16  : Prop := (t4 (e7) (e8))
  let e17 (u0 : M) : Prop := (t4 (e14 u0) (e15 u0))
  let e18 (u0 : M) : Prop := (t48 u0 (e12 u0))
  let e19 (u0 : M) : Prop := (t0 (e10 u0) (e17 u0))
  let e20 (u0 : M) : Prop := (t0 (e11 u0) (e17 u0))
  let e21 (u0 : M) : Prop := (t4 (e10 u0) (e11 u0))
  let e22 (u0 : M) : Prop := (t0 (e21 u0) (e17 u0))
  let e23 (u0 : M) : Prop := (t0 (e20 u0) (e22 u0))
  let e24 (u0 : M) : Prop := (t47 (a0) u0)
  let e25 (u0 : M) : Prop := (t3 (e24 u0) (e14 u0))
  let e26 (u0 : M) : Prop := (t0 (e24 u0) (e14 u0))
  let e27 (u0 : M) : Prop := (t1 (e14 u0))
  let e28 (u0 : M) : Prop := (t1 (e24 u0))
  let e29 (u0 : M) : Prop := (t0 (e27 u0) (e28 u0))
  let e30 (u0 : M) : Prop := (t2 (e11 u0) (e28 u0))
  let e31 (u0 : M) : Prop := (t3 (e15 u0) (e30 u0))
  let e32 (u0 : M) : Prop := (t0 (e30 u0) (e15 u0))
  let e33 (u0 : M) : Prop := (t4 (e1 u0) (e3 u0))
  let e34  : Prop := (t4 (e2) (e4))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun _ : Nat => a0) 1 (fun v => e33 (v 0)) := {
    formula := (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]))) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.fvar 0)])))
    correct := by intro v; classical
                  simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,t0,t1,t2,t3,t4,t8,t9,t10,t13,t28,t29,t44,t45,t47,t48]
  }
  have v0 := fun z0 : M => p891 (a0) z0 (a1)
  have v1 := fun z0 : M => p853 z0 (a1) (a0)
  have v2 := fun z0 : M => p243 (e0 z0) (e1 z0) (e2) (e3 z0) (e4) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p891 (a0) z0 (e5)
  have v4 := fun z0 : M => p853 z0 (e5) (a0)
  have v5 := fun z0 : M => p243 (e6 z0) (e1 z0) (e7) (e3 z0) (e8) (v3 z0) (v4 z0)
  have v6 := fun z0 : M => fun z1 : M => p891 (a0) z0 z1
  have v7 := fun z0 : M => fun z1 : M => p853 z0 z1 (a0)
  have v8 := fun z0 : M => fun z1 : M => p243 (e9 z0 z1) (e1 z0) (e10 z1) (e3 z0) (e11 z1) (v6 z0 z1) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p891 (a0) z0 (e12 z1)
  have v10 := fun z0 : M => fun z1 : M => p853 z0 (e12 z1) (a0)
  have v11 := fun z0 : M => fun z1 : M => p243 (e13 z0 z1) (e1 z0) (e14 z1) (e3 z0) (e15 z1) (v9 z0 z1) (v10 z0 z1)
  have v12 := p250 (e7) (e8)
  have v13 := p868 (a0)
  have v14 := b3 (e8) (e16) (v12) (v13)
  have v15 := fun z0 : M => p256 (e10 z0) (e11 z0) (e17 z0)
  have v16 := fun z0 : M => p902 z0
  have v17 := fun z0 : M => p899 (a0) z0 (e12 z0)
  have v18 := fun z0 : M => p7 (e10 z0) (e18 z0) (e14 z0) (v16 z0) (v17 z0)
  have v19 := fun z0 : M => p254 (e10 z0) (e14 z0) (e15 z0) (v18 z0)
  have v20 := fun z0 : M => b3 (e19 z0) (e23 z0) (v15 z0) (v19 z0)
  have v21 := fun z0 : M => p40 (e24 z0) (e14 z0)
  have v22 := fun z0 : M => p104 (e24 z0) (e14 z0)
  have v23 := fun z0 : M => p871 (a0) z0
  have v24 : (∀ z0 : M, (e25 z0)) := (show (∀ z0 : M, (e25 z0)) from v23)
  have v25 := fun z0 : M => b3 (e25 z0) (e26 z0) (v22 z0) (v24 z0)
  have v26 := fun z0 : M => b3 (e26 z0) (e29 z0) (v21 z0) (v25 z0)
  have v27 := fun z0 : M => p108 (e15 z0) (e30 z0)
  have v28 := fun z0 : M => p928 z0 (a0)
  have v29 : (∀ z0 : M, (e31 z0)) := (show (∀ z0 : M, (e31 z0)) from v28)
  have v30 := fun z0 : M => b3 (e31 z0) (e32 z0) (v27 z0) (v29 z0)
  have v31 := fun z0 : M => p84 (e11 z0) (e28 z0) (e15 z0) (v30 z0)
  have v32 := fun z0 : M => p17 (e11 z0) (e27 z0) (e28 z0) (e15 z0) (v26 z0) (v31 z0)
  have v33 : (∀ z0 : M, (e20 z0)) := (show (∀ z0 : M, (e20 z0)) from v32)
  have v34 := fun z0 : M => b3 (e20 z0) (e22 z0) (v20 z0) (v33 z0)
  have v35 := p741 (fun _ : Nat => a0) (fun w1 : M => (a1)) (fun w0 : M => (e33 w0)) (fun w1 : M => (e16)) (fun w1 : M => (e34)) (fun w1 : M => (e21 w1)) (fun w1 : M => (e17 w1)) certificate ((fun w0 : M => (fun w1 : M => v2 w0))) ((fun w0 : M => (fun w1 : M => v5 w0))) ((fun w0 : M => (fun w1 : M => v8 w0 w1))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w1 : M => v14)) ((fun w1 : M => v34 w1)) 0
  exact v35
-- Actual MMB 930 leorlt
theorem p930 (a0 : M) (a1 : M)  : (t4 (t47 (a0) (a1)) (t48 (a1) (a0))) := by
  let e0  : Prop := (t48 (a1) (a0))
  let e1  : Prop := (t47 (a0) (a1))
  have v0 := p266 (e0) (e1)
  have v1 := p929 (a1) (a0)
  have v2 := b3 ((show Prop from (t4 (e0) (e1)))) ((show Prop from (t4 (e1) (e0)))) (v0) (v1)
  exact v2
-- Actual MMB 931 ltnle
theorem p931 (a0 : M) (a1 : M)  : (t3 (t48 (a0) (a1)) (t1 (t47 (a1) (a0)))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e2  : Prop := (t1 ((show Prop from (t47 (a1) (a0)))))
  let e3  : Prop := (t48 (a0) (a1))
  let e5  : Prop := (t0 (e2) (e3))
  have v0 := p928 (a0) (a1)
  have v1 := p54 (e0) (e2)
  have v2 := p155 (e3) ((show Prop from (t2 (e0) (e2)))) (e2) (v0) (v1)
  have v3 := p930 (a1) (a0)
  have v4 : (e5) := (show (e5) from v3)
  have v5 := p112 (e3) (e2) (v2) (v4)
  exact v5
-- Actual MMB 932 lenlt
theorem p932 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t1 (t48 (a1) (a0)))) := by
  let e0  : Prop := (t48 (a1) (a0))
  let e1  : Prop := (t47 (a0) (a1))
  have v0 := p128 (e0) (e1)
  have v1 := p931 (a1) (a0)
  have v2 := b3 ((show Prop from (t3 (e0) ((show Prop from (t1 (e1))))))) ((show Prop from (t3 (e1) ((show Prop from (t1 (e0))))))) (v0) (v1)
  exact v2
-- Actual MMB 933 ltnlt
theorem p933 (a0 : M) (a1 : M)  : (t0 (t48 (a0) (a1)) (t1 (t48 (a1) (a0)))) := by
  let e0  : Prop := (t48 (a1) (a0))
  let e1  : Prop := (t47 (a1) (a0))
  let e3  : Prop := (t1 (e1))
  let e4  : Prop := (t1 (e0))
  have v0 := p931 (a0) (a1)
  have v1 := p40 (e0) (e1)
  have v2 := p894 (a1) (a0)
  have v3 := b3 ((show Prop from (t0 (e0) (e1)))) ((show Prop from (t0 (e3) (e4)))) (v1) (v2)
  have v4 := p155 ((show Prop from (t48 (a0) (a1)))) (e3) (e4) (v0) (v3)
  exact v4
-- Actual MMB 934 leorle
theorem p934 (a0 : M) (a1 : M)  : (t4 (t47 (a0) (a1)) (t47 (a1) (a0))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e1  : Prop := (t1 (e0))
  let e2  : Prop := (t48 (a1) (a0))
  let e3  : Prop := (t0 (e1) (e2))
  let e4  : Prop := (t47 (a1) (a0))
  let e5  : Prop := (t4 (e0) (e4))
  have v0 := p894 (a1) (a0)
  have v1 := p930 (a0) (a1)
  have v2 : (e3) := (show (e3) from v1)
  have v3 := p10 (e1) (e2) (e4) (v0) (v2)
  have v4 : (e5) := (show (e5) from v3)
  exact v4
-- Actual MMB 935 neltlt
theorem p935 (a0 : M) (a1 : M)  : (t3 (t13 (a0) (a1)) (t4 (t48 (a0) (a1)) (t48 (a1) (a0)))) := by
  let e0  : Prop := (t48 (a1) (a0))
  let e1  : Prop := (t47 (a1) (a0))
  let e2  : Prop := (t13 (a1) (a0))
  let e4  : Prop := (t13 (a0) (a1))
  let e6  : Prop := (t48 (a0) (a1))
  let e8  : Prop := (t4 (e6) (e1))
  let e9  : Prop := (t4 (e6) (e0))
  let e11  : Prop := (t0 (e4) ((show Prop from (t0 (e8) (e9)))))
  have v0 := p929 (a0) (a1)
  have v1 := p515 (a0) (a1)
  have v2 := p927 (a1) (a0)
  have v3 := p109 (e0) ((show Prop from (t2 (e1) (e2)))) (v2)
  have v4 := p84 (e1) (e2) (e0) (v3)
  have v5 := p23 (e1) (e2) (e0) (v4)
  have v6 := p11 (e4) (e2) ((show Prop from (t0 (e1) (e0)))) (v1) (v5)
  have v7 := p21 (e4) ((show Prop from (t1 (e6)))) (e1) (e0) (v6)
  have v8 : (e11) := (show (e11) from v7)
  have v9 := p7 (e4) (e8) (e9) (v0) (v8)
  have v10 := p256 (e6) (e0) (e4)
  have v11 := p914 (a0) (a1)
  have v12 := ((v10) (v11))
  have v13 := p915 (a1) (a0)
  have v14 := ((v12) (v13))
  have v15 := p112 (e4) (e9) (v9) (v14)
  exact v15
-- Actual MMB 936 eqalle2
theorem p938 (a0 : M) (a1 : M)  : (t0 (t48 (a0) (a1)) (t10 (t46 (a0) (a1)) (t28))) := by
  have v0 := p931 (a0) (a1)
  have v1 := p922 (a0) (a1)
  have v2 := p155 ((show Prop from (t48 (a0) (a1)))) ((show Prop from (t1 ((show Prop from (t47 (a1) (a0))))))) ((show Prop from (t10 ((show M from (t46 (a0) (a1)))) ((show M from (t28)))))) (v0) (v1)
  exact v2
-- Actual MMB 939 lesubeq0
theorem p939 (a0 : M) (a1 : M)  : (t3 (t47 (a0) (a1)) (t10 (t46 (a0) (a1)) (t28))) := by
  let e0  : Prop := (t48 (a0) (a1))
  let e1  : Prop := (t10 (a0) (a1))
  let e2  : M := (t46 (a0) (a1))
  let e3  : M := (t28)
  let e4  : Prop := (t10 (e2) (e3))
  let e11  : Prop := (t47 (a0) (a1))
  let e12  : Prop := (t1 (e11))
  let e13  : Prop := (t47 (a1) (a0))
  let e14  : Prop := (t0 (e12) (e13))
  let e15  : Prop := (t2 (e4) (e12))
  let e16  : M := (t44 (e2) (a1))
  let e18  : M := (t44 (e3) (a1))
  have v0 := p926 (a0) (a1)
  have v1 := p256 (e0) (e1) (e4)
  have v2 := p938 (a0) (a1)
  have v3 := ((v1) (v2))
  have v4 := p848 (a1)
  have v5 := p840 (a0) (a1) (a1)
  have v6 := p362 (e1) (e2) ((show M from (t46 (a1) (a1)))) (e3) (v4) (v5)
  have v7 := ((v3) (v6))
  have v8 := p155 (e11) ((show Prop from (t4 (e0) (e1)))) (e4) (v0) (v7)
  have v9 := p35 (e11)
  have v10 := p858 (a0) (a1)
  have v11 := p861 (a0) (a1)
  have v12 := p934 (a0) (a1)
  have v13 : (e14) := (show (e14) from v12)
  have v14 := p63 (e4) (e12) (e13) (v13)
  have v15 := p10 (e15) (e13) ((show Prop from (t10 (e16) (a0)))) (v11) (v14)
  have v16 := p809 (a1)
  have v17 := p799 (e2) (e3) (a1)
  have v18 := p62 (e4) (e12) ((show Prop from (t10 (e16) (e18)))) (v17)
  have v19 := p362 (e15) (e16) (e18) (a1) (v16) (v18)
  have v20 := p353 (e15) (a0) (e16) (a1) (v15) (v19)
  have v21 := p10 (e15) (e1) (e11) (v10) (v20)
  have v22 := p87 (e4) (e12) (e11) (e11) (v9) (v21)
  have v23 := p112 (e11) (e4) (v8) (v22)
  exact v23
-- Actual MMB 940 subpos
theorem p940 (a0 : M) (a1 : M)  : (t3 (t48 (a0) (a1)) (t48 (t28) (t46 (a1) (a0)))) := by
  let e1  : Prop := (t47 (a1) (a0))
  let e2  : Prop := (t1 (e1))
  let e3  : M := (t28)
  let e4  : M := (t46 (a1) (a0))
  let e5  : Prop := (t48 (e3) (e4))
  let e10  : Prop := (t10 (e4) (e3))
  let e11  : Prop := (t1 (e10))
  let e14  : Prop := (t3 (e5) (e11))
  have v0 := p149 ((show Prop from (t48 (a0) (a1)))) (e2) (e5)
  have v1 := p931 (a0) (a1)
  have v2 := ((v0) (v1))
  have v3 := p152 (e2) (e11) (e5)
  have v4 := p185 (e1) (e10)
  have v5 := p939 (a1) (a0)
  have v6 := ((v4) (v5))
  have v7 := ((v3) (v6))
  have v8 := p903 (e4)
  have v9 : (e14) := (show (e14) from v8)
  have v10 := ((v7) (v9))
  have v11 := ((v2) (v10))
  exact v11
-- Actual MMB 941 lesubadd2
theorem p953 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (t28) (a2)) (t3 (t48 (a0) (a1)) (t48 (t45 (a0) (a2)) (t45 (a1) (a2))))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a2))
  let e1  : M := (t28)
  let e2 (u0 : M) : M := (t45 (a0) u0)
  let e3  : M := (t45 (a0) (a2))
  let e4 (u0 : M) : M := (t45 (a1) u0)
  let e5  : M := (t45 (a1) (a2))
  let e6 (u0 : M) : Prop := (t48 (e1) u0)
  let e7  : Prop := (t48 (e1) (a2))
  let e8 (u0 : M) : Prop := (t48 (e2 u0) (e4 u0))
  let e9  : Prop := (t48 (e3) (e5))
  let e10 (u0 : M) : Prop := (t10 u0 (e1))
  let e11  : M := (t45 (a0) (e1))
  let e12  : M := (t45 (a1) (e1))
  let e13  : Prop := (t48 (e1) (e1))
  let e14  : Prop := (t48 (e11) (e12))
  let e15 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e16 (u0 : M) : M := (t45 (a0) u0)
  let e17 (u0 : M) : M := (t45 (a1) u0)
  let e18 (u0 : M) : Prop := (t48 (e1) u0)
  let e19 (u0 : M) : Prop := (t48 (e16 u0) (e17 u0))
  let e20 (u0 : M) : M := (t29 u0)
  let e21 (u0 : M) (u1 : M) : Prop := (t10 u0 (e20 u1))
  let e22 (u0 : M) : M := (t45 (a0) (e20 u0))
  let e23 (u0 : M) : M := (t45 (a1) (e20 u0))
  let e24 (u0 : M) : Prop := (t48 (e1) (e20 u0))
  let e25 (u0 : M) : Prop := (t48 (e22 u0) (e23 u0))
  let e26  : Prop := (t1 (e13))
  let e27  : Prop := (t0 (e13) (e14))
  let e28  : Prop := (t48 (a0) (a1))
  let e29 (u0 : M) : M := (t44 (e16 u0) (a0))
  let e30 (u0 : M) : M := (t44 (e17 u0) (a1))
  let e31 (u0 : M) : Prop := (t10 (e22 u0) (e29 u0))
  let e32 (u0 : M) : Prop := (t10 (e23 u0) (e30 u0))
  let e33 (u0 : M) : Prop := (t48 (e29 u0) (e30 u0))
  let e34 (u0 : M) : Prop := (t3 (e25 u0) (e33 u0))
  let e35 (u0 : M) : Prop := (t0 (e32 u0) (e34 u0))
  let e36 (u0 : M) : M := (t44 (e16 u0) (a1))
  let e37 (u0 : M) : Prop := (t48 (e29 u0) (e36 u0))
  let e38 (u0 : M) : Prop := (t3 (e28) (e37 u0))
  let e39 (u0 : M) : Prop := (t0 (e28) (e37 u0))
  let e40  : Prop := (t47 (a0) (a1))
  let e41 (u0 : M) : Prop := (t47 (e16 u0) (e17 u0))
  let e42 (u0 : M) : Prop := (t47 (e36 u0) (e30 u0))
  let e43 (u0 : M) : Prop := (t0 (e18 u0) (e19 u0))
  let e44 (u0 : M) : Prop := (t2 (e28) (e43 u0))
  let e45 (u0 : M) : Prop := (t0 (e6 u0) (e8 u0))
  let e46  : Prop := (t0 (e7) (e9))
  let e47 (u0 : M) : Prop := (t0 (e24 u0) (e25 u0))
  let e48  : Prop := (t47 (e5) (e3))
  let e49  : Prop := (t1 (e48))
  let e50  : Prop := (t47 (a1) (a0))
  let e51  : Prop := (t1 (e50))
  let e52  : Prop := (t0 (e50) (e48))
  let e53  : Prop := (t0 (e49) (e51))
  let e54  : Prop := (t0 (e9) (e28))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e45 (v 0)) := {
    formula := (@HArrow.hArrow _ _ _ Arrow.instHArrow (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 0), (Semiterm.bvar 1)]), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.fvar 1), (Semiterm.bvar 1)])])))
    correct := by intro v; classical
                  simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,t0,t1,t2,t3,t4,t8,t9,t10,t13,t28,t29,t44,t45,t47,t48]
  }
  let anteCertificate : ZF209.MM0ModelPeano.FormulaCertificate (fun i : Nat => if i=0 then a0 else a1) 1 (fun v => e28) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.fvar 0), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]), (Semiterm.fvar 1)]))
    correct := by intro v; classical
                  simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,t0,t1,t2,t3,t4,t8,t9,t10,t13,t28,t29,t44,t45,t47,t48]
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p890 (e0 z0) (e1) z0 (a2) (v0 z0)
  have v2 := fun z0 : M => p804 (e0 z0) (a0) z0 (a2) (v0 z0)
  have v3 := fun z0 : M => p804 (e0 z0) (a1) z0 (a2) (v0 z0)
  have v4 := fun z0 : M => p886 (e0 z0) (e2 z0) (e3) (e4 z0) (e5) (v2 z0) (v3 z0)
  have v5 := fun z0 : M => p188 (e0 z0) (e6 z0) (e7) (e8 z0) (e9) (v1 z0) (v4 z0)
  have v6 := fun z0 : M => p8 (e10 z0)
  have v7 := fun z0 : M => p890 (e10 z0) (e1) z0 (e1) (v6 z0)
  have v8 := fun z0 : M => p804 (e10 z0) (a0) z0 (e1) (v6 z0)
  have v9 := fun z0 : M => p804 (e10 z0) (a1) z0 (e1) (v6 z0)
  have v10 := fun z0 : M => p886 (e10 z0) (e2 z0) (e11) (e4 z0) (e12) (v8 z0) (v9 z0)
  have v11 := fun z0 : M => p188 (e10 z0) (e6 z0) (e13) (e8 z0) (e14) (v7 z0) (v10 z0)
  have v12 := fun z0 : M => fun z1 : M => p8 (e15 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p890 (e15 z0 z1) (e1) z0 z1 (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p804 (e15 z0 z1) (a0) z0 z1 (v12 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p804 (e15 z0 z1) (a1) z0 z1 (v12 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p886 (e15 z0 z1) (e2 z0) (e16 z1) (e4 z0) (e17 z1) (v14 z0 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p188 (e15 z0 z1) (e6 z0) (e18 z1) (e8 z0) (e19 z1) (v13 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p8 (e21 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p890 (e21 z0 z1) (e1) z0 (e20 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p804 (e21 z0 z1) (a0) z0 (e20 z1) (v18 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p804 (e21 z0 z1) (a1) z0 (e20 z1) (v18 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p886 (e21 z0 z1) (e2 z0) (e22 z1) (e4 z0) (e23 z1) (v20 z0 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p188 (e21 z0 z1) (e6 z0) (e24 z1) (e8 z0) (e25 z1) (v19 z0 z1) (v22 z0 z1)
  have v24 := p22 (e13) (e14)
  have v25 := p904 (e1)
  have v26 := ((v24) (v25))
  have v27 := p4 (e28) (e27) (v26)
  have v28 := fun z0 : M => p887 (e22 z0) (e29 z0) (e23 z0) (e30 z0)
  have v29 := fun z0 : M => b795 (a0) z0
  have v30 := fun z0 : M => ((v28 z0) (v29 z0))
  have v31 := fun z0 : M => b795 (a1) z0
  have v32 := fun z0 : M => ((v30 z0) (v31 z0))
  have v33 := fun z0 : M => p104 (e28) (e37 z0)
  have v34 := fun z0 : M => p908 (e16 z0) (a0) (a1)
  have v35 := fun z0 : M => ((v33 z0) (v34 z0))
  have v36 := fun z0 : M => p869 (e16 z0) (e17 z0) (a1)
  have v37 := fun z0 : M => p883 (a0) (a1) z0
  have v38 := p894 (a0) (a1)
  have v39 := fun z0 : M => p10 (e28) (e40) (e41 z0) (v37 z0) (v38)
  have v40 := fun z0 : M => p153 (e28) (e41 z0) (e42 z0) (v36 z0) (v39 z0)
  have v41 := fun z0 : M => p893 (e28) (e29 z0) (e36 z0) (e30 z0) (v35 z0) (v40 z0)
  have v42 := fun z0 : M => p154 (e28) (e33 z0) (e25 z0) (v32 z0) (v41 z0)
  have v43 := fun z0 : M => p62 (e28) (e43 z0) (e25 z0) (v42 z0)
  have v44 := fun z0 : M => p12 (e44 z0) (e25 z0) (e24 z0) (v43 z0)
  have v45 := p742 (fun i : Nat => if i=0 then a0 else a1) (e28) (fun w2 : M => (a2)) (fun w1 : M => (e45 w1)) (fun w2 : M => (e27)) (fun w2 : M => (e46)) (fun w2 : M => (e43 w2)) (fun w2 : M => (e47 w2)) anteCertificate certificate ((fun w1 : M => (fun w2 : M => v5 w1))) ((fun w1 : M => (fun w2 : M => v11 w1))) ((fun w1 : M => (fun w2 : M => v17 w1 w2))) ((fun w1 : M => (fun w2 : M => v23 w1 w2))) ((fun w2 : M => v27)) ((fun w2 : M => v44 w2)) 0
  have v46 := p23 (e28) (e7) (e9) (v45)
  have v47 := p931 (e3) (e5)
  have v48 := p931 (a0) (a1)
  have v49 := p195 (e9) (e49) (e28) (e51) (v47) (v48)
  have v50 := p40 (e50) (e48)
  have v51 := p883 (a1) (a0) (a2)
  have v52 := ((v50) (v51))
  have v53 := p118 (e53) (e54) (v49) (v52)
  have v54 := p4 (e7) (e54) (v53)
  have v55 := p113 (e7) (e28) (e9) (v46) (v54)
  exact v55
-- Actual MMB 954 ltmul2
theorem p954 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (t28) (a0)) (t3 (t48 (a1) (a2)) (t48 (t45 (a0) (a1)) (t45 (a0) (a2))))) := by
  let e0  : M := (t45 (a1) (a0))
  let e1  : M := (t45 (a0) (a1))
  let e2  : M := (t45 (a2) (a0))
  let e3  : M := (t45 (a0) (a2))
  have v0 := p887 (e0) (e1) (e2) (e3)
  have v1 := p827 (a1) (a0)
  have v2 := ((v0) (v1))
  have v3 := p827 (a2) (a0)
  have v4 := ((v2) (v3))
  have v5 := p953 (a1) (a2) (a0)
  have v6 := p159 ((show Prop from (t48 ((show M from (t28))) (a0)))) ((show Prop from (t48 (a1) (a2)))) ((show Prop from (t48 (e0) (e2)))) ((show Prop from (t48 (e1) (e3)))) (v4) (v5)
  exact v6
-- Actual MMB 955 lemul1
theorem p955 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (t28) (a2)) (t3 (t47 (a0) (a1)) (t47 (t45 (a0) (a2)) (t45 (a1) (a2))))) := by
  let e0  : Prop := (t47 (a0) (a1))
  let e1  : Prop := (t48 (a1) (a0))
  let e2  : Prop := (t1 (e1))
  let e3  : M := (t45 (a0) (a2))
  let e4  : M := (t45 (a1) (a2))
  let e5  : Prop := (t47 (e3) (e4))
  let e6  : Prop := (t48 (e4) (e3))
  let e7  : Prop := (t1 (e6))
  let e15  : Prop := (t48 ((show M from (t28))) (a2))
  have v0 := p236 (e0) (e2) (e5) (e7)
  have v1 := p932 (a0) (a1)
  have v2 := ((v0) (v1))
  have v3 := p932 (e3) (e4)
  have v4 := ((v2) (v3))
  have v5 := p953 (a1) (a0) (a2)
  have v6 := p187 (e15) (e1) (e6) (v5)
  have v7 := p154 (e15) ((show Prop from (t3 (e2) (e7)))) ((show Prop from (t3 (e0) (e5)))) (v4) (v6)
  exact v7
-- Actual MMB 956 lemul2
theorem p956 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t48 (t28) (a0)) (t3 (t47 (a1) (a2)) (t47 (t45 (a0) (a1)) (t45 (a0) (a2))))) := by
  let e0  : M := (t45 (a1) (a0))
  let e1  : M := (t45 (a0) (a1))
  let e2  : M := (t45 (a2) (a0))
  let e3  : M := (t45 (a0) (a2))
  have v0 := p851 (e0) (e1) (e2) (e3)
  have v1 := p827 (a1) (a0)
  have v2 := ((v0) (v1))
  have v3 := p827 (a2) (a0)
  have v4 := ((v2) (v3))
  have v5 := p955 (a1) (a2) (a0)
  have v6 := p159 ((show Prop from (t48 ((show M from (t28))) (a0)))) ((show Prop from (t47 (a1) (a2)))) ((show Prop from (t47 (e0) (e2)))) ((show Prop from (t47 (e1) (e3)))) (v4) (v5)
  exact v6
-- Actual MMB 957 ltmuld
theorem p958 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t13 (a2) (t28)) (t3 (t10 (t45 (a0) (a2)) (t45 (a1) (a2))) (t10 (a0) (a1)))) := by
  let e0  : M := (t28)
  let e1  : Prop := (t48 (e0) (a2))
  let e2  : M := (t45 (a0) (a2))
  let e3  : M := (t45 (a1) (a2))
  let e4  : Prop := (t10 (e2) (e3))
  let e5  : Prop := (t47 (a0) (a1))
  let e6  : Prop := (t47 (e2) (e3))
  let e8  : Prop := (t2 (e1) (e4))
  let e9  : Prop := (t47 (a1) (a0))
  let e10  : Prop := (t47 (e3) (e2))
  let e12  : Prop := (t10 (a0) (a1))
  let e13  : Prop := (t13 (a2) (e0))
  have v0 := p903 (a2)
  have v1 := p955 (a0) (a1) (a2)
  have v2 := p62 (e1) (e4) ((show Prop from (t3 (e5) (e6)))) (v1)
  have v3 := p858 (e2) (e3)
  have v4 := p63 (e1) (e4) (e6) (v3)
  have v5 := p120 (e8) (e6) (e5) (v2) (v4)
  have v6 := p955 (a1) (a0) (a2)
  have v7 := p62 (e1) (e4) ((show Prop from (t3 (e9) (e10)))) (v6)
  have v8 := p859 (e2) (e3)
  have v9 := p63 (e1) (e4) (e10) (v8)
  have v10 := p120 (e8) (e10) (e9) (v7) (v9)
  have v11 := p874 (e8) (a0) (a1) (v5) (v10)
  have v12 := p84 (e1) (e4) (e12) (v11)
  have v13 := p156 (e13) (e1) ((show Prop from (t0 (e4) (e12)))) (v0) (v12)
  have v14 := p803 (a0) (a1) (a2)
  have v15 := p4 (e13) ((show Prop from (t0 (e12) (e4)))) (v14)
  have v16 := p113 (e13) (e4) (e12) (v13) (v15)
  exact v16
-- Actual MMB 959 mulcan2
theorem p959 (a0 : M) (a1 : M) (a2 : M)  : (t0 (t13 (a0) (t28)) (t3 (t10 (t45 (a0) (a1)) (t45 (a0) (a2))) (t10 (a1) (a2)))) := by
  let e0  : M := (t45 (a0) (a1))
  let e1  : M := (t45 (a1) (a0))
  let e2  : M := (t45 (a0) (a2))
  let e3  : M := (t45 (a2) (a0))
  have v0 := p351 (e0) (e1) (e2) (e3)
  have v1 := p827 (a0) (a1)
  have v2 := ((v0) (v1))
  have v3 := p827 (a0) (a2)
  have v4 := ((v2) (v3))
  have v5 := p958 (a1) (a2) (a0)
  have v6 := p157 ((show Prop from (t13 (a0) ((show M from (t28)))))) ((show Prop from (t10 (e0) (e2)))) ((show Prop from (t10 (e1) (e3)))) ((show Prop from (t10 (a1) (a2)))) (v4) (v5)
  exact v6
-- Actual MMB 960 mulpos
theorem p960 (a0 : M) (a1 : M)  : (t3 (t48 (t28) (t45 (a0) (a1))) (t2 (t48 (t28) (a0)) (t48 (t28) (a1)))) := by
  let e0  : M := (t45 (a0) (a1))
  let e1  : M := (t28)
  let e2  : Prop := (t10 (a0) (e1))
  let e3  : Prop := (t10 (e0) (e1))
  let e5  : Prop := (t13 (e0) (e1))
  let e6  : Prop := (t13 (a0) (e1))
  let e8  : Prop := (t0 ((show Prop from (t0 (e2) (e3)))) ((show Prop from (t0 (e5) (e6)))))
  let e10  : Prop := (t48 (e1) (a0))
  let e11  : Prop := (t48 (e1) (e0))
  let e12  : Prop := (t10 (a1) (e1))
  let e14  : Prop := (t13 (a1) (e1))
  let e16  : Prop := (t0 ((show Prop from (t0 (e12) (e3)))) ((show Prop from (t0 (e5) (e14)))))
  let e17  : M := (t45 (a0) (e1))
  let e18  : Prop := (t48 (e1) (a1))
  let e20  : Prop := (t48 (e17) (e0))
  let e23  : Prop := (t2 (e10) (e18))
  have v0 := p903 (e0)
  have v1 := p903 (a0)
  have v2 := p40 (e2) (e3)
  have v3 : (e8) := (show (e8) from v2)
  have v4 := p824 (a1)
  have v5 := p803 (a0) (e1) (a1)
  have v6 := p362 (e2) (e0) ((show M from (t45 (e1) (a1)))) (e1) (v4) (v5)
  have v7 := ((v3) (v6))
  have v8 := p154 (e5) (e6) (e10) (v1) (v7)
  have v9 := p155 (e11) (e5) (e10) (v0) (v8)
  have v10 := p903 (a1)
  have v11 := p40 (e12) (e3)
  have v12 : (e16) := (show (e16) from v11)
  have v13 := b794 (a0)
  have v14 := p805 (a0) (a1) (e1)
  have v15 := p362 (e12) (e0) (e17) (e1) (v13) (v14)
  have v16 := ((v12) (v15))
  have v17 := p154 (e5) (e14) (e18) (v10) (v16)
  have v18 := p155 (e11) (e5) (e18) (v0) (v17)
  have v19 := p58 (e11) (e10) (e18) (v9) (v18)
  have v20 := p889 (e17) (e1) (e0)
  have v21 := b794 (a0)
  have v22 := ((v20) (v21))
  have v23 := p954 (a0) (e1) (a1)
  have v24 := p62 (e10) (e18) ((show Prop from (t3 (e18) (e20)))) (v23)
  have v25 := p54 (e10) (e18)
  have v26 := p119 (e23) (e18) (e20) (v24) (v25)
  have v27 := p153 (e23) (e20) (e11) (v22) (v26)
  have v28 := p112 (e11) (e23) (v19) (v27)
  exact v28
-- Actual MMB 961 mulne0
theorem p961 (a0 : M) (a1 : M)  : (t3 (t13 (t45 (a0) (a1)) (t28)) (t2 (t13 (a0) (t28)) (t13 (a1) (t28)))) := by
  let e0  : M := (t45 (a0) (a1))
  let e1  : M := (t28)
  let e3  : Prop := (t48 (e1) (e0))
  let e4  : Prop := (t13 (a0) (e1))
  let e5  : Prop := (t13 (a1) (e1))
  let e6  : Prop := (t2 (e4) (e5))
  let e11  : Prop := (t48 (e1) (a0))
  let e12  : Prop := (t48 (e1) (a1))
  have v0 := p151 ((show Prop from (t13 (e0) (e1)))) (e3) (e6)
  have v1 := p903 (e0)
  have v2 := ((v0) (v1))
  have v3 := p149 (e3) ((show Prop from (t2 (e11) (e12)))) (e6)
  have v4 := p960 (a0) (a1)
  have v5 := ((v3) (v4))
  have v6 := p202 (e11) (e4) (e12) (e5)
  have v7 := p903 (a0)
  have v8 := ((v6) (v7))
  have v9 := p903 (a1)
  have v10 := ((v8) (v9))
  have v11 := ((v5) (v10))
  have v12 := ((v2) (v11))
  exact v12
-- Actual MMB 962 sub01
theorem p962 (a0 : M)  : (t10 (t46 (t28) (a0)) (t28)) := by
  let e0  : M := (t28)
  let e1  : Prop := (t10 (a0) (e0))
  let e2  : M := (t46 (e0) (a0))
  let e4  : Prop := (t47 (a0) (e0))
  let e5  : Prop := (t10 (e2) (e0))
  have v0 := p877 (a0)
  have v1 := p847 (e0)
  have v2 := p842 (e0) (a0) (e0)
  have v3 := p362 (e1) (e2) ((show M from (t46 (e0) (e0)))) (e0) (v1) (v2)
  have v4 := p155 (e4) (e1) (e5) (v0) (v3)
  have v5 := p922 (e0) (a0)
  have v6 := p42 (e4) (e5) (v4) (v5)
  exact v6
-- Actual MMB 963 pnpcan2
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay968 (from ProofSources/ModelReplay968.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 967 indlt
theorem p967 (e : Nat → M) (a0 : Prop) (a3 : M) (a4 : M → Prop) (a5 : M → Prop) (a6 : M → Prop) (a7 : M → Prop) (a8 : M → Prop) (c0 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun _ => a0)) (c4 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a4 (v 0))) (h0 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (a3)) (t3 (a4 z0) (a6 z1)))))) (h1 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (t28)) (t3 (a4 z0) (a5 z1)))))) (h2 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 z1) (t3 (a4 z0) (a7 z1)))))) (h3 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (t29 z1)) (t3 (a4 z0) (a8 z1)))))) (h4 : (∀ z0 : M, (t0 (a0) (a5 z0)))) (h5 : (∀ z0 : M, (t0 (t2 (t2 (a0) (t48 z0 (a3))) (a7 z0)) (a8 z0)))) : (∀ z0 : M, (t0 (a0) (a6 z0))) := by
  let e0 (u0 : M) : Prop := (t10 u0 (a3))
  let e1 (u0 : M) : Prop := (t47 u0 (a3))
  let e2  : Prop := (t47 (a3) (a3))
  let e3  : M := (t28)
  let e4 (u0 : M) : Prop := (t10 u0 (e3))
  let e5  : Prop := (t47 (e3) (a3))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e7 (u0 : M) : Prop := (t47 u0 (a3))
  let e8 (u0 : M) : M := (t29 u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t10 u0 (e8 u1))
  let e10 (u0 : M) : Prop := (t47 (e8 u0) (a3))
  let e11 (u0 : M) : Prop := (t48 u0 (a3))
  let e12 (u0 : M) : Prop := (t2 (a0) (e11 u0))
  let e13 (u0 : M) : Prop := (t0 (a7 u0) (a8 u0))
  let e14 (u0 : M) : Prop := (t0 (e11 u0) (a7 u0))
  let e15 (u0 : M) : Prop := (t0 (e10 u0) (a8 u0))
  let e16 (u0 : M) : Prop := (t0 (e14 u0) (e15 u0))
  let e17 (u0 : M) : Prop := (t0 (a0) (e16 u0))
  let e18 (u0 : M) : Prop := (t0 (e7 u0) (a7 u0))
  let e19 (u0 : M) : Prop := (t0 (e1 u0) (a4 u0))
  let e20 (u0 : M) : Prop := (t0 (e5) (a5 u0))
  let e21 (u0 : M) : Prop := (t0 (e2) (a6 u0))
  let ee : Nat → M := fun i => Nat.casesOn i a3 e
  let cb : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e1 (v 0)) := {
    formula := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 0)]), (Semiterm.fvar 0)]))
    correct := by
      intro v
      classical
      simp [e1,t47,t9,t1,t8,t10,t44,ee]
  }
  let certificate := cb.imp (c4.prependParameter a3)
  have v0 := p857 (a3)
  have v1 := fun z0 : M => p853 z0 (a3) (a3)
  have v2 := fun z0 : M => fun z1 : M => p188 (e0 z0) (e1 z0) (e2) (a4 z0) (a6 z1) (v1 z0) (h0 z0 z1)
  have v3 := fun z0 : M => p853 z0 (e3) (a3)
  have v4 := fun z0 : M => fun z1 : M => p188 (e4 z0) (e1 z0) (e5) (a4 z0) (a5 z1) (v3 z0) (h1 z0 z1)
  have v5 := fun z0 : M => fun z1 : M => p853 z0 z1 (a3)
  have v6 := fun z0 : M => fun z1 : M => p188 (e6 z0 z1) (e1 z0) (e7 z1) (a4 z0) (a7 z1) (v5 z0 z1) (h2 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p853 z0 (e8 z1) (a3)
  have v8 := fun z0 : M => fun z1 : M => p188 (e9 z0 z1) (e1 z0) (e10 z1) (a4 z0) (a8 z1) (v7 z0 z1) (h3 z0 z1)
  have v9 := fun z0 : M => p12 (a0) (a5 z0) (e5) (h4 z0)
  have v10 := fun z0 : M => p894 z0 (a3)
  have v11 := fun z0 : M => p29 (e11 z0) (e7 z0) (a7 z0) (v10 z0)
  have v12 := fun z0 : M => p84 (e12 z0) (a7 z0) (a8 z0) (h5 z0)
  have v13 := fun z0 : M => p84 (a0) (e11 z0) (e13 z0) (v12 z0)
  have v14 := fun z0 : M => p13 (a0) (e11 z0) (a7 z0) (a8 z0) (v13 z0)
  have v15 : (∀ z0 : M, (e17 z0)) := (show (∀ z0 : M, (e17 z0)) from v14)
  have v16 := fun z0 : M => p17 (a0) (e18 z0) (e14 z0) (e15 z0) (v11 z0) (v15 z0)
  have v17 := fun z0 : M => p83 (a0) (e18 z0) (e15 z0) (v16 z0)
  have v18 := fun z0 : M => p742 ee (a0) (fun w2 : M => (a3)) (fun w1 : M => (e19 w1)) (fun w2 : M => (e20 w2)) (fun w2 : M => (e21 w2)) (fun w2 : M => (e18 w2)) (fun w2 : M => (e15 w2)) (c0.prependParameter a3) certificate ((fun w1 : M => (fun w2 : M => v2 w1 w2))) ((fun w1 : M => (fun w2 : M => v4 w1 w2))) ((fun w1 : M => (fun w2 : M => v6 w1 w2))) ((fun w1 : M => (fun w2 : M => v8 w1 w2))) ((fun w2 : M => v9 w2)) ((fun w2 : M => v17 w2)) z0
  have v19 := fun z0 : M => p7 (a0) (e2) (a6 z0) (v0) (v18 z0)
  exact v19
-- Actual MMB 968 indstr
theorem p968 (e : Nat → M) (a0 : Prop) (a3 : M → M) (a4 : M → Prop) (a5 : M → Prop) (a6 : M → Prop) (c0 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun _ => a0)) (c4 : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a4 (v 0))) (h0 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 (a3 z1)) (t3 (a4 z0) (a5 z1)))))) (h1 : (∀ z0 : M, (∀ z1 : M, (t0 (t10 z0 z1) (t3 (a4 z0) (a6 z1)))))) (h2 : (∀ z0 : M, (t0 (t2 (a0) (t8 (fun x2_0 : M => (t0 (t48 x2_0 z0) (a4 x2_0))))) (a6 z0)))) : (∀ z0 : M, (t0 (a0) (a5 z0))) := by
  let e0 (u0 : M) : M := (t29 (a3 u0))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 u0 (a3 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t48 u0 (e0 u1))
  let e3 (u0 : M) : Prop := (t48 (a3 u0) (e0 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (a4 u0))
  let e5 (u0 : M) : Prop := (t0 (e3 u0) (a5 u0))
  let e6 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e4 x0_0 u0)))
  let e7 (u0 : M) (u1 : M) : Prop := (t10 u0 (e0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t48 u1 u0)
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (a4 u1))
  let e10  : M := (t28)
  let e11 (u0 : M) : Prop := (t10 u0 (e10))
  let e12 (u0 : M) : Prop := (t48 u0 (e10))
  let e13 (u0 : M) : Prop := (t0 (e12 u0) (a4 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e15 (u0 : M) (u1 : M) : Prop := (t48 u0 u1)
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (a4 u0))
  let e17 (u0 : M) : M := (t29 u0)
  let e18 (u0 : M) (u1 : M) : Prop := (t10 u0 (e17 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t48 u0 (e17 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t0 (e19 u0 u1) (a4 u0))
  let e21 (u0 : M) : Prop := (t1 (e12 u0))
  let e22  : Prop := (t8 (fun x0_0 : M => (e13 x0_0)))
  let e23 (u0 : M) (u1 : M) : Prop := (t10 u0 u1)
  let e24 (u0 : M) (u1 : M) : Prop := (t0 (e23 u0 u1) (a4 u0))
  let e25 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e16 x0_0 u0)))
  let e26 (u0 : M) : Prop := (t2 (a0) (e25 u0))
  let e27 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e24 x0_0 u0)))
  let e28 (u0 : M) (u1 : M) : Prop := (t47 u0 u1)
  let e29 (u0 : M) (u1 : M) : Prop := (t4 (e15 u0 u1) (e23 u0 u1))
  let e30 (u0 : M) (u1 : M) : Prop := (t3 (e28 u0 u1) (e19 u0 u1))
  let e31 (u0 : M) (u1 : M) : Prop := (t3 (e28 u0 u1) (e29 u0 u1))
  let e32 (u0 : M) (u1 : M) : Prop := (t3 (e19 u0 u1) (e29 u0 u1))
  let e33 (u0 : M) (u1 : M) : Prop := (t0 (e31 u0 u1) (e32 u0 u1))
  let e34 (u0 : M) (u1 : M) : Prop := (t0 (e29 u0 u1) (a4 u0))
  let e35 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e20 x0_0 u0)))
  let e36 (u0 : M) : Prop := (t0 (e27 u0) (e35 u0))
  let e37 (u0 : M) : Prop := (t8 (fun x0_0 : M => (e9 u0 x0_0)))
  let certificate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => e37 (v 0)) := {
    formula := c4.boundedAll.formula
    correct := by
      intro v
      classical
      simpa [e37,e9,e8,t0,t48,t47,t9,t1,t8,t10,t44,t29] using c4.boundedAll.correct v
  }
  have v0 := fun z0 : M => p902 (a3 z0)
  have v1 := fun z0 : M => fun z1 : M => p889 z0 (a3 z1) (e0 z1)
  have v2 := fun z0 : M => fun z1 : M => p188 (e1 z0 z1) (e2 z0 z1) (e3 z1) (a4 z0) (a5 z1) (v1 z0 z1) (h0 z0 z1)
  have v3 := fun z0 : M => p440 (a3 z0) (fun w0 : M => (e4 w0 z0)) (e5 z0) ((fun w0 : M => v2 w0 z0))
  have v4 := fun z0 : M => p7 (e6 z0) (e3 z0) (a5 z0) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => fun z1 : M => p8 (e7 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e7 z0 z2) z1 z0 (e0 z2) (v5 z0 z2)
  have v7 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e7 z0 z2) (e8 z0 z1) (e2 z1 z2) (a4 z1) (v6 z0 z1 z2)
  have v8 := fun z0 : M => fun z1 : M => p371 (e7 z0 z1) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e4 w1 z1)) ((fun w1 : M => v7 z0 w1 z1))
  have v9 := fun z0 : M => p8 (e11 z0)
  have v10 := fun z0 : M => fun z1 : M => p890 (e11 z0) z1 z0 (e10) (v9 z0)
  have v11 := fun z0 : M => fun z1 : M => p191 (e11 z0) (e8 z0 z1) (e12 z1) (a4 z1) (v10 z0 z1)
  have v12 := fun z0 : M => p371 (e11 z0) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e13 w1)) ((fun w1 : M => v11 z0 w1))
  have v13 := fun z0 : M => fun z1 : M => p8 (e14 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e14 z0 z2) z1 z0 z2 (v13 z0 z2)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e14 z0 z2) (e8 z0 z1) (e15 z1 z2) (a4 z1) (v14 z0 z1 z2)
  have v16 := fun z0 : M => fun z1 : M => p371 (e14 z0 z1) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e16 w1 z1)) ((fun w1 : M => v15 z0 w1 z1))
  have v17 := fun z0 : M => fun z1 : M => p8 (e18 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (e18 z0 z2) z1 z0 (e17 z2) (v17 z0 z2)
  have v19 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e18 z0 z2) (e8 z0 z1) (e19 z1 z2) (a4 z1) (v18 z0 z1 z2)
  have v20 := fun z0 : M => fun z1 : M => p371 (e18 z0 z1) (fun w1 : M => (e9 z0 w1)) (fun w1 : M => (e20 w1 z1)) ((fun w1 : M => v19 z0 w1 z1))
  have v21 := fun z0 : M => p22 (e12 z0) (a4 z0)
  have v22 := fun z0 : M => p904 z0
  have v23 := fun z0 : M => b3 (e21 z0) (e13 z0) (v21 z0) (v22 z0)
  have v24 := b325 (fun w0 : M => (e13 w0)) ((fun w0 : M => v23 w0))
  have v25 := p4 (a0) (e22) (v24)
  have v26 := fun z0 : M => fun z1 : M => p110 (e23 z0 z1) (a4 z0) (a6 z1) (h1 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p23 (e23 z0 z1) (a6 z1) (a4 z0) (v26 z0 z1)
  have v28 := fun z0 : M => p338 (a6 z0) (fun w0 : M => (e24 w0 z0)) ((fun w0 : M => v27 w0 z0))
  have v29 := fun z0 : M => p11 (e26 z0) (a6 z0) (e27 z0) (h2 z0) (v28 z0)
  have v30 := fun z0 : M => fun z1 : M => p151 (e19 z0 z1) (e28 z0 z1) (e29 z0 z1)
  have v31 := fun z0 : M => fun z1 : M => p910 z0 z1
  have v32 := fun z0 : M => fun z1 : M => b3 (e30 z0 z1) (e33 z0 z1) (v30 z0 z1) (v31 z0 z1)
  have v33 := fun z0 : M => fun z1 : M => p926 z0 z1
  have v34 := fun z0 : M => fun z1 : M => b3 (e31 z0 z1) (e32 z0 z1) (v32 z0 z1) (v33 z0 z1)
  have v35 := fun z0 : M => fun z1 : M => p105 (e19 z0 z1) (e29 z0 z1) (v34 z0 z1)
  have v36 := fun z0 : M => fun z1 : M => p29 (e19 z0 z1) (e29 z0 z1) (a4 z0) (v35 z0 z1)
  have v37 := fun z0 : M => fun z1 : M => p256 (e15 z0 z1) (e23 z0 z1) (a4 z0)
  have v38 := fun z0 : M => fun z1 : M => p18 (e16 z0 z1) (e24 z0 z1) (e34 z0 z1) (e20 z0 z1) (v36 z0 z1) (v37 z0 z1)
  have v39 := fun z0 : M => p370 (fun w0 : M => (e16 w0 z0)) (fun w0 : M => (e24 w0 z0)) (fun w0 : M => (e20 w0 z0)) ((fun w0 : M => v38 w0 z0))
  have v40 := fun z0 : M => p63 (a0) (e25 z0) (e36 z0) (v39 z0)
  have v41 := fun z0 : M => p6 (e26 z0) (e27 z0) (e35 z0) (v29 z0) (v40 z0)
  have v42 := fun z0 : M => p742 e (a0) (fun w2 : M => (e0 w2)) (fun w1 : M => (e37 w1)) (fun w2 : M => (e22)) (fun w2 : M => (e6 w2)) (fun w2 : M => (e25 w2)) (fun w2 : M => (e35 w2)) c0 certificate ((fun w1 : M => (fun w2 : M => v8 w1 w2))) ((fun w1 : M => (fun w2 : M => v12 w1))) ((fun w1 : M => (fun w2 : M => v16 w1 w2))) ((fun w1 : M => (fun w2 : M => v20 w1 w2))) ((fun w2 : M => v25)) ((fun w2 : M => v41 w2)) z0
  have v43 := fun z0 : M => p10 (a0) (e6 z0) (a5 z0) (v4 z0) (v42 z0)
  exact v43

end ZF209.MM0ModelReplay
end


