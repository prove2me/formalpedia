-- Prove2me | Definitions.hex_52.hex_85.Def_ZF209Chunk34_g2u
-- name    : ZF209Chunk34_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:04:22.66367+00:00
-- url     : https://prove2.me/theorems/52854329-7114-5828-8ba8-15c3022fdb54
-- title:
--   ZF209Chunk34_g2u
-- statement:
--   ZF209Chunk34_g2u is a chunk in the ZF209 development, the 34 successor importing only the published Def_ZF209Chunk33_g2u module. It develops ModelReplay and literal-function, fixed-point, recursion, history-step and history-invariant certificates for the ZF209 model.

module

public import Definitions.hex_c9.hex_a8.Def_ZF209Chunk33_g2u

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
/-! unit: ModelReplay2312 (from ProofSources/ModelReplay2312.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2283 rlamapp
theorem p2288 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : M) (a4 : M) (a5 : M) (a6 : M) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) (h2 : (t0 (a0) (t10 (M := M) (a5) (a6)))) : (t0 (a0) (t17 (M := M) (t136 (a1) (a3) (a5)) (t136 (a2) (a4) (a6)))) := by
  let e0 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a4))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (a5))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (a6))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a1))
  let e6 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e0 u0 u1) (a2))
  let e7 (u0 : M) (u1 : M) : Prop := (t5 (e1 u0) (e3 u1) (e5 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t5 (e2 u0) (e4 u1) (e6 u0 u1))
  let e9 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e7 u0 x0_0)))
  let e10 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e8 u0 x0_0)))
  let e14  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t136 (a1) (a3) (a5)))) ((show (M → Prop) from (t136 (a2) (a4) (a6))))))))
  have v0 := fun z0 : M => p349 (M := M) (a0) z0 (a3) (a4) (h1)
  have v1 := fun z0 : M => p349 (M := M) (a0) z0 (a5) (a6) (h2)
  have v2 := fun z0 : M => fun z1 : M => p575 (M := M) (a0) (e0 z0 z1) (a1) (a2) (h0)
  have v3 := fun z0 : M => fun z1 : M => p295 (a0) (e1 z0) (e2 z0) (e3 z1) (e4 z1) (e5 z0 z1) (e6 z0 z1) (v0 z0) (v1 z1) (v2 z0 z1)
  have v4 := fun z0 : M => p584 (M := M) (a0) (fun w1 : M => (e7 z0 w1)) (fun w1 : M => (e8 z0 w1)) ((fun w1 : M => v3 z0 w1))
  have v5 := p1314 (M := M) (a0) (fun w1 : M => (e9 w1)) (fun w1 : M => (e10 w1)) ((fun w1 : M => v4 w1))
  have v6 : (e14) := (show (e14) from v5)
  exact v6
-- Actual MMB 2289 writeeq
theorem p2294 (a0 : Prop) (a1 : (M → Prop)) (a2 : M) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t17 (M := M) (t136 (a1) (a2) (a3)) (t136 (a1) (a2) (a4)))) := by
  have v0 := p562 (M := M) (a0) (a1)
  have v1 := p354 (M := M) (a0) (a2)
  have v2 := p2288 (M := M) (a0) (a1) (a1) (a2) (a2) (a3) (a4) (v0) (v1) (h0)
  exact v2
-- Actual MMB 2295 writeeq3
theorem p2296 (a0 : (M → Prop)) (a1 : M) (a2 : M) (a3 : M) (a4 : M)  : (t3 (t16 (M := M) (t63 (M := M) (a3) (a4)) (t136 (a0) (a1) (a2))) (t5 (t10 (M := M) (a3) (a1)) (t10 (M := M) (a4) (a2)) (t16 (M := M) (t63 (M := M) (a3) (a4)) (a0)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a3))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a4))
  let e2 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0) (e1 u1))
  let e3 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e4  : M := (t63 (M := M) (a3) (a4))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e3 u0 u1) (e4))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e7  : Prop := (t10 (M := M) (a3) (a1))
  let e8 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e9  : Prop := (t10 (M := M) (a4) (a2))
  let e10 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e3 u0 u1) (a0))
  let e11  : Prop := (t16 (M := M) (e4) (a0))
  let e12 (u0 : M) (u1 : M) : Prop := (t5 (e6 u0) (e8 u1) (e10 u0 u1))
  let e13  : Prop := (t5 (e7) (e9) (e11))
  let e14 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e17  : Prop := (t3 ((show Prop from (t16 (M := M) (e4) ((show (M → Prop) from (t136 (a0) (a1) (a2))))))) (e13))
  have v0 := fun z0 : M => fun z1 : M => p53 (e0 z0) (e1 z1)
  have v1 := fun z0 : M => fun z1 : M => p348 (M := M) (e2 z0 z1) z0 (a3) (a1) (v0 z0 z1)
  have v2 := fun z0 : M => fun z1 : M => p54 (e0 z0) (e1 z1)
  have v3 := fun z0 : M => fun z1 : M => p348 (M := M) (e2 z0 z1) z1 (a4) (a2) (v2 z0 z1)
  have v4 := fun z0 : M => fun z1 : M => p1244 (M := M) z0 (a3) z1 (a4)
  have v5 := fun z0 : M => fun z1 : M => p83 (e0 z0) (e1 z1) (e5 z0 z1) (v4 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => p574 (M := M) (e2 z0 z1) (e3 z0 z1) (e4) (a0) (v5 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p295 (e2 z0 z1) (e6 z0) (e7) (e8 z1) (e9) (e10 z0 z1) (e11) (v1 z0 z1) (v3 z0 z1) (v6 z0 z1)
  have v8 := fun z0 : M => p594 (M := M) (e0 z0) (a4) (fun w1 : M => (e12 z0 w1)) (e13) ((fun w1 : M => v7 z0 w1))
  have v9 := p1324 (M := M) (a3) (a4) (e13) (fun w3 : M => (e14 w3)) ((fun w3 : M => v8 w3))
  have v10 : (e17) := (show (e17) from v9)
  exact v10
-- Actual MMB 2297 writeEq
theorem p2297 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t10 (M := M) (t84 (M := M) (t136 (a0) (a1) (a2)) (a1)) (a2)) := by
  let e0 (u0 : M) : M := (t63 (M := M) (a1) u0)
  let e1  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e2 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (e1))
  let e3  : Prop := (t10 (M := M) (a1) (a1))
  let e4 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e5 (u0 : M) : Prop := (t16 (M := M) (e0 u0) (a0))
  let e6 (u0 : M) : Prop := (t5 (e3) (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t3 (e2 u0) (e6 u0))
  let e8 (u0 : M) : Prop := (t3 (e6 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t3 (e2 u0) (e4 u0))
  let e10 (u0 : M) : Prop := (t0 (e8 u0) (e9 u0))
  let e11  : Prop := (t6)
  let e13  : Prop := (t10 (M := M) ((show M from (t84 (M := M) (e1) (a1)))) (a2))
  let e14  : Prop := (t0 (e11) (e13))
  have v0 := fun z0 : M => p149 (e2 z0) (e6 z0) (e4 z0)
  have v1 := fun z0 : M => p2296 (M := M) (a0) (a1) (a2) (a1) z0
  have v2 := fun z0 : M => b3 (e7 z0) (e10 z0) (v0 z0) (v1 z0)
  have v3 := fun z0 : M => p303 (e3) (e4 z0) (e5 z0)
  have v4 := p340 (M := M) (a1)
  have v5 := fun z0 : M => b3 (e3) (e8 z0) (v3 z0) (v4)
  have v6 := fun z0 : M => b3 (e8 z0) (e9 z0) (v2 z0) (v5 z0)
  have v7 := fun z0 : M => p4 (e11) (e9 z0) (v6 z0)
  have v8 := p751 (M := M) (e11) (a2) (fun w2 : M => (e2 w2)) ((fun w2 : M => v7 w2))
  have v9 : (e14) := (show (e14) from v8)
  have v10 := p318 (e13) (v9)
  exact v10
-- Actual MMB 2298 writeNe
theorem p2298 (a0 : (M → Prop)) (a1 : M) (a2 : M) (a3 : M)  : (t0 (t13 (M := M) (a3) (a1)) (t10 (M := M) (t84 (M := M) (t136 (a0) (a1) (a2)) (a3)) (t84 (M := M) (a0) (a3)))) := by
  let e0  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e1  : Prop := (t10 (M := M) (a3) (a1))
  let e2 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e3 (u0 : M) : M := (t63 (M := M) (a3) u0)
  let e4 (u0 : M) : Prop := (t16 (M := M) (e3 u0) (a0))
  let e5  : Prop := (t13 (M := M) (a3) (a1))
  let e6 (u0 : M) : Prop := (t5 (e1) (e2 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t3 (e6 u0) (e4 u0))
  let e8 (u0 : M) : Prop := (t0 (e5) (e7 u0))
  let e9 (u0 : M) : Prop := (t16 (M := M) (e3 u0) (e0))
  let e10 (u0 : M) : Prop := (t3 (e9 u0) (e4 u0))
  have v0 := p1484 (M := M) (e0) (a0) (a3)
  have v1 := fun z0 : M => p2296 (M := M) (a0) (a1) (a2) (a3) z0
  have v2 := fun z0 : M => p304 (e1) (e2 z0) (e4 z0)
  have v3 : (∀ z0 : M, (e8 z0)) := (show (∀ z0 : M, (e8 z0)) from v2)
  have v4 := fun z0 : M => p157 (e5) (e9 z0) (e6 z0) (e4 z0) (v1 z0) (v3 z0)
  have v5 := p338 (M := M) (e5) (fun w0 : M => (e10 w0)) ((fun w0 : M => v4 w0))
  have v6 := p10 (e5) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e10 x0_0))))) ((show Prop from (t10 (M := M) ((show M from (t84 (M := M) (e0) (a3)))) ((show M from (t84 (M := M) (a0) (a3))))))) (v0) (v5)
  exact v6
-- Actual MMB 2299 writeisf
theorem p2299 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t0 (t72 (M := M) (a0)) (t72 (M := M) (t136 (a0) (a1) (a2)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e2 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e3 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (a0))
  let e4  : Prop := (t72 (M := M) (a0))
  let e5 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e6 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0) (e5 u1))
  let e7 (u0 : M) (u1 : M) : Prop := (t2 (e4) (e6 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t5 (e0 u0) (e1 u1) (e3 u0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t3 (e8 u0 u1) (e1 u1))
  let e10 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e11 (u0 : M) (u1 : M) : Prop := (t0 (e1 u1) (e10 u0 u1))
  let e12 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e8 u0 u2) (e10 u1 u2))
  let e13  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e14 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e2 u0 u1) (e13))
  let e15 (u0 : M) : Prop := (t1 (e0 u0))
  let e16 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e17 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e16 u0 u1) (a0))
  let e18 (u0 : M) (u1 : M) : Prop := (t2 (e15 u0) (e17 u0 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t2 (e4) (e18 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t3 (e8 u0 u1) (e3 u0 u1))
  let e21 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e19 u0 u1) (e3 u0 u2))
  let e22 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e3 u0 u2) (e10 u1 u2))
  let e23 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e14 u0 u2) (e10 u1 u2))
  let e24 (u0 : M) (u1 : M) : Prop := (t5 (e0 u0) (e5 u1) (e17 u0 u1))
  let e25 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e24 u0 u1) (e23 u0 u1 u2))
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e4) (e25 u0 u1 u2))
  let e27 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e16 u0 u1) (e13))
  let e28 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e27 u0 u1) (e23 u0 u1 u2))
  let e29 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e28 u0 u1 x0_0)))
  let e30 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e29 u0 x0_0)))
  let e32  : Prop := (t0 (e4) ((show Prop from (t72 (M := M) (e13)))))
  have v0 := fun z0 : M => fun z1 : M => p2296 (M := M) (a0) (a1) (a2) z0 z1
  have v1 := fun z0 : M => fun z1 : M => p2296 (M := M) (a0) (a1) (a2) z0 z1
  have v2 := fun z0 : M => fun z1 : M => p303 (e0 z0) (e1 z1) (e3 z0 z1)
  have v3 := fun z0 : M => fun z1 : M => p66 (e4) (e0 z0) (e5 z1)
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e7 z0 z1) (e0 z0) (e9 z0 z2) (v2 z0 z2) (v3 z0 z1)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e7 z0 z1) (e8 z0 z2) (e1 z2) (e10 z1 z2) (v4 z0 z1 z2)
  have v6 := fun z0 : M => fun z1 : M => p344 (M := M) z0 (a2) z1
  have v7 := fun z0 : M => fun z1 : M => p67 (e4) (e0 z0) (e5 z1)
  have v8 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e7 z0 z1) (e5 z1) (e11 z1 z2) (v6 z1 z2) (v7 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => fun z2 : M => p120 (e7 z0 z1) (e11 z1 z2) (e12 z0 z1 z2) (v5 z0 z1 z2) (v8 z0 z1 z2)
  have v10 := fun z0 : M => fun z1 : M => fun z2 : M => p161 (e7 z0 z1) (e14 z0 z2) (e8 z0 z2) (e10 z1 z2) (v1 z0 z2) (v9 z0 z1 z2)
  have v11 := fun z0 : M => fun z1 : M => p304 (e0 z0) (e1 z1) (e3 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p66 (e4) (e15 z0) (e17 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e19 z0 z1) (e15 z0) (e20 z0 z2) (v11 z0 z2) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => fun z2 : M => p191 (e19 z0 z1) (e8 z0 z2) (e3 z0 z2) (e10 z1 z2) (v13 z0 z1 z2)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p64 (e4) (e18 z0 z1) (e3 z0 z2)
  have v16 := fun z0 : M => fun z1 : M => p67 (e4) (e15 z0) (e17 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e19 z0 z1) (e3 z0 z2) (e17 z0 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e19 z0 z1) (e3 z0 z2)
  have v19 := fun z0 : M => fun z1 : M => fun z2 : M => p1311 (M := M) (a0) (e21 z0 z1 z2) z0 z1 z2 (v15 z0 z1 z2) (v17 z0 z1 z2) (v18 z0 z1 z2)
  have v20 := fun z0 : M => fun z1 : M => fun z2 : M => p84 (e19 z0 z1) (e3 z0 z2) (e10 z1 z2) (v19 z0 z1 z2)
  have v21 := fun z0 : M => fun z1 : M => fun z2 : M => p120 (e19 z0 z1) (e22 z0 z1 z2) (e12 z0 z1 z2) (v14 z0 z1 z2) (v20 z0 z1 z2)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p161 (e19 z0 z1) (e14 z0 z2) (e8 z0 z2) (e10 z1 z2) (v1 z0 z2) (v21 z0 z1 z2)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p253 (e4) (e6 z0 z1) (e18 z0 z1) (e23 z0 z1 z2) (v10 z0 z1 z2) (v22 z0 z1 z2)
  have v24 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e26 z0 z1 z2)))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e26 z0 z1 z2)))) from v23)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => p161 (e4) (e27 z0 z1) (e24 z0 z1) (e23 z0 z1 z2) (v0 z0 z1) (v24 z0 z1 z2)
  have v26 := fun z0 : M => fun z1 : M => p338 (M := M) (e4) (fun w0 : M => (e28 z0 z1 w0)) ((fun w0 : M => v25 z0 z1 w0))
  have v27 := fun z0 : M => p338 (M := M) (e4) (fun w0 : M => (e29 z0 w0)) ((fun w0 : M => v26 z0 w0))
  have v28 := p338 (M := M) (e4) (fun w0 : M => (e30 w0)) ((fun w0 : M => v27 w0))
  have v29 : (e32) := (show (e32) from v28)
  exact v29
-- Actual MMB 2300 writeres
theorem p2300 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t17 (M := M) (t136 (a0) (a1) (a2)) (t20 (M := M) (t81 (M := M) (a0) (t15 (M := M) (fun x3_0 : M => (t13 (M := M) x3_0 (a1))))) (t120 (t122 (M := M) (t63 (M := M) (a1) (a2)))))) := by
  let e0  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) : M := (t64 (M := M) u0)
  let e3 (u0 : M) : M := (t65 (M := M) u0)
  let e4 (u0 : M) : M := (t63 (M := M) (e2 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e0))
  let e6 (u0 : M) : Prop := (t13 (M := M) u0 (a1))
  let e7  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e8  : (M → Prop) := (t81 (M := M) (a0) (e7))
  let e9  : M := (t63 (M := M) (a1) (a2))
  let e11  : (M → Prop) := (t120 ((show M from (t122 (M := M) (e9)))))
  let e12  : (M → Prop) := (t20 (M := M) (e8) (e11))
  let e13 (u0 : M) : Prop := (t16 (M := M) u0 (e12))
  let e14 (u0 : M) : Prop := (t10 (M := M) (e4 u0) u0)
  let e15 (u0 : M) : Prop := (t3 (e5 u0) (e1 u0))
  let e16 (u0 : M) : Prop := (t3 (e5 u0) (e13 u0))
  let e17 (u0 : M) : Prop := (t3 (e1 u0) (e13 u0))
  let e18 (u0 : M) : Prop := (t0 (e16 u0) (e17 u0))
  let e19 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a1))
  let e20 (u0 : M) : Prop := (t10 (M := M) (e3 u0) (a2))
  let e21 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (a0))
  let e22 (u0 : M) : Prop := (t5 (e19 u0) (e20 u0) (e21 u0))
  let e23 (u0 : M) : Prop := (t3 (e5 u0) (e22 u0))
  let e24 (u0 : M) : Prop := (t3 (e22 u0) (e13 u0))
  let e25 (u0 : M) : Prop := (t0 (e24 u0) (e16 u0))
  let e26 (u0 : M) : Prop := (t1 (e19 u0))
  let e27 (u0 : M) : Prop := (t2 (e26 u0) (e21 u0))
  let e28 (u0 : M) : Prop := (t2 (e19 u0) (e20 u0))
  let e29 (u0 : M) : Prop := (t4 (e27 u0) (e28 u0))
  let e30 (u0 : M) : Prop := (t3 (e22 u0) (e29 u0))
  let e31 (u0 : M) : Prop := (t3 (e29 u0) (e13 u0))
  let e32 (u0 : M) : Prop := (t0 (e31 u0) (e24 u0))
  let e33 (u0 : M) : Prop := (t16 (M := M) (e2 u0) (e7))
  let e34 (u0 : M) : Prop := (t2 (e21 u0) (e33 u0))
  let e35 (u0 : M) : Prop := (t4 (e34 u0) (e28 u0))
  let e36 (u0 : M) : Prop := (t2 (e21 u0) (e26 u0))
  let e37 (u0 : M) : Prop := (t3 (e27 u0) (e36 u0))
  let e38 (u0 : M) : Prop := (t3 (e34 u0) (e36 u0))
  let e39 (u0 : M) : Prop := (t3 (e27 u0) (e34 u0))
  let e40 (u0 : M) : Prop := (t0 (e38 u0) (e39 u0))
  let e41 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (e2 u0))
  let e42 (u0 : M) (u1 : M) : Prop := (t3 (e6 u1) (e26 u0))
  let e43 (u0 : M) (u1 : M) : Prop := (t0 (e41 u0 u1) (e42 u0 u1))
  let e44 (u0 : M) : Prop := (t3 (e29 u0) (e35 u0))
  let e45 (u0 : M) : Prop := (t3 (e13 u0) (e35 u0))
  let e46 (u0 : M) : Prop := (t0 (e45 u0) (e31 u0))
  let e47 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e12))
  let e48 (u0 : M) : Prop := (t3 (e47 u0) (e13 u0))
  let e49 (u0 : M) : Prop := (t3 (e47 u0) (e35 u0))
  let e50 (u0 : M) : Prop := (t0 (e49 u0) (e45 u0))
  let e51 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e8))
  let e52 (u0 : M) : Prop := (t16 (M := M) (e4 u0) (e11))
  let e53 (u0 : M) : Prop := (t4 (e51 u0) (e52 u0))
  let e54 (u0 : M) : Prop := (t3 (e47 u0) (e53 u0))
  let e55 (u0 : M) : Prop := (t3 (e53 u0) (e35 u0))
  let e56 (u0 : M) : Prop := (t0 (e55 u0) (e49 u0))
  let e57 (u0 : M) : Prop := (t3 (e51 u0) (e34 u0))
  let e58 (u0 : M) : Prop := (t3 (e52 u0) (e28 u0))
  let e59 (u0 : M) : Prop := (t0 (e58 u0) (e55 u0))
  let e60 (u0 : M) : Prop := (t10 (M := M) (e4 u0) (e9))
  let e61 (u0 : M) : Prop := (t3 (e52 u0) (e60 u0))
  let e62 (u0 : M) : Prop := (t3 (e60 u0) (e28 u0))
  let e63 (u0 : M) : Prop := (t0 (e62 u0) (e58 u0))
  have v0 := fun z0 : M => p151 (e1 z0) (e5 z0) (e13 z0)
  have v1 := fun z0 : M => p572 (M := M) (e0) (e4 z0) z0
  have v2 := fun z0 : M => p1279 (M := M) z0
  have v3 := fun z0 : M => b3 (e14 z0) (e15 z0) (v1 z0) (v2 z0)
  have v4 := fun z0 : M => b3 (e15 z0) (e18 z0) (v0 z0) (v3 z0)
  have v5 := fun z0 : M => p149 (e5 z0) (e22 z0) (e13 z0)
  have v6 := fun z0 : M => p2296 (M := M) (a0) (a1) (a2) (e2 z0) (e3 z0)
  have v7 := fun z0 : M => b3 (e23 z0) (e25 z0) (v5 z0) (v6 z0)
  have v8 := fun z0 : M => p149 (e22 z0) (e29 z0) (e13 z0)
  have v9 := fun z0 : M => p267 (e28 z0) (e27 z0)
  have v10 : (∀ z0 : M, (e30 z0)) := (show (∀ z0 : M, (e30 z0)) from v9)
  have v11 := fun z0 : M => b3 (e30 z0) (e32 z0) (v8 z0) (v10 z0)
  have v12 := fun z0 : M => p152 (e29 z0) (e35 z0) (e13 z0)
  have v13 := fun z0 : M => p246 (e27 z0) (e34 z0) (e28 z0)
  have v14 := fun z0 : M => p152 (e27 z0) (e36 z0) (e34 z0)
  have v15 := fun z0 : M => p177 (e26 z0) (e21 z0)
  have v16 := fun z0 : M => b3 (e37 z0) (e40 z0) (v14 z0) (v15 z0)
  have v17 := fun z0 : M => fun z1 : M => p512 (M := M) z1 (e2 z0) (a1)
  have v18 : (∀ z0 : M, (∀ z1 : M, (e43 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e43 z0 z1))) from v17)
  have v19 := fun z0 : M => p593 (M := M) (e2 z0) (fun w0 : M => (e6 w0)) (e26 z0) ((fun w0 : M => v18 z0 w0))
  have v20 := fun z0 : M => p204 (e21 z0) (e33 z0) (e26 z0) (v19 z0)
  have v21 := fun z0 : M => b3 (e38 z0) (e39 z0) (v16 z0) (v20 z0)
  have v22 := fun z0 : M => b3 (e39 z0) (e44 z0) (v13 z0) (v21 z0)
  have v23 := fun z0 : M => b3 (e44 z0) (e46 z0) (v12 z0) (v22 z0)
  have v24 := fun z0 : M => p151 (e13 z0) (e47 z0) (e35 z0)
  have v25 := fun z0 : M => p572 (M := M) (e12) (e4 z0) z0
  have v26 := fun z0 : M => b3 (e14 z0) (e48 z0) (v25 z0) (v2 z0)
  have v27 := fun z0 : M => b3 (e48 z0) (e50 z0) (v24 z0) (v26 z0)
  have v28 := fun z0 : M => p149 (e47 z0) (e53 z0) (e35 z0)
  have v29 := fun z0 : M => p638 (M := M) (e8) (e11) (e4 z0)
  have v30 := fun z0 : M => b3 (e54 z0) (e56 z0) (v28 z0) (v29 z0)
  have v31 := fun z0 : M => p244 (e51 z0) (e34 z0) (e52 z0) (e28 z0)
  have v32 := fun z0 : M => p1424 (M := M) (a0) (e7) (e2 z0) (e3 z0)
  have v33 := fun z0 : M => b3 (e57 z0) (e59 z0) (v31 z0) (v32 z0)
  have v34 := fun z0 : M => p149 (e52 z0) (e60 z0) (e28 z0)
  have v35 := fun z0 : M => p2104 (M := M) (e4 z0) (e9)
  have v36 := fun z0 : M => b3 (e61 z0) (e63 z0) (v34 z0) (v35 z0)
  have v37 := fun z0 : M => p1253 (M := M) (e2 z0) (a1) (e3 z0) (a2)
  have v38 := fun z0 : M => b3 (e62 z0) (e58 z0) (v36 z0) (v37 z0)
  have v39 := fun z0 : M => b3 (e58 z0) (e55 z0) (v33 z0) (v38 z0)
  have v40 := fun z0 : M => b3 (e55 z0) (e49 z0) (v30 z0) (v39 z0)
  have v41 := fun z0 : M => b3 (e49 z0) (e45 z0) (v27 z0) (v40 z0)
  have v42 := fun z0 : M => b3 (e45 z0) (e31 z0) (v23 z0) (v41 z0)
  have v43 := fun z0 : M => b3 (e31 z0) (e24 z0) (v11 z0) (v42 z0)
  have v44 := fun z0 : M => b3 (e24 z0) (e16 z0) (v7 z0) (v43 z0)
  have v45 := fun z0 : M => b3 (e16 z0) (e17 z0) (v4 z0) (v44 z0)
  have v46 := p586 (M := M) (e0) (e12) ((fun w2 : M => v45 w2))
  exact v46
-- Actual MMB 2301 writefin
theorem p2301 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t0 (t49 (M := M) (a0)) (t49 (M := M) (t136 (a0) (a1) (a2)))) := by
  let e0  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e1 (u0 : M) : Prop := (t13 (M := M) u0 (a1))
  let e2  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : (M → Prop) := (t81 (M := M) (a0) (e2))
  let e5  : M := (t122 (M := M) ((show M from (t63 (M := M) (a1) (a2)))))
  let e6  : (M → Prop) := (t120 (e5))
  let e7  : (M → Prop) := (t20 (M := M) (e3) (e6))
  let e10  : Prop := (t49 (M := M) (e7))
  let e12  : Prop := (t49 (M := M) (a0))
  let e13  : Prop := (t49 (M := M) (e6))
  have v0 := p970 (M := M) (e0) (e7)
  have v1 := p2300 (M := M) (a0) (a1) (a2)
  have v2 := ((v0) (v1))
  have v3 := p1058 (M := M) (e3) (e6)
  have v4 := p1427 (M := M) (e2) (a0)
  have v5 := p2090 (M := M) (e5)
  have v6 := p4 (e12) (e13) (v5)
  have v7 := p15 (e12) ((show Prop from (t49 (M := M) (e3)))) (e13) (e10) (v3) (v4) (v6)
  have v8 := p154 (e12) (e10) ((show Prop from (t49 (M := M) (e0)))) (v2) (v7)
  exact v8
-- Actual MMB 2302 dmwrite
theorem p2302 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (t17 (M := M) (t76 (M := M) (t136 (a0) (a1) (a2))) (t20 (M := M) (t76 (M := M) (a0)) (t120 (t122 (M := M) (a1))))) := by
  let e0  : (M → Prop) := (t136 (a0) (a1) (a2))
  let e1  : (M → Prop) := (t76 (M := M) (e0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e3 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e4  : (M → Prop) := (t76 (M := M) (a0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (e4))
  let e6 (u0 : M) : Prop := (t4 (e3 u0) (e5 u0))
  let e8  : (M → Prop) := (t120 ((show M from (t122 (M := M) (a1)))))
  let e9  : (M → Prop) := (t20 (M := M) (e4) (e8))
  let e10 (u0 : M) : Prop := (t16 (M := M) u0 (e9))
  let e11 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e12 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e13 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (a0))
  let e14 (u0 : M) : Prop := (t1 (e3 u0))
  let e15 (u0 : M) (u1 : M) : Prop := (t5 (e3 u0) (e11 u1) (e13 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (e6 u0))
  let e17 (u0 : M) (u1 : M) : Prop := (t16 (M := M) (e12 u0 u1) (e0))
  let e18 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e17 u0 x0_0)))
  let e19  : Prop := (t10 (M := M) (a2) (a2))
  let e20 (u0 : M) : M := (t63 (M := M) u0 (a2))
  let e21 (u0 : M) : Prop := (t16 (M := M) (e20 u0) (a0))
  let e22 (u0 : M) : Prop := (t5 (e3 u0) (e19) (e21 u0))
  let e23 (u0 : M) : Prop := (t16 (M := M) (e20 u0) (e0))
  let e24 (u0 : M) : Prop := (t0 (e3 u0) (e2 u0))
  let e25 (u0 : M) (u1 : M) : Prop := (t0 (e17 u0 u1) (e2 u0))
  let e26 (u0 : M) (u1 : M) : Prop := (t0 (e13 u0 u1) (e2 u0))
  let e27 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e13 u0 x0_0)))
  let e28 (u0 : M) : Prop := (t0 (e14 u0) (e2 u0))
  let e29 (u0 : M) : Prop := (t0 (e6 u0) (e28 u0))
  let e30 (u0 : M) : Prop := (t3 (e2 u0) (e6 u0))
  let e31 (u0 : M) : Prop := (t3 (e10 u0) (e6 u0))
  let e32 (u0 : M) : Prop := (t3 (e2 u0) (e10 u0))
  let e33 (u0 : M) : Prop := (t0 (e31 u0) (e32 u0))
  let e34 (u0 : M) : Prop := (t16 (M := M) u0 (e8))
  let e35 (u0 : M) : Prop := (t4 (e5 u0) (e34 u0))
  let e36 (u0 : M) : Prop := (t3 (e10 u0) (e35 u0))
  let e37 (u0 : M) : Prop := (t3 (e35 u0) (e6 u0))
  let e38 (u0 : M) : Prop := (t0 (e37 u0) (e31 u0))
  let e39 (u0 : M) : Prop := (t4 (e34 u0) (e5 u0))
  let e40 (u0 : M) : Prop := (t3 (e35 u0) (e39 u0))
  let e41 (u0 : M) : Prop := (t3 (e39 u0) (e6 u0))
  let e42 (u0 : M) : Prop := (t0 (e41 u0) (e37 u0))
  let e43 (u0 : M) : Prop := (t3 (e34 u0) (e3 u0))
  have v0 := fun z0 : M => p152 (e2 z0) (e6 z0) (e10 z0)
  have v1 := fun z0 : M => p1388 (M := M) (e0) z0
  have v2 := fun z0 : M => fun z1 : M => p2296 (M := M) (a0) (a1) (a2) z0 z1
  have v3 := fun z0 : M => fun z1 : M => p1390 (M := M) (a0) z0 z1
  have v4 := fun z0 : M => fun z1 : M => p304 (e3 z0) (e11 z1) (e13 z0 z1)
  have v5 := fun z0 : M => fun z1 : M => p106 (e14 z0) (e15 z0 z1) (e13 z0 z1) (v4 z0 z1)
  have v6 := fun z0 : M => fun z1 : M => p18 (e14 z0) (e15 z0 z1) (e13 z0 z1) (e5 z0) (v3 z0 z1) (v5 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p23 (e14 z0) (e15 z0 z1) (e5 z0) (v6 z0 z1)
  have v8 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) from v7)
  have v9 := fun z0 : M => fun z1 : M => p155 (e17 z0 z1) (e15 z0 z1) (e6 z0) (v2 z0 z1) (v8 z0 z1)
  have v10 := fun z0 : M => p339 (M := M) (fun w0 : M => (e17 z0 w0)) (e6 z0) ((fun w0 : M => v9 z0 w0))
  have v11 := fun z0 : M => p155 (e2 z0) (e18 z0) (e6 z0) (v1 z0) (v10 z0)
  have v12 := fun z0 : M => p1390 (M := M) (e0) z0 (a2)
  have v13 := fun z0 : M => p2296 (M := M) (a0) (a1) (a2) z0 (a2)
  have v14 := p340 (M := M) (a2)
  have v15 := fun z0 : M => p303 (e3 z0) (e19) (e21 z0)
  have v16 := fun z0 : M => p122 (e3 z0) (e19) (e22 z0) (v14) (v15 z0)
  have v17 := fun z0 : M => p154 (e3 z0) (e22 z0) (e23 z0) (v13 z0) (v16 z0)
  have v18 := fun z0 : M => p10 (e3 z0) (e23 z0) (e2 z0) (v12 z0) (v17 z0)
  have v19 := fun z0 : M => p4 (e6 z0) (e24 z0) (v18 z0)
  have v20 := fun z0 : M => p1388 (M := M) (a0) z0
  have v21 := fun z0 : M => fun z1 : M => p1390 (M := M) (e0) z0 z1
  have v22 := fun z0 : M => fun z1 : M => p157 (e14 z0) (e17 z0 z1) (e15 z0 z1) (e13 z0 z1) (v2 z0 z1) (v4 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p191 (e14 z0) (e17 z0 z1) (e13 z0 z1) (e2 z0) (v22 z0 z1)
  have v24 := fun z0 : M => fun z1 : M => p121 (e14 z0) (e25 z0 z1) (e26 z0 z1) (v21 z0 z1) (v23 z0 z1)
  have v25 := fun z0 : M => p424 (M := M) (e14 z0) (fun w0 : M => (e13 z0 w0)) (e2 z0) ((fun w0 : M => v24 z0 w0))
  have v26 := fun z0 : M => p161 (e14 z0) (e5 z0) (e27 z0) (e2 z0) (v20 z0) (v25 z0)
  have v27 := fun z0 : M => p5 (e14 z0) (e5 z0) (e2 z0) (v26 z0)
  have v28 : (∀ z0 : M, (e29 z0)) := (show (∀ z0 : M, (e29 z0)) from v27)
  have v29 := fun z0 : M => p43 (e6 z0) (e3 z0) (e2 z0) (v19 z0) (v28 z0)
  have v30 := fun z0 : M => p112 (e2 z0) (e6 z0) (v11 z0) (v29 z0)
  have v31 := fun z0 : M => b3 (e30 z0) (e33 z0) (v0 z0) (v30 z0)
  have v32 := fun z0 : M => p149 (e10 z0) (e35 z0) (e6 z0)
  have v33 := fun z0 : M => p638 (M := M) (e4) (e8) z0
  have v34 := fun z0 : M => b3 (e36 z0) (e38 z0) (v32 z0) (v33 z0)
  have v35 := fun z0 : M => p149 (e35 z0) (e39 z0) (e6 z0)
  have v36 := fun z0 : M => p267 (e5 z0) (e34 z0)
  have v37 := fun z0 : M => b3 (e40 z0) (e42 z0) (v35 z0) (v36 z0)
  have v38 := fun z0 : M => p246 (e34 z0) (e3 z0) (e5 z0)
  have v39 := fun z0 : M => p2104 (M := M) z0 (a1)
  have v40 := fun z0 : M => b3 (e43 z0) (e41 z0) (v38 z0) (v39 z0)
  have v41 := fun z0 : M => b3 (e41 z0) (e37 z0) (v37 z0) (v40 z0)
  have v42 := fun z0 : M => b3 (e37 z0) (e31 z0) (v34 z0) (v41 z0)
  have v43 := fun z0 : M => b3 (e31 z0) (e32 z0) (v31 z0) (v42 z0)
  have v44 := p586 (M := M) (e1) (e9) ((fun w2 : M => v43 w2))
  exact v44
-- Actual MMB 2303 rnwrite
theorem p2306 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t137 (a1) (a3)) (t137 (a2) (a4)))) := by
  let e0  : M := (t28 (M := M))
  let e1 (u0 : M) : (M → Prop) := (t120 u0)
  let e2 (u0 : M) : M := (t84 (M := M) (a1) u0)
  let e3 (u0 : M) : M := (t84 (M := M) (a2) u0)
  let e4 (u0 : M) (u1 : M) : (M → Prop) := (t136 (e1 u0) u1 (e2 u0))
  let e5 (u0 : M) (u1 : M) : (M → Prop) := (t136 (e1 u0) u1 (e3 u0))
  let e6 (u0 : M) (u1 : M) : M := (t121 (e4 u0 u1))
  let e7 (u0 : M) (u1 : M) : M := (t121 (e5 u0 u1))
  let e8 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e6 x0_0 u0)))
  let e9 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e15  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t137 (a1) (a3)))) ((show M from (t137 (a2) (a4))))))))
  have v0 := p354 (M := M) (a0) (e0)
  have v1 := fun z0 : M => p1477 (M := M) (a0) (a1) (a2) z0 (h0)
  have v2 := fun z0 : M => fun z1 : M => p2294 (M := M) (a0) (e1 z0) z1 (e2 z0) (e3 z0) (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p2091 (M := M) (a0) (e4 z0 z1) (e5 z0 z1) (v2 z0 z1)
  have v4 := fun z0 : M => p1436 (M := M) (a0) (fun w1 : M => (e6 w1 z0)) (fun w1 : M => (e7 w1 z0)) ((fun w1 : M => v3 w1 z0))
  have v5 := p1530 (M := M) (a0) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v4 w1))
  have v6 := p1917 (M := M) (a0) (e0) (e0) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (e8 x0_0))))) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (e9 x0_0))))) (a3) (a4) (v0) (v5) (h1)
  have v7 : (e15) := (show (e15) from v6)
  exact v7
-- Actual MMB 2307 srecauxeq
theorem p2310 (a0 : Prop) (a1 : (M → Prop)) (a2 : M) (a3 : M) (h0 : (t0 (a0) (t10 (M := M) (a2) (a3)))) : (t0 (a0) (t10 (M := M) (t137 (a1) (a2)) (t137 (a1) (a3)))) := by
  have v0 := p562 (M := M) (a0) (a1)
  have v1 := p2306 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 2311 srecauxeq2
theorem p2312 (a0 : (M → Prop))  : (t10 (M := M) (t137 (a0) (t28 (M := M))) (t28 (M := M))) := by
  let e0 (u0 : M) : (M → Prop) := (t120 u0)
  let e1 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e2 (u0 : M) (u1 : M) : (M → Prop) := (t136 (e0 u1) u0 (e1 u1))
  let e3 (u0 : M) (u1 : M) : M := (t121 (e2 u0 u1))
  let e4 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e6  : M := (t28 (M := M))
  let e8  : Prop := (t10 (M := M) ((show M from (t137 (a0) (e6)))) (e6))
  have v0 := p1925 (M := M) ((show (M → Prop) from (t89 (M := M) (fun x0_0 : M => (e4 x0_0))))) (e6)
  have v1 : (e8) := (show (e8) from v0)
  exact v1

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralFunctionUpdateCertificate (from ProofSources/ModelLiteralFunctionUpdateCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalFunctionUpdate_member (k s a b : M) :
 t136 (t120 s) a b k ↔
 ((t64 k=a ∧ t65 k=b) ∨ (t64 k≠a ∧ t120 s k)) := by
 have hp : t63 (t64 k) (t65 k)=k := by
  rw [literalPair_modelCantor,literalFst_modelUnpairLeft,literalSnd_modelUnpairRight]
  exact modelUnpair_reconstruct k
 simp [t136,t73,t15,t16,t25,t14,t8,t0,t10,t5,t4,t2,t1,hp,or_iff_not_imp_left]
def literalFunctionUpdatePredicate : ArithmeticSemiformula Nat 4 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 4)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 5)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 4)])) (literalBitMembershipFormula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))))))))
lemma literalFunctionUpdatePredicate_eval (e : Nat → M) (k s a b : M) :
 literalFunctionUpdatePredicate.Eval ![k,s,a,b] e ↔ t136 (t120 s) a b k := by
 have hl (x k:M) : unpairLeftGraph.val.Evalb ![x,k] ↔ x=t64 k := by
  rw [literalFst_modelUnpairLeft]; exact graphValue_spec unpairLeftGraph unpairLeftGraph_total x ![k]
 have hr (x k:M) : unpairRightGraph.val.Evalb ![x,k] ↔ x=t65 k := by
  rw [literalSnd_modelUnpairRight]; exact graphValue_spec unpairRightGraph unpairRightGraph_total x ![k]
 simp [literalFunctionUpdatePredicate,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 simp only [hl,hr,literalBitMembershipFormula_eval,exists_eq_left]
 exact (literalFunctionUpdate_member k s a b).symm

def literalFunctionUpdateCodePredicate : ArithmeticSemiformula Nat 4 :=
 (∀¹ ((literalBitMembershipFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) 🡘 (literalFunctionUpdatePredicate ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))))))
lemma literalFunctionUpdateCodePredicate_eval (e : Nat → M) (c s a b : M) :
 literalFunctionUpdateCodePredicate.Eval ![c,s,a,b] e ↔ t17 (t120 c) (t136 (t120 s) a b) := by
 rw [literalSetExtensional_iff]
 simp [literalFunctionUpdateCodePredicate,Semiformula.eval_rew,LogicalConnective.iff,Function.comp_def,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv, ←iff_def]
 simp only [literalBitMembershipFormula_eval,literalFunctionUpdatePredicate_eval]

def literalFunctionUpdateCode_certificate (e : Nat → M) :
 FunctionGraphCertificate e 3 (fun v=>t121 (t136 (t120 (v 0)) (v 1) (v 2))) := by
 let q : FormulaCertificate e 4 (fun v=>t17 (t120 (v 0)) (t136 (t120 (v 1)) (v 2) (v 3))) := {
  formula := literalFunctionUpdateCodePredicate
  correct := by
   intro v
   have hv : ![v 0,v 1,v 2,v 3]=v := by
    funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.elim0 m) l) k) j) i
   rw [←hv]
   exact (literalFunctionUpdateCodePredicate_eval e (v 0) (v 1) (v 2) (v 3)).symm }
 exact FunctionGraphCertificate.ofDescription q
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelFixedUpdateCertificate (from ProofSources/ModelFixedUpdateCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma fixedTriple_eval (φ : ArithmeticSemiformula Nat 4) (e : Nat → M) (x : M) :
 (Rew.bind (L:=ℒₒᵣ) ![#0,Semiterm.fvar 0,Semiterm.fvar 1,Semiterm.fvar 2] Semiterm.fvar ▹ φ).Eval ![x] e ↔ φ.Eval ![x,e 0,e 1,e 2] e := by
 rw [Semiformula.eval_rew]
 have hm : (fun i=>Semiterm.val (L:=ℒₒᵣ) ![x] e (![#0,Semiterm.fvar 0,Semiterm.fvar 1,Semiterm.fvar 2] i : ArithmeticSemiterm Nat 1)) = ![x,e 0,e 1,e 2] := by
   funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.elim0 m) l) k) j) i
 change φ.Eval (fun i=>Semiterm.val (L:=ℒₒᵣ) ![x] e (![#0,Semiterm.fvar 0,Semiterm.fvar 1,Semiterm.fvar 2] i : ArithmeticSemiterm Nat 1)) e ↔ _
 rw [hm]
def fixedUpdate_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t136 (t120 (e 0)) (e 1) (e 2) (v 0)) where
 formula := Rew.bind (L:=ℒₒᵣ) ![#0,Semiterm.fvar 0,Semiterm.fvar 1,Semiterm.fvar 2] Semiterm.fvar ▹ literalFunctionUpdatePredicate
 correct := by
   intro v
   have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
   rw [←hv,fixedTriple_eval]
   exact (literalFunctionUpdatePredicate_eval e (v 0) (e 0) (e 1) (e 2)).symm
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralRecnCertificate (from ProofSources/ModelLiteralRecnCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def literalRecnFormula (rr : ArithmeticSemiformula Nat 3) : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (literalPairGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.numeral 0) :> ((Semiterm.fvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (rr ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (unpairRightGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))))))
noncomputable def literalRecn_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t112 (e 0) A (v 0)) := by
 let step := literalRecnStep_certificate a
 let rr := literalRecursionBinary_certificate step
 refine ⟨literalRecnFormula rr.formula,?_⟩
 intro v y
 have hr (z n i:M) : rr.formula.Eval ![z,n,i] e ↔ z=t110 i (t82 (fun x=>t63 (t29 (t64 x)) (t84 A x))) n := rr.correct ![n,i] z
 have hs (z r:M) : unpairRightGraph.val.Evalb ![z,r] ↔ z=t65 r := by
  rw [literalSnd_modelUnpairRight]; exact graphValue_spec unpairRightGraph unpairRightGraph_total z ![r]
 simp [literalRecnFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,literalPairGraph_eval,hr,hs,exists_eq_left]
 simp [t112,t111,t28,numeral_eq_natCast,Matrix.empty_eq]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralHistoryStepCertificate (from ProofSources/ModelLiteralHistoryStepCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalGraph_pair_member (F : M → M) (x y : M) :
 t82 F (t63 x y) ↔ y=F x := by
 change (¬∀a,¬(t63 x y=t63 a (F a))) ↔ _
 rw [not_forall]
 simp only [not_not]
 constructor
 · rintro ⟨a,h⟩
   have hx := congrArg (t64 (M:=M)) h
   have hy := congrArg (t65 (M:=M)) h
   change t64 (t63 x y)=t64 (t63 a (F a)) at hx
   rw [p1277,p1277] at hx
   rw [p1278,p1278] at hy
   simpa [←hx] using hy
 · intro h; exact ⟨x,by rw [h]⟩
lemma literalHistoryStep_member (A : M → Prop) (k : M) :
 t89 (fun a=>t82 (fun s=>t121 (t136 (t120 s) a (t84 A s)))) k ↔
 t65 k=t121 (t136 (t120 (t65 (t64 k))) (t64 (t64 k)) (t84 A (t65 (t64 k)))) := by
 simp [t89,t73,t15,t16,t25,t14,t8,t0,t10,literalGraph_pair_member]
def literalHistoryStepFormula (app : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (app ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) ((descriptionGraph literalFunctionUpdateCodePredicate) ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![]))))))))))))))))
noncomputable def literalHistoryStep_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t89 (fun key=>t82 (fun s=>t121 (t136 (t120 s) key (t84 A s)))) (v 0)) := by
 let app := literalApply_certificate a
 refine ⟨literalHistoryStepFormula app.formula,?_⟩
 intro v
 rw [literalHistoryStep_member]
 have hl (x k:M) : unpairLeftGraph.val.Evalb ![x,k] ↔ x=t64 k := by
  rw [literalFst_modelUnpairLeft]; exact graphValue_spec unpairLeftGraph unpairLeftGraph_total x ![k]
 have hr (x k:M) : unpairRightGraph.val.Evalb ![x,k] ↔ x=t65 k := by
  rw [literalSnd_modelUnpairRight]; exact graphValue_spec unpairRightGraph unpairRightGraph_total x ![k]
 have ha (y s:M) : app.formula.Eval ![y,s] e ↔ y=t84 A s := app.correct ![s] y
 have hu (y s key z:M) : (descriptionGraph literalFunctionUpdateCodePredicate).Eval ![y,s,key,z] e ↔ y=t121 (t136 (t120 s) key z) :=
  (literalFunctionUpdateCode_certificate e).correct ![s,key,z] y
 simp [literalHistoryStepFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons']
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv,hl,hr,ha,hu,exists_eq_left]
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2313 (from ProofSources/ModelReplay2313.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2313 srecauxS
theorem p2313 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t17 (M := M) (t120 (t137 (a0) (t29 (M := M) (a1)))) (t136 (t120 (t137 (a0) (a1))) (a1) (t84 (M := M) (a0) (t137 (a0) (a1))))) := by
  let e0  : M := (t137 (a0) (a1))
  let e1  : (M → Prop) := (t120 (e0))
  let e2  : M := (t84 (M := M) (a0) (e0))
  let e3  : (M → Prop) := (t136 (e1) (a1) (e2))
  let e5  : M := (t137 (a0) ((show M from (t29 (M := M) (a1)))))
  let e10  : M := (t121 (e3))
  let e13 (u0 : M) : (M → Prop) := (t120 u0)
  let e14 (u0 : M) : M := (t84 (M := M) (a0) u0)
  let e15 (u0 : M) (u1 : M) : (M → Prop) := (t136 (e13 u1) u0 (e14 u1))
  let e16 (u0 : M) (u1 : M) : M := (t121 (e15 u0 u1))
  let e17 (u0 : M) : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e16 u0 x0_0)))
  let e18  : (M → Prop) := (t89 (M := M) (fun x0_0 : M => (e17 x0_0)))
  let e19  : M := (t28 (M := M))
  let e22  : M := (t84 (M := M) (e18) ((show M from (t63 (M := M) (a1) ((show M from (t112 (M := M) (e19) (e18) (a1))))))))
  let e23  : Prop := (t10 (M := M) (e5) (e22))
  let e24  : Prop := (t10 (M := M) (e22) (e10))
  let e26 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e27 (u0 : M) : Prop := (t10 (M := M) u0 (e0))
  let e28 (u0 : M) (u1 : M) : Prop := (t2 (e26 u0) (e27 u1))
  let ee : Nat → M := fun i => Nat.casesOn i (e0) (fun i => Nat.casesOn i a1 (fun _ => e2))
  let updateCertificate : ZF209.MM0ModelPeano.FormulaCertificate ee 1 (fun v => e3 (v 0)) := fixedUpdate_certificate ee
  have v0 := p2098 (M := M) ee (e3) (e5) updateCertificate
  have v1 := p2301 (M := M) (e1) (a1) (e2)
  have v2 := p2090 (M := M) (e0)
  have v3 := ((v1) (v2))
  have v4 := ((v0) (v3))
  have v5 := p342 (M := M) (e5) (e22) (e10)
  have v6 := p1926 (M := M) e (e18) (a1) (e19) (literalHistoryStep_certificate predicate)
  have v7 : (e23) := (show (e23) from v6)
  have v8 := ((v5) (v7))
  have v9 := fun z0 : M => fun z1 : M => p54 (e26 z0) (e27 z1)
  have v10 := fun z0 : M => fun z1 : M => p2015 (M := M) (e28 z0 z1) z1 (e0) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p53 (e26 z0) (e27 z1)
  have v12 := fun z0 : M => fun z1 : M => p1479 (M := M) (e28 z0 z1) (a0) z1 (e0) (v9 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p2288 (M := M) (e28 z0 z1) (e13 z1) (e1) z0 (a1) (e14 z1) (e2) (v10 z0 z1) (v11 z0 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p2091 (M := M) (e28 z0 z1) (e15 z0 z1) (e3) (v13 z0 z1)
  have v15 := fun z0 : M => p1495 (M := M) (e26 z0) (e0) (e10) (fun w3 : M => (e16 z0 w3)) ((fun w3 : M => v14 z0 w3))
  have v16 := p1539 (M := M) (a1) (e0) (e10) (fun w3 : M => (e17 w3)) ((fun w3 : M => v15 w3))
  have v17 : (e24) := (show (e24) from v16)
  have v18 := ((v8) (v17))
  have v19 := p118 ((show Prop from (t10 (M := M) (e5) (e10)))) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t120 (e5)))) (e3)))) (v4) (v18)
  exact v19

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralHistoryCertificate (from ProofSources/ModelLiteralHistoryCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def substituteZeroParameter (φ : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 2 :=
 Rew.bind (L:=ℒₒᵣ) Semiterm.bvar (fun i=>Nat.casesOn i (Semiterm.func (L:=ℒₒᵣ) Language.Zero.zero ![]) Semiterm.fvar) ▹ φ
lemma substituteZeroParameter_eval (φ : ArithmeticSemiformula Nat 2) (e : Nat → M) (v : Fin 2 → M) :
 (substituteZeroParameter φ).Eval v e ↔ φ.Eval v (fun i=>Nat.casesOn i 0 e) := by
 rw [substituteZeroParameter,Semiformula.eval_rew]
 have hb : (fun i=>Semiterm.val v e (Semiterm.bvar i : ArithmeticSemiterm Nat 2))=v := rfl
 have he : (fun i=>Semiterm.val v e (Nat.casesOn i (Semiterm.func (L:=ℒₒᵣ) Language.Zero.zero ![]) Semiterm.fvar : ArithmeticSemiterm Nat 2))=(fun i=>Nat.casesOn i (0:M) e) := by
  funext i; cases i <;> simp
 change φ.Eval (fun i=>Semiterm.val v e (Semiterm.bvar i)) (fun i=>Semiterm.val v e (Nat.casesOn i (Semiterm.func (L:=ℒₒᵣ) Language.Zero.zero ![]) Semiterm.fvar)) ↔ _
 rw [hb,he]
noncomputable def literalHistory_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FunctionGraphCertificate e 1 (fun v=>t137 A (v 0)) := by
 let aa := a.prependParameter (0:M)
 let step := literalHistoryStep_certificate aa
 let rr := literalRecn_certificate step
 refine ⟨substituteZeroParameter rr.formula,?_⟩
 intro v y
 rw [substituteZeroParameter_eval]
 exact rr.correct v y
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelHistoryInvariantCertificates (from ProofSources/ModelHistoryInvariantCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def historyDomainFormula : ArithmeticSemiformula Nat 2 :=
 (∀¹ ((∃¹ (literalBitApplicationPredicate ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))))) 🡘 (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))
def historyFunctionalFormula : ArithmeticSemiformula Nat 2 :=
 (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (literalBitApplicationPredicate ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (literalBitApplicationPredicate ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))))
lemma historyDomainFormula_eval (e : Nat → M) (h n : M) :
 historyDomainFormula.Eval ![h,n] e ↔ t17 (t76 (t120 h)) (t120 (t124 n)) := by
 simp [historyDomainFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x : M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp only [hv,literalBitApplicationPredicate_eval]
 simp [literalSetExtensional_iff,t76,t15,t9,t1,t8,t16,literalUpto_member]
lemma historyFunctionalFormula_eval (e : Nat → M) (h n : M) :
 historyFunctionalFormula.Eval ![h,n] e ↔ t72 (t120 h) := by
 simp [historyFunctionalFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']
 have hv (x : M) : (fun _ : Fin 1=>x)=![x] := by
   funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
 simp only [hv,literalBitApplicationPredicate_eval]
 rfl
noncomputable def historyDomain_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t17 (t76 (t120 (t137 A (v 0)))) (t120 (t124 (v 0)))) := by
 let q : FormulaCertificate e 2 (fun v=>t17 (t76 (t120 (v 0))) (t120 (t124 (v 1)))) := {
   formula := historyDomainFormula
   correct := by
     intro v
     have hv : ![v 0,v 1]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
     rw [←hv]
     exact (historyDomainFormula_eval e (v 0) (v 1)).symm
 }
 exact (literalHistory_certificate a).substitute q
noncomputable def historyFunctional_certificate {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v=>A (v 0))) :
 FormulaCertificate e 1 (fun v=>t72 (t120 (t137 A (v 0)))) := by
 let q : FormulaCertificate e 2 (fun v=>t72 (t120 (v 0))) := {
   formula := historyFunctionalFormula
   correct := by
     intro v
     have hv : ![v 0,v 1]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
     rw [←hv]
     exact (historyFunctionalFormula_eval e (v 0) (v 1)).symm
 }
 exact (literalHistory_certificate a).substitute q
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2315 (from ProofSources/ModelReplay2315.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2314 dmsrecaux
theorem p2314 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t17 (M := M) (t76 (M := M) (t120 (t137 (a0) (a1)))) (t120 (t124 (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : M := (t137 (a0) u0)
  let e2  : M := (t137 (a0) (a1))
  let e3 (u0 : M) : (M → Prop) := (t120 (e1 u0))
  let e4  : (M → Prop) := (t120 (e2))
  let e5 (u0 : M) : M := (t124 u0)
  let e6  : M := (t124 (a1))
  let e7 (u0 : M) : (M → Prop) := (t76 (M := M) (e3 u0))
  let e8  : (M → Prop) := (t76 (M := M) (e4))
  let e9 (u0 : M) : (M → Prop) := (t120 (e5 u0))
  let e10  : (M → Prop) := (t120 (e6))
  let e11  : M := (t28 (M := M))
  let e12 (u0 : M) : Prop := (t10 (M := M) u0 (e11))
  let e13  : M := (t137 (a0) (e11))
  let e14  : (M → Prop) := (t120 (e13))
  let e15  : M := (t124 (e11))
  let e16  : (M → Prop) := (t76 (M := M) (e14))
  let e17  : (M → Prop) := (t120 (e15))
  let e18 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e19 (u0 : M) : M := (t137 (a0) u0)
  let e20 (u0 : M) : (M → Prop) := (t120 (e19 u0))
  let e21 (u0 : M) : M := (t124 u0)
  let e22 (u0 : M) : (M → Prop) := (t76 (M := M) (e20 u0))
  let e23 (u0 : M) : (M → Prop) := (t120 (e21 u0))
  let e24 (u0 : M) : M := (t29 (M := M) u0)
  let e25 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e24 u1))
  let e26 (u0 : M) : M := (t137 (a0) (e24 u0))
  let e27 (u0 : M) : (M → Prop) := (t120 (e26 u0))
  let e28 (u0 : M) : M := (t124 (e24 u0))
  let e29 (u0 : M) : (M → Prop) := (t76 (M := M) (e27 u0))
  let e30 (u0 : M) : (M → Prop) := (t120 (e28 u0))
  let e31  : (M → Prop) := (t120 (e11))
  let e32  : (M → Prop) := (t76 (M := M) (e31))
  let e43 (u0 : M) : M := (t84 (M := M) (a0) (e19 u0))
  let e44 (u0 : M) : (M → Prop) := (t136 (e20 u0) u0 (e43 u0))
  let e45 (u0 : M) : (M → Prop) := (t76 (M := M) (e44 u0))
  let e46 (u0 : M) : M := (t122 (M := M) u0)
  let e47 (u0 : M) : (M → Prop) := (t120 (e46 u0))
  let e48 (u0 : M) : (M → Prop) := (t20 (M := M) (e22 u0) (e47 u0))
  let e49 (u0 : M) : Prop := (t17 (M := M) (e27 u0) (e44 u0))
  let e50 (u0 : M) : Prop := (t17 (M := M) (e29 u0) (e45 u0))
  let e51 (u0 : M) : Prop := (t17 (M := M) (e45 u0) (e48 u0))
  let e52 (u0 : M) : Prop := (t17 (M := M) (e29 u0) (e48 u0))
  let e53 (u0 : M) : Prop := (t0 (e51 u0) (e52 u0))
  let e54 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e30 u0))
  let e55 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e24 u0))
  let e56 (u0 : M) : (M → Prop) := (t20 (M := M) (e23 u0) (e47 u0))
  let e57 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e56 u0))
  let e58 (u0 : M) (u1 : M) : Prop := (t3 (e54 u0 u1) (e55 u0 u1))
  let e59 (u0 : M) (u1 : M) : Prop := (t3 (e55 u0 u1) (e57 u0 u1))
  let e60 (u0 : M) (u1 : M) : Prop := (t3 (e54 u0 u1) (e57 u0 u1))
  let e61 (u0 : M) (u1 : M) : Prop := (t0 (e59 u0 u1) (e60 u0 u1))
  let e62 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e63 (u0 : M) (u1 : M) : Prop := (t3 (e62 u0 u1) (e55 u0 u1))
  let e64 (u0 : M) (u1 : M) : Prop := (t3 (e62 u0 u1) (e57 u0 u1))
  let e65 (u0 : M) (u1 : M) : Prop := (t0 (e64 u0 u1) (e59 u0 u1))
  let e66 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e67 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e68 (u0 : M) (u1 : M) : Prop := (t4 (e66 u0 u1) (e67 u0 u1))
  let e69 (u0 : M) (u1 : M) : Prop := (t3 (e62 u0 u1) (e68 u0 u1))
  let e70 (u0 : M) (u1 : M) : Prop := (t3 (e57 u0 u1) (e68 u0 u1))
  let e71 (u0 : M) (u1 : M) : Prop := (t0 (e70 u0 u1) (e64 u0 u1))
  let e72 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e23 u0))
  let e73 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e47 u0))
  let e74 (u0 : M) (u1 : M) : Prop := (t4 (e72 u0 u1) (e73 u0 u1))
  let e75 (u0 : M) (u1 : M) : Prop := (t3 (e57 u0 u1) (e74 u0 u1))
  let e76 (u0 : M) (u1 : M) : Prop := (t3 (e74 u0 u1) (e68 u0 u1))
  let e77 (u0 : M) (u1 : M) : Prop := (t0 (e76 u0 u1) (e70 u0 u1))
  let e78 (u0 : M) (u1 : M) : Prop := (t3 (e72 u0 u1) (e66 u0 u1))
  let e79 (u0 : M) (u1 : M) : Prop := (t3 (e73 u0 u1) (e67 u0 u1))
  let e80 (u0 : M) (u1 : M) : Prop := (t0 (e79 u0 u1) (e76 u0 u1))
  let e81 (u0 : M) : Prop := (t17 (M := M) (e22 u0) (e23 u0))
  let e82 (u0 : M) : Prop := (t17 (M := M) (e7 u0) (e9 u0))
  let e84 (u0 : M) : Prop := (t17 (M := M) (e29 u0) (e30 u0))
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p2310 (M := M) (e0 z0) (a0) z0 (a1) (v0 z0)
  have v2 := fun z0 : M => p2015 (M := M) (e0 z0) (e1 z0) (e2) (v1 z0)
  have v3 := fun z0 : M => p1376 (M := M) (e0 z0) (e3 z0) (e4) (v2 z0)
  have v4 := fun z0 : M => p2130 (M := M) (e0 z0) z0 (a1) (v0 z0)
  have v5 := fun z0 : M => p2015 (M := M) (e0 z0) (e5 z0) (e6) (v4 z0)
  have v6 := fun z0 : M => p577 (M := M) (e0 z0) (e7 z0) (e8) (e9 z0) (e10) (v3 z0) (v5 z0)
  have v7 := fun z0 : M => p8 (e12 z0)
  have v8 := fun z0 : M => p2310 (M := M) (e12 z0) (a0) z0 (e11) (v7 z0)
  have v9 := fun z0 : M => p2015 (M := M) (e12 z0) (e1 z0) (e13) (v8 z0)
  have v10 := fun z0 : M => p1376 (M := M) (e12 z0) (e3 z0) (e14) (v9 z0)
  have v11 := fun z0 : M => p2130 (M := M) (e12 z0) z0 (e11) (v7 z0)
  have v12 := fun z0 : M => p2015 (M := M) (e12 z0) (e5 z0) (e15) (v11 z0)
  have v13 := fun z0 : M => p577 (M := M) (e12 z0) (e7 z0) (e16) (e9 z0) (e17) (v10 z0) (v12 z0)
  have v14 := fun z0 : M => fun z1 : M => p8 (e18 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p2310 (M := M) (e18 z0 z1) (a0) z0 z1 (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => p2015 (M := M) (e18 z0 z1) (e1 z0) (e19 z1) (v15 z0 z1)
  have v17 := fun z0 : M => fun z1 : M => p1376 (M := M) (e18 z0 z1) (e3 z0) (e20 z1) (v16 z0 z1)
  have v18 := fun z0 : M => fun z1 : M => p2130 (M := M) (e18 z0 z1) z0 z1 (v14 z0 z1)
  have v19 := fun z0 : M => fun z1 : M => p2015 (M := M) (e18 z0 z1) (e5 z0) (e21 z1) (v18 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p577 (M := M) (e18 z0 z1) (e7 z0) (e22 z1) (e9 z0) (e23 z1) (v17 z0 z1) (v19 z0 z1)
  have v21 := fun z0 : M => fun z1 : M => p8 (e25 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => p2310 (M := M) (e25 z0 z1) (a0) z0 (e24 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p2015 (M := M) (e25 z0 z1) (e1 z0) (e26 z1) (v22 z0 z1)
  have v24 := fun z0 : M => fun z1 : M => p1376 (M := M) (e25 z0 z1) (e3 z0) (e27 z1) (v23 z0 z1)
  have v25 := fun z0 : M => fun z1 : M => p2130 (M := M) (e25 z0 z1) z0 (e24 z1) (v21 z0 z1)
  have v26 := fun z0 : M => fun z1 : M => p2015 (M := M) (e25 z0 z1) (e5 z0) (e28 z1) (v25 z0 z1)
  have v27 := fun z0 : M => fun z1 : M => p577 (M := M) (e25 z0 z1) (e7 z0) (e29 z1) (e9 z0) (e30 z1) (v24 z0 z1) (v26 z0 z1)
  have v28 := p557 (M := M) (e16) (e32) (e17)
  have v29 := p1377 (M := M) (e14) (e31)
  have v30 := p2016 (M := M) (e13) (e11)
  have v31 := p2312 (M := M) (a0)
  have v32 := ((v30) (v31))
  have v33 := ((v29) (v32))
  have v34 := ((v28) (v33))
  have v35 := p560 (M := M) (e32) (e31) (e17)
  have v36 := p2071 (M := M)
  have v37 := ((v35) (v36))
  have v38 := p2016 (M := M) (e15) (e11)
  have v39 := p2132 (M := M)
  have v40 := ((v38) (v39))
  have v41 := ((v37) (v40))
  have v42 := ((v34) (v41))
  have v43 := fun z0 : M => p557 (M := M) (e29 z0) (e45 z0) (e48 z0)
  have v44 := fun z0 : M => p1377 (M := M) (e27 z0) (e44 z0)
  have v45 := fun z0 : M => p2313 (M := M) e (a0) z0 predicate
  have v46 := fun z0 : M => ((v44 z0) (v45 z0))
  have v47 := fun z0 : M => ((v43 z0) (v46 z0))
  have v48 := fun z0 : M => p2302 (M := M) (e20 z0) z0 (e43 z0)
  have v49 := fun z0 : M => ((v47 z0) (v48 z0))
  have v50 := fun z0 : M => fun z1 : M => p149 (e54 z0 z1) (e55 z0 z1) (e57 z0 z1)
  have v51 := fun z0 : M => fun z1 : M => p2139 (M := M) z1 (e24 z0)
  have v52 := fun z0 : M => fun z1 : M => ((v50 z0 z1) (v51 z0 z1))
  have v53 := fun z0 : M => fun z1 : M => p151 (e55 z0 z1) (e62 z0 z1) (e57 z0 z1)
  have v54 := fun z0 : M => fun z1 : M => p910 (M := M) z1 z0
  have v55 := fun z0 : M => fun z1 : M => ((v53 z0 z1) (v54 z0 z1))
  have v56 := fun z0 : M => fun z1 : M => p152 (e62 z0 z1) (e68 z0 z1) (e57 z0 z1)
  have v57 := fun z0 : M => fun z1 : M => p926 (M := M) z1 z0
  have v58 := fun z0 : M => fun z1 : M => ((v56 z0 z1) (v57 z0 z1))
  have v59 := fun z0 : M => fun z1 : M => p149 (e57 z0 z1) (e74 z0 z1) (e68 z0 z1)
  have v60 := fun z0 : M => fun z1 : M => p638 (M := M) (e23 z0) (e47 z0) z1
  have v61 := fun z0 : M => fun z1 : M => ((v59 z0 z1) (v60 z0 z1))
  have v62 := fun z0 : M => fun z1 : M => p244 (e72 z0 z1) (e66 z0 z1) (e73 z0 z1) (e67 z0 z1)
  have v63 := fun z0 : M => fun z1 : M => p2139 (M := M) z1 z0
  have v64 := fun z0 : M => fun z1 : M => ((v62 z0 z1) (v63 z0 z1))
  have v65 := fun z0 : M => fun z1 : M => p2104 (M := M) z1 z0
  have v66 := fun z0 : M => fun z1 : M => ((v64 z0 z1) (v65 z0 z1))
  have v67 := fun z0 : M => fun z1 : M => ((v61 z0 z1) (v66 z0 z1))
  have v68 := fun z0 : M => fun z1 : M => ((v58 z0 z1) (v67 z0 z1))
  have v69 := fun z0 : M => fun z1 : M => ((v55 z0 z1) (v68 z0 z1))
  have v70 := fun z0 : M => fun z1 : M => ((v52 z0 z1) (v69 z0 z1))
  have v71 := fun z0 : M => p586 (M := M) (e30 z0) (e56 z0) ((fun w2 : M => v70 z0 w2))
  have v72 := fun z0 : M => p635 (M := M) (e22 z0) (e23 z0) (e47 z0)
  have v73 := fun z0 : M => p571 (M := M) (e48 z0) (e56 z0) (e29 z0) (e30 z0) (e81 z0) (v49 z0) (v71 z0) (v72 z0)
  have v74 := p741 (M := M) e (fun w1 : M => (a1)) (fun w0 : M => (e82 w0)) (fun w1 : M => ((show Prop from (t17 (M := M) (e16) (e17))))) (fun w1 : M => ((show Prop from (t17 (M := M) (e8) (e10))))) (fun w1 : M => (e81 w1)) (fun w1 : M => (e84 w1)) (historyDomain_certificate predicate) ((fun w0 : M => (fun w1 : M => v6 w0))) ((fun w0 : M => (fun w1 : M => v13 w0))) ((fun w0 : M => (fun w1 : M => v20 w0 w1))) ((fun w0 : M => (fun w1 : M => v27 w0 w1))) ((fun w1 : M => v42)) ((fun w1 : M => v73 w1)) 0
  exact v74
-- Actual MMB 2315 srecauxisf
theorem p2315 (e : Nat → M) (a0 : (M → Prop)) (a1 : M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t72 (M := M) (t120 (t137 (a0) (a1)))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : M := (t137 (a0) u0)
  let e2  : M := (t137 (a0) (a1))
  let e3 (u0 : M) : (M → Prop) := (t120 (e1 u0))
  let e4  : (M → Prop) := (t120 (e2))
  let e5  : M := (t28 (M := M))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (e5))
  let e7  : M := (t137 (a0) (e5))
  let e8  : (M → Prop) := (t120 (e7))
  let e9 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e10 (u0 : M) : M := (t137 (a0) u0)
  let e11 (u0 : M) : (M → Prop) := (t120 (e10 u0))
  let e12 (u0 : M) : M := (t29 (M := M) u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e12 u1))
  let e14 (u0 : M) : M := (t137 (a0) (e12 u0))
  let e15 (u0 : M) : (M → Prop) := (t120 (e14 u0))
  let e16  : (M → Prop) := (t120 (e5))
  let e19  : Prop := (t72 (M := M) (e8))
  let e22 (u0 : M) : M := (t84 (M := M) (a0) (e10 u0))
  let e23 (u0 : M) : (M → Prop) := (t136 (e11 u0) u0 (e22 u0))
  let e24 (u0 : M) : Prop := (t17 (M := M) (e15 u0) (e23 u0))
  let e25 (u0 : M) : Prop := (t72 (M := M) (e15 u0))
  let e26 (u0 : M) : Prop := (t72 (M := M) (e23 u0))
  let e27 (u0 : M) : Prop := (t3 (e25 u0) (e26 u0))
  let e28 (u0 : M) : Prop := (t72 (M := M) (e11 u0))
  let e29 (u0 : M) : Prop := (t72 (M := M) (e3 u0))
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => p2310 (M := M) (e0 z0) (a0) z0 (a1) (v0 z0)
  have v2 := fun z0 : M => p2015 (M := M) (e0 z0) (e1 z0) (e2) (v1 z0)
  have v3 := fun z0 : M => p1308 (M := M) (e0 z0) (e3 z0) (e4) (v2 z0)
  have v4 := fun z0 : M => p8 (e6 z0)
  have v5 := fun z0 : M => p2310 (M := M) (e6 z0) (a0) z0 (e5) (v4 z0)
  have v6 := fun z0 : M => p2015 (M := M) (e6 z0) (e1 z0) (e7) (v5 z0)
  have v7 := fun z0 : M => p1308 (M := M) (e6 z0) (e3 z0) (e8) (v6 z0)
  have v8 := fun z0 : M => fun z1 : M => p8 (e9 z0 z1)
  have v9 := fun z0 : M => fun z1 : M => p2310 (M := M) (e9 z0 z1) (a0) z0 z1 (v8 z0 z1)
  have v10 := fun z0 : M => fun z1 : M => p2015 (M := M) (e9 z0 z1) (e1 z0) (e10 z1) (v9 z0 z1)
  have v11 := fun z0 : M => fun z1 : M => p1308 (M := M) (e9 z0 z1) (e3 z0) (e11 z1) (v10 z0 z1)
  have v12 := fun z0 : M => fun z1 : M => p8 (e13 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p2310 (M := M) (e13 z0 z1) (a0) z0 (e12 z1) (v12 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p2015 (M := M) (e13 z0 z1) (e1 z0) (e14 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p1308 (M := M) (e13 z0 z1) (e3 z0) (e15 z1) (v14 z0 z1)
  have v16 := p1309 (M := M) (e8) (e16)
  have v17 := p2016 (M := M) (e7) (e5)
  have v18 := p2312 (M := M) (a0)
  have v19 := ((v17) (v18))
  have v20 := ((v16) (v19))
  have v21 := p2074 (M := M)
  have v22 := p118 ((show Prop from (t72 (M := M) (e16)))) (e19) (v20) (v21)
  have v23 := fun z0 : M => p1309 (M := M) (e15 z0) (e23 z0)
  have v24 := fun z0 : M => p2313 (M := M) e (a0) z0 predicate
  have v25 := fun z0 : M => ((v23 z0) (v24 z0))
  have v26 := fun z0 : M => p2299 (M := M) (e11 z0) z0 (e22 z0)
  have v27 := fun z0 : M => p154 (e28 z0) (e26 z0) (e25 z0) (v25 z0) (v26 z0)
  have v28 := p741 (M := M) e (fun w1 : M => (a1)) (fun w0 : M => (e29 w0)) (fun w1 : M => (e19)) (fun w1 : M => ((show Prop from (t72 (M := M) (e4))))) (fun w1 : M => (e28 w1)) (fun w1 : M => (e25 w1)) (historyFunctional_certificate predicate) ((fun w0 : M => (fun w1 : M => v3 w0))) ((fun w0 : M => (fun w1 : M => v7 w0))) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) ((fun w0 : M => (fun w1 : M => v15 w0 w1))) ((fun w1 : M => v22)) ((fun w1 : M => v27 w1)) 0
  exact v28

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay2321 (from ProofSources/ModelReplay2321.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 2316 sreceqd
theorem p2316 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t17 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t138 (a1) (a3)) (t138 (a2) (a4)))) := by
  let e0  : M := (t29 (M := M) (a3))
  let e1  : M := (t29 (M := M) (a4))
  let e2  : M := (t137 (a1) (e0))
  let e3  : M := (t137 (a2) (e1))
  let e9  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t138 (a1) (a3)))) ((show M from (t138 (a2) (a4))))))))
  have v0 := p740 (M := M) (a0) (a3) (a4) (h1)
  have v1 := p2306 (M := M) (a0) (a1) (a2) (e0) (e1) (h0) (v0)
  have v2 := p2015 (M := M) (a0) (e2) (e3) (v1)
  have v3 := p1475 (M := M) (a0) ((show (M → Prop) from (t120 (e2)))) ((show (M → Prop) from (t120 (e3)))) (a3) (a4) (v2) (h1)
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 2317 sreceq
end ZF209.MM0ModelReplay
end


