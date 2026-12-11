-- Prove2me | Definitions.hex_a1.hex_06.Def_ZF209Chunk10b_g2u
-- name    : ZF209Chunk10b_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:19:05.453911+00:00
-- url     : https://prove2.me/theorems/a1061e03-f0e8-57fc-b10e-1dd57ee31326
-- title:
--   ZF209Chunk10b_g2u
-- statement:
--   ZF209Chunk10b_g2u is a chunk in the ZF209 development, following the published ZF209Chunk10a_g2u, ZF209Chunk08_g2u and ZF209Chunk09_g2t chunks. It continues the model replay argument, importing only those published predecessor chunks.

module

public import Definitions.hex_88.hex_a3.Def_ZF209Chunk08_g2u
public import Definitions.hex_fc.hex_88.Def_ZF209Chunk09_g2t
public import Definitions.hex_b6.hex_49.Def_ZF209Chunk10a_g2u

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
/-! unit: ModelReplay741 (from ProofSources/ModelReplay741.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem p418 (a1 : M → Prop)  : (g440 (M := M) a1 ) := by
  let e0  : Prop := (t8 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e1 (u0 : M) : Prop := (t1 (a1 u0))
  let e2  : Prop := (t9 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : Prop := (t1 (e2))
  have v0 : ((show Prop from (t3 (e0) (e3)))) := p390 (M := M) (fun w0 : M => (a1 w0))
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e2))))) := p416 (M := M) (fun w0 : M => (e1 w0))
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3))))) := p411 (M := M) (fun w0 : M => (e2)) (v1)
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e0))))) := p409 (M := M) (fun w0 : M => (e0)) (fun w0 : M => (e3)) ((fun w0 : M => v0)) (v2)
  exact v3
-- Actual MMB 419 ialdh
theorem p419 (a1 : M → Prop) (a2 : M → Prop) (h0 : (g430 (M := M) a1 a2 )) (h1 : (∀ z0 : M, (g336 (M := M) a1 a2 z0))) : (∀ z0 : M, (g441 (M := M) a1 a2 z0)) := by
  let e0  : Prop := (t8 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e1  : Prop := (t8 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e3 (u0 : M) : Prop := (t0 (a1 u0) (e0))
  let e4 (u0 : M) : Prop := (t0 (a1 u0) (e1))
  have v0 : ((show Prop from (t0 (e0) (e1)))) := p337 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (a2 w0)) ((fun w0 : M => h1 w0))
  have v1 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p406 (M := M) (fun w0 : M => (a1 w0)) (h0) z0
  have v2 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p10 (a1 z0) (e0) (e1) (v0) (v1 z0)
  exact v2
-- Actual MMB 420 eexh
theorem p420 (a1 : M → Prop) (a2 : M → Prop) (h0 : (g429 (M := M) a1 a2 )) (h1 : (∀ z0 : M, (g336 (M := M) a1 a2 z0))) : (∀ z0 : M, (g442 (M := M) a1 a2 z0)) := by
  let e0 (u0 : M) : Prop := (t1 (a1 u0))
  let e1  : Prop := (t8 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2 (u0 : M) : Prop := (t1 (a2 u0))
  let e3 (u0 : M) : Prop := (t0 (e2 u0) (e1))
  let e5 (u0 : M) : Prop := (t0 ((show Prop from (t1 (e1)))) (a2 u0))
  let e6 (u0 : M) : Prop := (t0 (e3 u0) (e5 u0))
  let e8 (u0 : M) : Prop := (t0 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a1 x0_0))))) (a2 u0))
  let e9 (u0 : M) : Prop := (t0 (e3 u0) (e8 u0))
  let e11 (u0 : M) : Prop := (t0 (a1 u0) (a2 u0))
  let e12 (u0 : M) : Prop := (t0 (e2 u0) (e0 u0))
  let e13 (u0 : M) : Prop := (t0 (e11 u0) (e12 u0))
  have v0 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p41 (a2 z0) (e1)
  have v1 : (∀ z0 : M, (e9 z0)) := (show (∀ z0 : M, (e9 z0)) from v0)
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e2 x0_0))))) := p411 (M := M) (fun w0 : M => (a2 w0)) (h0)
  have v3 : (∀ z0 : M, (e13 z0)) := fun z0 : M => p40 (a1 z0) (a2 z0)
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => b3 (e11 z0) (e12 z0) (v3 z0) (h1 z0)
  have v5 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p419 (M := M) (fun w0 : M => (e2 w0)) (fun w0 : M => (e0 w0)) (v2) ((fun w0 : M => v4 w0)) z0
  have v6 : (∀ z0 : M, (e8 z0)) := fun z0 : M => b3 (e3 z0) (e8 z0) (v1 z0) (v5 z0)
  exact v6
-- Actual MMB 421 eexdh
theorem p421 (a1 : M → Prop) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g443 (M := M) a1 a2 a3 )) (h1 : (g444 (M := M) a1 a2 a3 )) (h2 : (∀ z0 : M, (g385 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g445 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t1 (a3 u0))
  let e2 (u0 : M) : Prop := (t2 (a1 u0) (e0 u0))
  let e4 (u0 : M) : Prop := (t1 (a2 u0))
  let e5 (u0 : M) : Prop := (t0 (e0 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t0 (a1 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (e2 u0) (e4 u0))
  let e8  : Prop := (t8 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e9 (u0 : M) : Prop := (t0 (e2 u0) (e8))
  let e10 (u0 : M) : Prop := (t0 (e0 u0) (e8))
  let e11 (u0 : M) : Prop := (t0 (a1 u0) (e10 u0))
  let e13 (u0 : M) : Prop := (t0 ((show Prop from (t1 (e8)))) (a3 u0))
  let e14 (u0 : M) : Prop := (t0 (a1 u0) (e13 u0))
  let e16 (u0 : M) : Prop := (t0 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0))))) (a3 u0))
  let e17 (u0 : M) : Prop := (t0 (a1 u0) (e16 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e0 x0_0))))) := p411 (M := M) (fun w0 : M => (a3 w0)) (h1)
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e2 x0_0))))) := p413 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e0 w0)) (h0) (v0)
  have v2 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p46 (a1 z0) (a2 z0) (a3 z0) (h2 z0)
  have v3 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p83 (a1 z0) (e0 z0) (e4 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p419 (M := M) (fun w0 : M => (e2 w0)) (fun w0 : M => (e4 w0)) (v1) ((fun w0 : M => v3 w0)) z0
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p84 (a1 z0) (e0 z0) (e8) (v4 z0)
  have v6 : (∀ z0 : M, (e14 z0)) := fun z0 : M => p44 (a1 z0) (a3 z0) (e8) (v5 z0)
  have v7 : (∀ z0 : M, (e17 z0)) := (show (∀ z0 : M, (e17 z0)) from v6)
  exact v7
-- Actual MMB 422 alimdh
theorem p423 (a1 : M → Prop) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g443 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g400 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g447 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t3 (a2 u0) (a3 u0))
  let e1  : Prop := (t8 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e4  : Prop := (t3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (a3 x0_0))))))
  let e6 (u0 : M) : Prop := (t0 (a1 u0) (e1))
  let e7 (u0 : M) : Prop := (t0 (a1 u0) (e4))
  have v0 : ((show Prop from (t0 (e1) (e4)))) := p366 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0))
  have v1 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p419 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e0 w0)) (h0) ((fun w0 : M => h1 w0)) z0
  have v2 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p10 (a1 z0) (e1) (e4) (v0) (v1 z0)
  exact v2
-- Actual MMB 424 eexd
theorem p424 (a1 : Prop) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g448 (M := M) a1 a2 a3 z0))) : (g449 (M := M) a1 a2 a3 ) := by
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a1))))) := p405 (M := M) (a1)
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a3))))) := p405 (M := M) (a3)
  have v2 : ((show Prop from (t0 (a1) ((show Prop from (t0 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0))))) (a3))))))) := p421 (M := M) (fun w0 : M => (a1)) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) (v1) ((fun w0 : M => h0 w0)) 0
  exact v2
-- Actual MMB 425 eexda
theorem p425 (a1 : Prop) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g450 (M := M) a1 a2 a3 z0))) : (g449 (M := M) a1 a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t0 (a2 u0) (a3))
  let e1 (u0 : M) : Prop := (t0 (a1) (e0 u0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p84 (a1) (a2 z0) (a3) (h0 z0)
  have v1 : ((show Prop from (t0 (a1) ((show Prop from (t0 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0))))) (a3))))))) := p424 (M := M) (a1) (fun w0 : M => (a2 w0)) (a3) ((fun w0 : M => v0 w0))
  exact v1
-- Actual MMB 426 eexb
theorem p426 (a1 : M → Prop) (a2 : Prop)  : (g451 (M := M) a1 a2 ) := by
  let e0  : Prop := (t9 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e3  : Prop := (t0 (e0) (a2))
  let e5 (u0 : M) : Prop := (t0 (a1 u0) (e0))
  let e6 (u0 : M) : Prop := (t0 (a1 u0) (a2))
  let e7 (u0 : M) : Prop := (t0 (e3) (e6 u0))
  let e8  : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e11 (u0 : M) : Prop := (t0 (e8) (e6 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e0))))) := p416 (M := M) (fun w0 : M => (a1 w0))
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a2))))) := p405 (M := M) _
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3))))) := p412 (M := M) (fun w0 : M => (e0)) (fun w0 : M => (a2)) (v0) (v1)
  have v3 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p385 (M := M) (fun w0 : M => (a1 w0)) z0
  have v4 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p29 _ _ _ (v3 z0)
  have v5 : ((show Prop from (t0 (e3) (e8)))) := p419 (M := M) (fun w0 : M => (e3)) (fun w0 : M => (e6 w0)) (v2) ((fun w0 : M => v4 w0)) 0
  have v6 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e8))))) := p418 (M := M) (fun w0 : M => (e6 w0))
  have v7 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e6 w0)) z0
  have v8 : ((show Prop from (t0 (e8) (e3)))) := p421 (M := M) (fun w0 : M => (e8)) (fun w0 : M => (a1 w0)) (fun w0 : M => (a2)) (v6) (v1) ((fun w0 : M => v7 w0)) 0
  have v9 : ((show Prop from (t3 (e3) (e8)))) := p112 _ _ (v5) (v8)
  exact v9
-- Actual MMB 427 erexb
theorem p428 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g453 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g454 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g455 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (a2 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4  : Prop := (t9 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e5  : Prop := (t0 (e1) (e4))
  let e7 (u0 : M) : Prop := (t0 (a3 u0) (a2 u0))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (a3 u0) (e2 u0))
  let e10 (u0 : M) : Prop := (t0 (a3 u0) (e3))
  let e11 (u0 : M) : Prop := (t0 (a3 u0) (e5))
  let e12 (u0 : M) : Prop := (t0 (a3 u0) (e4))
  have v0 : (e1) := b330 (M := M) (a1)
  have v1 : ((show Prop from (t0 (e3) (e5)))) := p376 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (a2 w0))
  have v2 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p110 (e0 z0) (a2 z0) (a3 z0) (h1 z0)
  have v3 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p23 (e0 z0) (a3 z0) (a2 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p419 (M := M) (fun w0 : M => (a3 w0)) (fun w0 : M => (e2 w0)) (h0) ((fun w0 : M => v3 w0)) z0
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p10 (a3 z0) (e3) (e5) (v1) (v4 z0)
  have v6 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p7 (a3 z0) (e1) (e4) (v0) (v5 z0)
  exact v6
-- Actual MMB 429 ealeh
theorem p429 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g453 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g454 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g456 (M := M) a1 a2 a3 z0)) := by
  let e0  : Prop := (t8 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e1 (u0 : M) : Prop := (t1 (a3 u0))
  let e2  : Prop := (t1 (e0))
  let e3 (u0 : M) : Prop := (t0 (e1 u0) (e2))
  let e4 (u0 : M) : Prop := (t0 (e0) (a3 u0))
  let e5 (u0 : M) : Prop := (t0 (e3 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t1 (a2 u0))
  let e7  : Prop := (t9 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e10 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e11 (u0 : M) : Prop := (t3 (e6 u0) (e1 u0))
  let e12 (u0 : M) : Prop := (t0 (e10 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t0 (e1 u0) (e7))
  have v0 : (∀ z0 : M, (e5 z0)) := fun z0 : M => b2 (a3 z0) (e0)
  have v1 : ((show Prop from (t3 (e7) (e2)))) := p391 (M := M) (fun w0 : M => (a2 w0))
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e1 x0_0))))) := p411 (M := M) (fun w0 : M => (a3 w0)) (h0)
  have v3 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p187 (e10 z0) (a2 z0) (a3 z0) (h1 z0)
  have v4 : (∀ z0 : M, (e13 z0)) := fun z0 : M => p428 (M := M) (a1) (fun w0 : M => (e6 w0)) (fun w0 : M => (e1 w0)) (v2) ((fun w0 : M => v3 w0)) z0
  have v5 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p153 (e1 z0) (e7) (e2) (v1) (v4 z0)
  have v6 : (∀ z0 : M, (e4 z0)) := fun z0 : M => b3 (e3 z0) (e4 z0) (v0 z0) (v5 z0)
  exact v6
-- Actual MMB 430 alim1
theorem p440 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g469 (M := M) a1 a2 a3 ) := by
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a3))))) := p405 (M := M) (a3)
  have v1 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (a2 x0_0))))) (a3)))) := p429 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) ((fun w0 : M => h0 w0)) 0
  exact v1
-- Actual MMB 441 iexdeh
theorem p441 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g470 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g471 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g472 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (a3 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4  : Prop := (t9 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e5  : Prop := (t0 (e1) (e4))
  let e7 (u0 : M) : Prop := (t0 (a2 u0) (e2 u0))
  let e8 (u0 : M) : Prop := (t0 (a2 u0) (e3))
  let e9 (u0 : M) : Prop := (t0 (a2 u0) (e5))
  let e10 (u0 : M) : Prop := (t0 (a2 u0) (e4))
  have v0 : (e1) := b330 (M := M) (a1)
  have v1 : ((show Prop from (t0 (e3) (e5)))) := p376 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (a3 w0))
  have v2 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p84 (a2 z0) (e0 z0) (a3 z0) (h1 z0)
  have v3 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p419 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (e2 w0)) (h0) ((fun w0 : M => v2 w0)) z0
  have v4 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p10 (a2 z0) (e3) (e5) (v1) (v3 z0)
  have v5 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p7 (a2 z0) (e1) (e4) (v0) (v4 z0)
  exact v5
-- Actual MMB 442 iexde
theorem p442 (a1 : Prop) (a2 : M) (a3 : M → Prop) (h0 : (∀ z0 : M, (g473 (M := M) a1 a2 a3 z0))) : (g474 (M := M) a1 a2 a3 ) := by
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a1))))) := p405 (M := M) (a1)
  have v1 : ((show Prop from (t0 (a1) ((show Prop from (t9 (M := M) (fun x0_0 : M => (a3 x0_0)))))))) := p441 (M := M) (a2) (fun w0 : M => (a1)) (fun w0 : M => (a3 w0)) (v0) ((fun w0 : M => h0 w0)) 0
  exact v1
-- Actual MMB 443 iexdde
theorem p444 (a1 : M) (a2 : M → Prop) (h0 : (∀ z0 : M, (g477 (M := M) a1 a2 z0))) : (g478 (M := M) a1 a2 ) := by
  let e0  : Prop := (t6)
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t2 (e0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (e2 u0) (a2 u0))
  let e4  : Prop := (t9 (M := M) (fun x0_0 : M => (a2 x0_0)))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p63 (e0) (e1 z0) (a2 z0) (h0 z0)
  have v1 : ((show Prop from (t0 (e0) (e4)))) := p442 (M := M) (e0) (a1) (fun w0 : M => (a2 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e4) := p318 (e4) (v1)
  exact v2
-- Actual MMB 445 iexe
theorem p445 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g479 (M := M) a1 a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t3 (a2 u0) (a3))
  let e2 (u0 : M) : Prop := (t2 (a3) (e0 u0))
  let e3 (u0 : M) : Prop := (t0 (e2 u0) (e1 u0))
  let e4 (u0 : M) : Prop := (t0 (e2 u0) (a3))
  let e5 (u0 : M) : Prop := (t0 (e2 u0) (a2 u0))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p63 (a3) (e0 z0) (e1 z0) (h0 z0)
  have v1 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p53 (a3) (e0 z0)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p120 (e2 z0) (a3) (a2 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 (a3) ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0)))))))) := p442 (M := M) (a3) (a1) (fun w0 : M => (a2 w0)) ((fun w0 : M => v2 w0))
  exact v3
-- Actual MMB 446 ealdeh
theorem p446 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (a4 : M → Prop) (h0 : (g480 (M := M) a1 a2 a3 a4 )) (h1 : (g481 (M := M) a1 a2 a3 a4 )) (h2 : (∀ z0 : M, (g482 (M := M) a1 a2 a3 a4 z0))) : (∀ z0 : M, (g483 (M := M) a1 a2 a3 a4 z0)) := by
  let e0 (u0 : M) : Prop := (t1 (a3 u0))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2  : Prop := (t8 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e3  : Prop := (t1 (e2))
  let e5 (u0 : M) : Prop := (t1 (a4 u0))
  let e7 (u0 : M) : Prop := (t2 (a2 u0) (e5 u0))
  let e9 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e10 (u0 : M) : Prop := (t2 (a2 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (e5 u0) (e0 u0))
  let e12 (u0 : M) : Prop := (t0 (e10 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t2 (e10 u0) (e5 u0))
  let e14 (u0 : M) : Prop := (t0 (e13 u0) (e0 u0))
  let e15 (u0 : M) : Prop := (t2 (e7 u0) (e9 u0))
  let e16 (u0 : M) : Prop := (t0 (e15 u0) (e0 u0))
  let e17 (u0 : M) : Prop := (t0 (e7 u0) (e1))
  let e18 (u0 : M) : Prop := (t0 (e7 u0) (e3))
  let e19 (u0 : M) : Prop := (t0 (e5 u0) (e3))
  let e20 (u0 : M) : Prop := (t0 (a2 u0) (e19 u0))
  let e21 (u0 : M) : Prop := (t0 (e2) (a4 u0))
  let e22 (u0 : M) : Prop := (t0 (a2 u0) (e21 u0))
  have v0 : ((show Prop from (t3 (e1) (e3)))) := p391 (M := M) (fun w0 : M => (a3 w0))
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e5 x0_0))))) := p411 (M := M) (fun w0 : M => (a4 w0)) (h1)
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e7 x0_0))))) := p413 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (e5 w0)) (h0) (v1)
  have v3 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p46 (e10 z0) (a3 z0) (a4 z0) (h2 z0)
  have v4 : (∀ z0 : M, (e14 z0)) := fun z0 : M => p83 (e10 z0) (e5 z0) (e0 z0) (v3 z0)
  have v5 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p97 (a2 z0) (e9 z0) (e5 z0) (e0 z0) (v4 z0)
  have v6 : (∀ z0 : M, (e17 z0)) := fun z0 : M => p441 (M := M) (a1) (fun w0 : M => (e7 w0)) (fun w0 : M => (e0 w0)) (v2) ((fun w0 : M => v5 w0)) z0
  have v7 : (∀ z0 : M, (e18 z0)) := fun z0 : M => p153 (e7 z0) (e1) (e3) (v0) (v6 z0)
  have v8 : (∀ z0 : M, (e20 z0)) := fun z0 : M => p84 (a2 z0) (e5 z0) (e3) (v7 z0)
  have v9 : (∀ z0 : M, (e22 z0)) := fun z0 : M => p47 (a2 z0) (a4 z0) (e2) (v8 z0)
  exact v9
-- Actual MMB 447 ealieh
theorem p448 (a0 : Prop) (a2 : Prop) (a3 : M) (a4 : M → Prop) (h0 : (∀ z0 : M, (g487 (M := M) a0 a2 a3 a4 z0))) : (g488 (M := M) a0 a2 a3 a4 ) := by
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a2))))) := p405 (M := M) (a2)
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a0))))) := p405 (M := M) (a0)
  have v2 : ((show Prop from (t0 (a2) ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (a4 x0_0))))) (a0))))))) := p446 (M := M) (a3) (fun w0 : M => (a2)) (fun w0 : M => (a4 w0)) (fun w0 : M => (a0)) (v0) (v1) ((fun w0 : M => h0 w0)) 0
  exact v2
-- Actual MMB 449 ealie
theorem p450 (a1 : Prop) (a2 : M → Prop)  : (g489 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t2 (a1) (a2 u0))
  let e1 (u0 : M) : Prop := (t0 (e0 u0) (a1))
  let e2  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (a2 u0))
  let e5  : Prop := (t9 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e7  : Prop := (t2 (a1) (e5))
  let e9 (u0 : M) : Prop := (t0 (a2 u0) (e0 u0))
  let e10 (u0 : M) : Prop := (t0 (a1) (e9 u0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p53 _ _
  have v1 : ((show Prop from (t0 (e2) (a1)))) := p339 (M := M) (fun w0 : M => (e0 w0)) _ ((fun w0 : M => v0 w0))
  have v2 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p54 _ _
  have v3 : ((show Prop from (t0 (e2) (e5)))) := p377 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (a2 w0)) ((fun w0 : M => v2 w0))
  have v4 : ((show Prop from (t0 (e2) (e7)))) := p58 _ _ _ (v1) (v3)
  have v5 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p57 _ _
  have v6 : ((show Prop from (t0 (a1) ((show Prop from (t0 (e5) (e2))))))) := p398 (M := M) _ (fun w0 : M => (a2 w0)) (fun w0 : M => (e0 w0)) ((fun w0 : M => v5 w0))
  have v7 : ((show Prop from (t0 (e7) (e2)))) := p83 _ _ _ (v6)
  have v8 : ((show Prop from (t3 (e2) (e7)))) := p112 _ _ (v4) (v7)
  exact v8
-- Actual MMB 451 exan2
theorem p451 (a1 : M → Prop) (a2 : Prop)  : (g490 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t2 (a1 u0) (a2))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2 (u0 : M) : Prop := (t2 (a2) (a1 u0))
  let e3  : Prop := (t9 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e4  : Prop := (t9 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e5  : Prop := (t2 (e4) (a2))
  let e6  : Prop := (t3 (e1) (e3))
  let e7  : Prop := (t3 (e3) (e5))
  let e8  : Prop := (t3 (e1) (e5))
  let e9  : Prop := (t0 (e7) (e8))
  let e11 (u0 : M) : Prop := (t3 (e0 u0) (e2 u0))
  let e12  : Prop := (t2 (a2) (e4))
  let e13  : Prop := (t3 (e3) (e12))
  let e14  : Prop := (t3 (e12) (e5))
  let e15  : Prop := (t0 (e14) (e7))
  have v0 : ((show Prop from (t0 (e6) (e9)))) := p149 _ _ _
  have v1 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p177 _ _
  have v2 : (e6) := p380 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (e2 w0)) ((fun w0 : M => v1 w0))
  have v3 : (e9) := ((v0) (v2))
  have v4 : ((show Prop from (t0 (e13) (e15)))) := p149 _ _ _
  have v5 : (e13) := p450 (M := M) _ (fun w0 : M => (a1 w0))
  have v6 : (e15) := ((v4) (v5))
  have v7 : (e14) := p177 _ _
  have v8 : (e7) := ((v6) (v7))
  have v9 : (e8) := ((v3) (v8))
  exact v9
-- Actual MMB 452 bian1exi
theorem p480 (a2 : M → M → Prop) (a3 : M → M → Prop) (h0 : (∀ z0 : M, (g529 (M := M) a2 a3 z0))) (h1 : (∀ z0 : M, (g530 (M := M) a2 a3 z0))) (h2 : (∀ z0 : M, (∀ z1 : M, (g531 (M := M) a2 a3 z0 z1)))) : (∀ z0 : M, (∀ z1 : M, (g532 (M := M) a2 a3 z0 z1))) := by
  let e0 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (a2 x0_0 u0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (a3 u0 u1))
  let e3 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (a3 u0 x0_0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e3 u0))
  let e6 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e7 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0 u1) (e7 u0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t3 (a2 u0 u1) (a3 u0 u1))
  let e10 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0 u1) (e9 u0 u1))
  let e11 (u0 : M) (u1 : M) : Prop := (t3 (a3 u0 u1) (a2 u0 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0 u1) (e11 u0 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0) (a2 u0 u1))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0) (e0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t3 (e0 u1) (e3 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e0 x0_0))))) := p410 (M := M) (fun w0 : M => (fun w1 : M => (a2 w1 w0))) ((fun w1 : M => h0 w1))
  have v1 : (∀ z0 : M, (∀ z1 : M, (e2 z0 z1))) := fun z0 : M => fun z1 : M => p429 (M := M) z1 (fun w0 : M => (a2 w0 z1)) (fun w0 : M => (a3 w0 z1)) (h1 z1) ((fun w0 : M => h2 w0 z1)) z0
  have v2 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p419 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (a3 z0 w0)) (v0) ((fun w0 : M => v1 z0 w0)) z1
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3 x0_0))))) := p410 (M := M) (fun w0 : M => (fun w1 : M => (a3 w0 w1))) ((fun w1 : M => h1 w1))
  have v4 : (∀ z0 : M, (∀ z1 : M, (e8 z0 z1))) := fun z0 : M => fun z1 : M => p341 (M := M) z1 z0
  have v5 : (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) := fun z0 : M => fun z1 : M => p10 (e6 z0 z1) (e7 z0 z1) (e9 z0 z1) (h2 z0 z1) (v4 z0 z1)
  have v6 : (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) := fun z0 : M => fun z1 : M => p144 (e6 z0 z1) (a2 z0 z1) (a3 z0 z1) (v5 z0 z1)
  have v7 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p429 (M := M) z0 (fun w0 : M => (a3 z0 w0)) (fun w0 : M => (a2 z0 w0)) (h0 z0) ((fun w0 : M => v6 z0 w0)) z1
  have v8 : (∀ z0 : M, (∀ z1 : M, (e14 z0 z1))) := fun z0 : M => fun z1 : M => p419 (M := M) (fun w0 : M => (e3 w0)) (fun w0 : M => (a2 w0 z1)) (v3) ((fun w0 : M => v7 w0 z1)) z0
  have v9 : (∀ z0 : M, (∀ z1 : M, (e15 z0 z1))) := fun z0 : M => fun z1 : M => p112 (e0 z1) (e3 z0) (v2 z0 z1) (v8 z0 z1)
  exact v9
-- Actual MMB 481 cbval
theorem p481 (a2 : M → Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (g533 (M := M) a2 a3 z0 z1)))) : (g534 (M := M) a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a3 u0)))
  have v0 : (∀ z0 : M, (e0 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v1 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (a3 z0)
  have v2 : ((show Prop from (t3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (a3 x0_0)))))))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (a3 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => h0 w0 w1))) 0 0
  exact v2
-- Actual MMB 482 cbvexh
theorem p482 (a2 : M → M → Prop) (a3 : M → M → Prop) (h0 : (∀ z0 : M, (g529 (M := M) a2 a3 z0))) (h1 : (∀ z0 : M, (g530 (M := M) a2 a3 z0))) (h2 : (∀ z0 : M, (∀ z1 : M, (g531 (M := M) a2 a3 z0 z1)))) : (∀ z0 : M, (∀ z1 : M, (g535 (M := M) a2 a3 z0 z1))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t1 (a2 u0 u1))
  let e1 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e0 x0_0 u0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t1 (a3 u0 u1))
  let e3 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e1 u1) (e3 u0))
  let e5 (u0 : M) : Prop := (t1 (e1 u0))
  let e6 (u0 : M) : Prop := (t1 (e3 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t3 (e5 u1) (e6 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0 u1) (e7 u0 u1))
  let e9 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (a2 x0_0 u0)))
  let e10 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (a3 u0 x0_0)))
  let e11 (u0 : M) (u1 : M) : Prop := (t3 (e9 u1) (e10 u0))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0 u1) (e11 u0 u1))
  let e13 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e14 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e15 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e16 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e2 u0 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0 u1) (e16 u0 u1))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e8 z0 z1))) := fun z0 : M => fun z1 : M => p185 (e1 z1) (e3 z0)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) from v0)
  have v2 : (∀ z0 : M, (e13 z0)) := fun z0 : M => p411 (M := M) (fun w0 : M => (a2 z0 w0)) (h0 z0)
  have v3 : (∀ z0 : M, (e14 z0)) := fun z0 : M => p411 (M := M) (fun w0 : M => (a3 w0 z0)) (h1 z0)
  have v4 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p187 (e15 z0 z1) (a2 z0 z1) (a3 z0 z1) (h2 z0 z1)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p480 (M := M) (fun w0 : M => (fun w1 : M => (e0 w0 w1))) (fun w0 : M => (fun w1 : M => (e2 w0 w1))) ((fun w0 : M => v2 w0)) ((fun w1 : M => v3 w1)) ((fun w0 : M => (fun w1 : M => v4 w0 w1))) z0 z1
  have v6 : (∀ z0 : M, (∀ z1 : M, (e11 z0 z1))) := fun z0 : M => fun z1 : M => b3 (e4 z0 z1) (e11 z0 z1) (v1 z0 z1) (v5 z0 z1)
  exact v6
-- Actual MMB 483 cbvex
theorem p483 (a2 : M → Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (g533 (M := M) a2 a3 z0 z1)))) : (g536 (M := M) a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a3 u0)))
  have v0 : (∀ z0 : M, (e0 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v1 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (a3 z0)
  have v2 : ((show Prop from (t3 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show Prop from (t9 (M := M) (fun x0_0 : M => (a3 x0_0)))))))) := p482 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (a3 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => h0 w0 w1))) 0 0
  exact v2
-- Actual MMB 484 pimex
theorem p509 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (a4 : M) (h0 : (g354 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g355 (M := M) a0 a1 a2 a3 a4 )) : (g576 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0  : Prop := (t10 (M := M) (a1) (a3))
  let e1  : Prop := (t10 (M := M) (a2) (a4))
  let e11  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t13 (M := M) (a1) (a3)))) ((show Prop from (t13 (M := M) (a2) (a4))))))))
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e0) (e1))))))) := p350 (M := M) _ (a1) (a2) (a3) (a4) (h0) (h1)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t1 (e0)))) ((show Prop from (t1 (e1)))))))))) := p187 _ _ _ (v0)
  have v2 : (e11) := (show (e11) from v1)
  exact v2
-- Actual MMB 510 neeq
theorem p511 (a0 : Prop) (a1 : M) (a2 : M) (a3 : M) (h0 : (g350 (M := M) a0 a1 a2 a3 )) : (g578 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t10 (M := M) (a3) (a3))))))) := p354 (M := M) (a0) (a3)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t13 (M := M) (a1) (a3)))) ((show Prop from (t13 (M := M) (a2) (a3)))))))))) := p509 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 512 neeq1
theorem p512 (a0 : M) (a1 : M) (a2 : M)  : (g579 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t10 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t3 ((show Prop from (t13 (M := M) (a0) (a2)))) ((show Prop from (t13 (M := M) (a1) (a2)))))))))) := p511 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 513 neeq2d
theorem p515 (a0 : M) (a1 : M)  : (g582 (M := M) a0 a1 ) := by
  let e0  : Prop := (t10 (M := M) (a1) (a0))
  let e1  : Prop := (t10 (M := M) (a0) (a1))
  let e2  : Prop := (t0 (e0) (e1))
  let e9  : Prop := (t0 ((show Prop from (t13 (M := M) (a0) (a1)))) ((show Prop from (t13 (M := M) (a1) (a0)))))
  let e10  : Prop := (t0 (e2) (e9))
  have v0 : ((show Prop from (t0 (e2) ((show Prop from (t0 ((show Prop from (t1 (e1)))) ((show Prop from (t1 (e0)))))))))) := p40 _ _
  have v1 : (e10) := (show (e10) from v0)
  have v2 : (e2) := p341 (M := M) (a1) (a0)
  have v3 : (e9) := ((v1) (v2))
  exact v3
-- Actual MMB 516 sbq
theorem p516 (a1 : M) (a2 : M → Prop)  : (∀ z0 : M, (g583 (M := M) a1 a2 z0)) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e1 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (a2 u1))
  let e2 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (a2 u1) (e2 u0))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e3 u0 u1))
  let e5 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e6 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e7 (u0 : M) : Prop := (t2 (e5 u0) (a2 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t2 (e7 u1) (e6 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (e5 u1))
  let e10 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (e6 u0))
  let e11 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (e0 u0 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (a2 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e8 u0 u1) (e2 u0))
  let e14 (u0 : M) : Prop := (t0 (e6 u0) (e2 u0))
  let e15  : Prop := (t8 (M := M) (fun x0_0 : M => (e14 x0_0)))
  let e16 (u0 : M) : Prop := (t0 (e7 u0) (e15))
  let e17 (u0 : M) : Prop := (t0 (a2 u0) (e15))
  let e18 (u0 : M) : Prop := (t0 (e5 u0) (e17 u0))
  let e19  : Prop := (t9 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e20 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e5 u0)))
  let e22 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e23 (u0 : M) : Prop := (t0 (e15) (a2 u0))
  let e24 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e23 u0)))
  let e25 (u0 : M) : Prop := (t0 (e15) (e14 u0))
  let e26 (u0 : M) (u1 : M) : Prop := (t2 (e5 u1) (e6 u0))
  let e27 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e6 u0))
  let e28 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e2 u0))
  let e29 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0) (e28 u0 u1))
  let e30 (u0 : M) : Prop := (t0 (e14 u0) (e2 u0))
  let e31 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e30 u0))
  let e32 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0) (e1 u0 u1))
  let e33 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0) (a2 u1))
  let e34 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e33 u0 u1))
  let e35 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0) (e0 u0 u1))
  let e36 (u0 : M) (u1 : M) : Prop := (t0 (e5 u1) (e35 u0 u1))
  let e37 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e0 u0 u1))
  let e38 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e33 u0 u1))
  let e39 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0) (a2 u1))
  let e40 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e39 u0 u1))
  let e41 (u0 : M) (u1 : M) : Prop := (t0 (e26 u0 u1) (e23 u1))
  let e42 (u0 : M) (u1 : M) : Prop := (t0 (e6 u0) (e23 u1))
  let e43 (u0 : M) (u1 : M) : Prop := (t0 (e5 u1) (e42 u0 u1))
  let e44 (u0 : M) : Prop := (t0 (e19) (e23 u0))
  let e45 (u0 : M) : Prop := (t0 (e5 u0) (e44 u0))
  let e46 (u0 : M) : Prop := (t0 (e5 u0) (e23 u0))
  let e47 (u0 : M) : Prop := (t3 (a2 u0) (e15))
  let e48 (u0 : M) : Prop := (t0 (e5 u0) (e47 u0))
  let e50 (u0 : M) : Prop := (t3 (a2 u0) ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))))
  let e51 (u0 : M) : Prop := (t0 (e5 u0) (e50 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => b336 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v1 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p64 (e5 z1) (a2 z1) (e6 z0)
  have v2 : (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) := fun z0 : M => fun z1 : M => p54 (e7 z1) (e6 z0)
  have v3 : (∀ z0 : M, (∀ z1 : M, (e11 z0 z1))) := fun z0 : M => fun z1 : M => p359 (M := M) (e8 z0 z1) z1 (a1) z0 (v1 z0 z1) (v2 z0 z1)
  have v4 : (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) := fun z0 : M => fun z1 : M => p65 (e5 z1) (a2 z1) (e6 z0)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p15 (e8 z0 z1) (e0 z0 z1) (a2 z1) (e2 z0) (v0 z0 z1) (v3 z0 z1) (v4 z0 z1)
  have v6 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p372 (M := M) (e7 z0) (fun w0 : M => (e6 w0)) (fun w0 : M => (e2 w0)) ((fun w0 : M => v5 w0 z0))
  have v7 : (∀ z0 : M, (e18 z0)) := fun z0 : M => p84 (e5 z0) (a2 z0) (e15) (v6 z0)
  have v8 : (e19) := b330 (M := M) (a1)
  have v9 : (∀ z0 : M, (e20 z0)) := fun z0 : M => p405 (M := M) (e5 z0)
  have v10 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e15))))) := p418 (M := M) (fun w0 : M => (e14 w0))
  have v11 : (∀ z0 : M, (e22 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v12 : (∀ z0 : M, (e24 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (e15)) (fun w0 : M => (a2 z0)) (v10) (v11 z0)
  have v13 : (∀ z0 : M, (e25 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e14 w0)) z0
  have v14 : (∀ z0 : M, (∀ z1 : M, (e27 z0 z1))) := fun z0 : M => fun z1 : M => p54 (e5 z1) (e6 z0)
  have v15 : (∀ z0 : M, (∀ z1 : M, (e29 z0 z1))) := fun z0 : M => fun z1 : M => p29 (e26 z0 z1) (e6 z0) (e2 z0) (v14 z0 z1)
  have v16 : (∀ z0 : M, (∀ z1 : M, (e31 z0 z1))) := fun z0 : M => fun z1 : M => p23 (e14 z0) (e26 z0 z1) (e2 z0) (v15 z0 z1)
  have v17 : (∀ z0 : M, (∀ z1 : M, (e32 z0 z1))) := fun z0 : M => fun z1 : M => p392 (M := M) (fun w0 : M => (e1 z0 w0)) z1
  have v18 : (∀ z0 : M, (∀ z1 : M, (e34 z0 z1))) := fun z0 : M => fun z1 : M => p23 (e2 z0) (e0 z0 z1) (a2 z1) (v17 z0 z1)
  have v19 : (∀ z0 : M, (∀ z1 : M, (e36 z0 z1))) := fun z0 : M => fun z1 : M => p344 (M := M) z1 (a1) z0
  have v20 : (∀ z0 : M, (∀ z1 : M, (e37 z0 z1))) := fun z0 : M => fun z1 : M => p83 (e5 z1) (e6 z0) (e0 z0 z1) (v19 z0 z1)
  have v21 : (∀ z0 : M, (∀ z1 : M, (e38 z0 z1))) := fun z0 : M => fun z1 : M => p10 (e26 z0 z1) (e0 z0 z1) (e33 z0 z1) (v18 z0 z1) (v20 z0 z1)
  have v22 : (∀ z0 : M, (∀ z1 : M, (e40 z0 z1))) := fun z0 : M => fun z1 : M => p16 (e26 z0 z1) (e14 z0) (e2 z0) (a2 z1) (v16 z0 z1) (v21 z0 z1)
  have v23 : (∀ z0 : M, (∀ z1 : M, (e41 z0 z1))) := fun z0 : M => fun z1 : M => p17 (e26 z0 z1) (e15) (e14 z0) (a2 z1) (v13 z0) (v22 z0 z1)
  have v24 : (∀ z0 : M, (∀ z1 : M, (e43 z0 z1))) := fun z0 : M => fun z1 : M => p84 (e5 z1) (e6 z0) (e23 z1) (v23 z0 z1)
  have v25 : (∀ z0 : M, (e45 z0)) := fun z0 : M => p421 (M := M) (fun w0 : M => (e5 z0)) (fun w0 : M => (e6 w0)) (fun w0 : M => (e23 z0)) (v9 z0) (v12 z0) ((fun w0 : M => v24 w0 z0)) 0
  have v26 : (∀ z0 : M, (e46 z0)) := fun z0 : M => p7 (e5 z0) (e19) (e23 z0) (v8) (v25 z0)
  have v27 : (∀ z0 : M, (e48 z0)) := fun z0 : M => p113 (e5 z0) (a2 z0) (e15) (v7 z0) (v26 z0)
  have v28 : (∀ z0 : M, (e51 z0)) := (show (∀ z0 : M, (e51 z0)) from v27)
  exact v28
-- Actual MMB 517 sbqcom
theorem p518 (a1 : M) (a2 : M → Prop)  : (g585 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (a2 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0)))
  let e6 (u0 : M) : Prop := (t0 (e0 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0)))
  let e11  : Prop := (t11 (M := M) (fun x0_0 : M => ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))))))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (e0 z0)
  have v1 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p418 (M := M) (fun w0 : M => (e3 z0 w0))
  have v2 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (e0 z0)) (fun w0 : M => (e4 z0)) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => ((show Prop from (t8 (M := M) (fun x0_0 : M => (e6 x0_0))))))))) := p410 (M := M) (fun w0 : M => (fun w1 : M => (e6 w1))) ((fun w1 : M => v2 w1))
  have v4 : (e11) := (show (e11) from v3)
  exact v4
-- Actual MMB 519 nfsb
theorem p519 (a2 : M → M) (a3 : M → M → Prop) (h0 : (∀ z0 : M, (g586 (M := M) a2 a3 z0))) : (∀ z0 : M, (g587 (M := M) a2 a3 z0)) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 u1)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 u1)))
  let e4 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u2) (a3 u1 u2))
  let e5 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0 x0_0 u1)))
  let e6 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 u0 u1 x0_0)))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e0 u0 u2) (e6 u0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e8 u0 x0_0 u1)))
  let e10 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0 u0 u1)))
  let e11 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e10 x0_0 u0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (a3 u0 x0_1)))
  let e13 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e12 x0_0 u0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e1 z0 z1))) := fun z0 : M => fun z1 : M => p405 (M := M) (e0 z0 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => p405 (M := M) (e2 z0 z1)
  have v2 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e2 z0 z1)) (fun w0 : M => (a3 w0 z1)) (v1 z0 z1) (h0 z1)
  have v3 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p410 (M := M) (fun w0 : M => (fun w1 : M => (e4 z0 w0 w1))) ((fun w1 : M => v2 z0 w1))
  have v4 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e0 z0 z1)) (fun w0 : M => (e6 z0 w0)) (v0 z0 z1) (v3 z0)
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p410 (M := M) (fun w0 : M => (fun w1 : M => (e8 w1 w0 z0))) ((fun w1 : M => v4 w1 z0))
  have v6 : (∀ z0 : M, (e13 z0)) := (show (∀ z0 : M, (e13 z0)) from v5)
  exact v6
-- Actual MMB 520 sbeq1
theorem p520 (a1 : M → M) (a2 : M → M) (a3 : M → Prop)  : (∀ z0 : M, (g588 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a1 u0) (a2 u0))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e3 u0 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e6 (u0 : M) (u1 : M) : Prop := (t0 (e5 u0 u1) (a3 u1))
  let e7 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (e1 u0 u1) (e7 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e7 u0))
  let e10 (u0 : M) (u1 : M) : Prop := (t3 (e8 u0 u1) (e9 u0 u1))
  let e11 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e10 u0 u1))
  let e12 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0 u0)))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e9 x0_0 u0)))
  let e14 (u0 : M) : Prop := (t3 (e12 u0) (e13 u0))
  let e15 (u0 : M) : Prop := (t0 (e0 u0) (e14 u0))
  let e16 (u0 : M) : Prop := (t14 (M := M) (a1 u0) (fun x0_1 : M => (a3 x0_1)))
  let e17 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a3 x0_1)))
  let e18 (u0 : M) : Prop := (t3 (e16 u0) (e17 u0))
  let e19 (u0 : M) : Prop := (t0 (e0 u0) (e18 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p347 (M := M) z0 (a1 z1) (a2 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e11 z0 z1))) := fun z0 : M => fun z1 : M => p191 (e0 z1) (e1 z0 z1) (e2 z0 z1) (e7 z0) (v0 z0 z1)
  have v2 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p371 (M := M) (e0 z0) (fun w1 : M => (e8 w1 z0)) (fun w1 : M => (e9 w1 z0)) ((fun w1 : M => v1 w1 z0))
  have v3 : (∀ z0 : M, (e19 z0)) := (show (∀ z0 : M, (e19 z0)) from v2)
  exact v3
-- Actual MMB 521 sbeq1d
theorem p521 (a1 : M → Prop) (a2 : M → M) (a3 : M → M) (a4 : M → Prop) (h0 : (∀ z0 : M, (g589 (M := M) a1 a2 a3 a4 z0))) : (∀ z0 : M, (g590 (M := M) a1 a2 a3 a4 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a2 u0) (a3 u0))
  let e1 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e2 (u0 : M) : Prop := (t14 (M := M) (a3 u0) (fun x0_1 : M => (a4 x0_1)))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t0 (a1 u0) (e3 u0))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p520 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0)) (fun w0 : M => (a4 w0)) z0
  have v1 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p10 (a1 z0) (e0 z0) (e3 z0) (v0 z0) (h0 z0)
  exact v1
-- Actual MMB 522 sbeqd
theorem p522 (a0 : Prop) (a2 : M → M) (a3 : M → M) (a4 : M → Prop) (a5 : M → Prop) (h0 : (∀ z0 : M, (g591 (M := M) a0 a2 a3 a4 a5 z0))) (h1 : (∀ z0 : M, (g592 (M := M) a0 a2 a3 a4 a5 z0))) : (∀ z0 : M, (g593 (M := M) a0 a2 a3 a4 a5 z0)) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a3 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e1 u0 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (a0) (e2 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0 u1) (a4 u1))
  let e6 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0 u1) (a5 u1))
  let e7 (u0 : M) (u1 : M) : Prop := (t3 (e5 u0 u1) (e6 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t0 (a0) (e7 u0 u1))
  let e9 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e5 u0 x0_0)))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10 u0))
  let e12 (u0 : M) : Prop := (t0 (a0) (e11 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e9 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e1 u0 u1) (e10 u0))
  let e15 (u0 : M) (u1 : M) : Prop := (t3 (e13 u0 u1) (e14 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (a0) (e15 u0 u1))
  let e17 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0 u0)))
  let e18 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e14 x0_0 u0)))
  let e19 (u0 : M) : Prop := (t3 (e17 u0) (e18 u0))
  let e20 (u0 : M) : Prop := (t0 (a0) (e19 u0))
  let e21 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e22 (u0 : M) : Prop := (t14 (M := M) (a3 u0) (fun x0_1 : M => (a5 x0_1)))
  let e23 (u0 : M) : Prop := (t3 (e21 u0) (e22 u0))
  let e24 (u0 : M) : Prop := (t0 (a0) (e23 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => p349 (M := M) (a0) z0 (a2 z1) (a3 z1) (h0 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e8 z0 z1))) := fun z0 : M => fun z1 : M => p192 (a0) (e4 z0 z1) (a4 z1) (a5 z1) (h1 z1)
  have v2 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e5 z0 w1)) (fun w1 : M => (e6 z0 w1)) ((fun w1 : M => v1 z0 w1))
  have v3 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => p188 (a0) (e0 z0 z1) (e1 z0 z1) (e9 z0) (e10 z0) (v0 z0 z1) (v2 z0)
  have v4 : (∀ z0 : M, (e20 z0)) := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e13 w1 z0)) (fun w1 : M => (e14 w1 z0)) ((fun w1 : M => v3 w1 z0))
  have v5 : (∀ z0 : M, (e24 z0)) := (show (∀ z0 : M, (e24 z0)) from v4)
  exact v5
-- Actual MMB 523 sbeq2d
theorem p523 (a0 : Prop) (a2 : M → M) (a3 : M → Prop) (a4 : M → Prop) (h0 : (∀ z0 : M, (g594 (M := M) a0 a2 a3 a4 z0))) : (∀ z0 : M, (g595 (M := M) a0 a2 a3 a4 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a2 u0) (a2 u0))
  let e1 (u0 : M) : Prop := (t0 (a0) (e0 u0))
  let e2 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a3 x0_1)))
  let e3 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e4 (u0 : M) : Prop := (t3 (e2 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t0 (a0) (e4 u0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p354 (M := M) (a0) (a2 z0)
  have v1 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p522 (M := M) (a0) (fun w1 : M => (a2 w1)) (fun w1 : M => (a2 w1)) (fun w1 : M => (a3 w1)) (fun w1 : M => (a4 w1)) ((fun w1 : M => v0 w1)) ((fun w1 : M => h0 w1)) z0
  exact v1
-- Actual MMB 524 sbeq2i
theorem p525 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g453 (M := M) a1 a2 a3 )) : (∀ z0 : M, (g598 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t3 (a2 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e5  : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e7 (u0 : M) : Prop := (t3 (e5) (a3 u0))
  let e9 (u0 : M) : Prop := (t0 (e3) (e7 u0))
  let e11 (u0 : M) : Prop := (t3 (a2 u0) (e5))
  let e12 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t2 (e0 u0) (e3))
  let e14 (u0 : M) : Prop := (t0 (e13 u0) (e11 u0))
  let e15 (u0 : M) : Prop := (t0 (e3) (e2 u0))
  let e16 (u0 : M) : Prop := (t0 (e13 u0) (e1 u0))
  let e17 (u0 : M) : Prop := (t0 (e13 u0) (e7 u0))
  let e18 (u0 : M) : Prop := (t0 (e0 u0) (e9 u0))
  let e19  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e20 (u0 : M) : Prop := (t0 (e19) (e9 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3))))) := p418 (M := M) (fun w0 : M => (e2 w0))
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e5))))) := p518 (M := M) (a1) (fun w0 : M => (a2 w0))
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e7 x0_0))))) := p415 (M := M) (fun w0 : M => (e5)) (fun w0 : M => (a3 w0)) (v1) (h0)
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e9 x0_0))))) := p412 (M := M) (fun w0 : M => (e3)) (fun w0 : M => (e7 w0)) (v0) (v2)
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p516 (M := M) (a1) (fun w0 : M => (a2 w0)) z0
  have v5 : (∀ z0 : M, (e14 z0)) := fun z0 : M => p62 (e0 z0) (e3) (e11 z0) (v4 z0)
  have v6 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e2 w0)) z0
  have v7 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p85 (e3) (e0 z0) (e1 z0) (v6 z0)
  have v8 : (∀ z0 : M, (e17 z0)) := fun z0 : M => p147 (e13 z0) (e5) (a2 z0) (a3 z0) (v5 z0) (v7 z0)
  have v9 : (∀ z0 : M, (e18 z0)) := fun z0 : M => p84 (e0 z0) (e3) (e7 z0) (v8 z0)
  have v10 : (∀ z0 : M, (e20 z0)) := fun z0 : M => p420 (M := M) (fun w0 : M => (e0 w0)) (fun w0 : M => (e9 w0)) (v3) ((fun w0 : M => v9 w0)) z0
  have v11 : (e19) := b330 (M := M) (a1)
  have v12 : (∀ z0 : M, (e9 z0)) := fun z0 : M => b3 (e19) (e9 z0) (v10 z0) (v11)
  exact v12
-- Actual MMB 526 sbeh
theorem p526 (a1 : M) (a2 : M → Prop) (a3 : M → Prop) (h0 : (g453 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g454 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g599 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t3 (a2 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e5 (u0 : M) : Prop := (t3 ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3 u0))
  let e6 (u0 : M) : Prop := (t0 (e3) (e5 u0))
  have v0 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p525 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0)) (h0) z0
  have v1 : (e3) := b325 (M := M) (fun w0 : M => (e2 w0)) ((fun w0 : M => h1 w0))
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => b3 (e3) (e5 z0) (v0 z0) (v1)
  exact v2
-- Actual MMB 527 sbet
theorem p527 (a1 : M) (a2 : M → Prop) (a3 : Prop)  : (g600 (M := M) a1 a2 a3 ) := by
  let e1 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t3 (a2 u0) (a3))
  let e3 (u0 : M) : Prop := (t0 (e1 u0) (e2 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a3))))) := p405 (M := M) (a3)
  have v1 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e3 x0_0))))) ((show Prop from (t3 ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3))))))) := p525 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) 0
  exact v1
-- Actual MMB 528 sbe
theorem p528 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g601 (M := M) a1 a2 a3 ) := by
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (a3))))) := p405 (M := M) (a3)
  have v1 : ((show Prop from (t3 ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3)))) := p526 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) ((fun w0 : M => h0 w0)) 0
  exact v1
-- Actual MMB 529 sbed
theorem p529 (a0 : Prop) (a2 : M) (a3 : M → Prop) (a4 : Prop) (h0 : (∀ z0 : M, (g602 (M := M) a0 a2 a3 a4 z0))) : (g603 (M := M) a0 a2 a3 a4 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t3 (a3 u0) (a4))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e5  : Prop := (t3 ((show Prop from (t14 (M := M) (a2) (fun x0_1 : M => (a3 x0_1))))) (a4))
  have v0 : ((show Prop from (t0 (e3) (e5)))) := p527 (M := M) (a2) (fun w0 : M => (a3 w0)) (a4)
  have v1 : ((show Prop from (t0 (a0) (e3)))) := p372 (M := M) (a0) (fun w0 : M => (e0 w0)) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v2 : ((show Prop from (t0 (a0) (e5)))) := p10 (a0) (e3) (e5) (v0) (v1)
  exact v2
-- Actual MMB 530 dfsb2
theorem p530 (a1 : M) (a2 : M → Prop)  : (g604 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1  : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (a2 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t0 (e0 u0) (e4 u0))
  let e6  : Prop := (t8 (M := M) (fun x0_0 : M => (e5 x0_0)))
  let e8 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e9 (u0 : M) : Prop := (t0 (e8 u0) (a2 u0))
  let e10  : Prop := (t8 (M := M) (fun x0_0 : M => (e9 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e2 u0 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e8 u1) (e12 u0 u1))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e8 u1) (e2 u0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e14 u0 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0 u1) (e9 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e16 u0 u1))
  let e18 (u0 : M) : Prop := (t0 (e4 u0) (e10))
  let e19 (u0 : M) : Prop := (t0 (e0 u0) (e18 u0))
  let e20 (u0 : M) : Prop := (t0 (e0 u0) (e10))
  let e21 (u0 : M) : Prop := (t0 (e5 u0) (e20 u0))
  let e22 (u0 : M) : Prop := (t0 (e6) (e5 u0))
  let e23 (u0 : M) : Prop := (t0 (e6) (e20 u0))
  let e27 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e8 u1))
  let e28 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e27 u0 u1))
  let e29 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e8 u1))
  let e30 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e29 u0 u1))
  let e31 (u0 : M) (u1 : M) : Prop := (t0 (e9 u1) (e3 u0 u1))
  let e32 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e31 u0 u1))
  let e33 (u0 : M) : Prop := (t0 (e10) (e4 u0))
  let e34 (u0 : M) : Prop := (t0 (e0 u0) (e33 u0))
  let e35 (u0 : M) : Prop := (t0 (e10) (e5 u0))
  let e39  : Prop := (t3 ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (e10))
  have v0 : (e1) := b330 (M := M) (a1)
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e6))))) := p418 (M := M) (fun w0 : M => (e5 w0))
  have v2 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e10))))) := p405 (M := M) _
  have v3 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p344 (M := M) z1 (a1) z0
  have v4 : (∀ z0 : M, (∀ z1 : M, (e15 z0 z1))) := fun z0 : M => fun z1 : M => p23 _ _ _ (v3 z0 z1)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p30 _ _ _ _ (v4 z0 z1)
  have v6 : (∀ z0 : M, (e19 z0)) := fun z0 : M => p368 (M := M) _ (fun w0 : M => (e3 z0 w0)) (fun w0 : M => (e9 w0)) ((fun w0 : M => v5 z0 w0))
  have v7 : (∀ z0 : M, (e21 z0)) := fun z0 : M => p5 _ _ _ (v6 z0)
  have v8 : (∀ z0 : M, (e22 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e5 w0)) z0
  have v9 : (∀ z0 : M, (e23 z0)) := fun z0 : M => p10 _ _ _ (v7 z0) (v8 z0)
  have v10 : ((show Prop from (t0 (e6) ((show Prop from (t0 (e1) (e10))))))) := p421 (M := M) (fun w0 : M => (e6)) (fun w0 : M => (e0 w0)) (fun w0 : M => (e10)) (v1) (v2) ((fun w0 : M => v9 w0)) 0
  have v11 : ((show Prop from (t0 (e6) (e10)))) := p7 _ _ _ (v0) (v10)
  have v12 : (∀ z0 : M, (∀ z1 : M, (e28 z0 z1))) := fun z0 : M => fun z1 : M => Eq.trans
  have v13 : (∀ z0 : M, (∀ z1 : M, (e30 z0 z1))) := fun z0 : M => fun z1 : M => p23 _ _ _ (v12 z0 z1)
  have v14 : (∀ z0 : M, (∀ z1 : M, (e32 z0 z1))) := fun z0 : M => fun z1 : M => p30 _ _ _ _ (v13 z0 z1)
  have v15 : (∀ z0 : M, (e34 z0)) := fun z0 : M => p368 (M := M) _ (fun w0 : M => (e9 w0)) (fun w0 : M => (e3 z0 w0)) ((fun w0 : M => v14 z0 w0))
  have v16 : (∀ z0 : M, (e35 z0)) := fun z0 : M => p23 _ _ _ (v15 z0)
  have v17 : ((show Prop from (t0 (e10) (e6)))) := p338 (M := M) _ (fun w0 : M => (e5 w0)) ((fun w0 : M => v16 w0))
  have v18 : ((show Prop from (t3 (e6) (e10)))) := p112 _ _ (v11) (v17)
  have v19 : (e39) := (show (e39) from v18)
  exact v19
-- Actual MMB 531 dfsb3
theorem p531 (a1 : M) (a2 : M → Prop)  : (g605 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t2 (e0 u0) (a2 u0))
  let e2  : Prop := (t9 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e4 (u0 : M) : Prop := (t1 (e1 u0))
  let e5  : Prop := (t8 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e6 (u0 : M) : Prop := (t1 (a2 u0))
  let e7 (u0 : M) : Prop := (t3 (e5) (e6 u0))
  let e9 (u0 : M) : Prop := (t3 (a2 u0) ((show Prop from (t1 (e5)))))
  let e10 (u0 : M) : Prop := (t0 (e7 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t3 (a2 u0) (e2))
  let e12 (u0 : M) : Prop := (t0 (e7 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t0 (e0 u0) (e6 u0))
  let e14  : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15  : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (e6 x0_1)))
  let e16  : Prop := (t3 (e5) (e14))
  let e17  : Prop := (t3 (e15) (e14))
  let e18  : Prop := (t3 (e5) (e15))
  let e19  : Prop := (t0 (e17) (e18))
  let e21 (u0 : M) : Prop := (t3 (e4 u0) (e13 u0))
  let e22 (u0 : M) : Prop := (t3 (e6 u0) (e15))
  let e23 (u0 : M) : Prop := (t0 (e0 u0) (e22 u0))
  let e24 (u0 : M) : Prop := (t3 (e15) (e6 u0))
  let e25 (u0 : M) : Prop := (t0 (e0 u0) (e24 u0))
  let e26 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e27 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  have v0 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e2))))) := p416 (M := M) (fun w0 : M => (e1 w0))
  have v1 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p128 _ _
  have v2 : (∀ z0 : M, (e12 z0)) := (show (∀ z0 : M, (e12 z0)) from v1)
  have v3 : ((show Prop from (t0 (e16) (e19)))) := p152 _ _ _
  have v4 : (∀ z0 : M, (e21 z0)) := fun z0 : M => p272 _ _
  have v5 : (e16) := p367 (M := M) (fun w0 : M => (e4 w0)) (fun w0 : M => (e13 w0)) ((fun w0 : M => v4 w0))
  have v6 : (e19) := ((v3) (v5))
  have v7 : (e17) := p530 (M := M) (a1) (fun w0 : M => (e6 w0))
  have v8 : (e18) := ((v6) (v7))
  have v9 : (∀ z0 : M, (e23 z0)) := fun z0 : M => p516 (M := M) (a1) (fun w0 : M => (e6 w0)) z0
  have v10 : (∀ z0 : M, (e25 z0)) := fun z0 : M => p144 _ _ _ (v9 z0)
  have v11 : (∀ z0 : M, (e26 z0)) := fun z0 : M => p157 _ _ _ _ (v8) (v10 z0)
  have v12 : (∀ z0 : M, (e27 z0)) := fun z0 : M => p10 _ _ _ (v2 z0) (v11 z0)
  have v13 : ((show Prop from (t3 ((show Prop from (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (e2)))) := p526 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (e2)) (v0) ((fun w0 : M => v12 w0)) 0
  exact v13
-- Actual MMB 532 sbco
theorem p532 (a2 : M → M) (a3 : M → Prop)  : (∀ z0 : M, (g606 (M := M) a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e1 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (e0 x0_1)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (a2 u0))
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e0 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t14 (M := M) (a2 u0) (fun x0_1 : M => (a3 x0_1)))
  let e6 (u0 : M) : Prop := (t3 (e1 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t3 (e4 u0) (e5 u0))
  let e8 (u0 : M) : Prop := (t3 (e1 u0) (e5 u0))
  let e9 (u0 : M) : Prop := (t0 (e7 u0) (e8 u0))
  let e10 (u0 : M) : Prop := (t0 (e6 u0) (e9 u0))
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (a3 u0))
  let e13 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e12 x0_0 u0)))
  let e14 (u0 : M) : Prop := (t3 (e0 u0) (e13 u0))
  let e15 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e13 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t3 (e3 u0 u1) (e15 u0 u1))
  let e17 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e15 u0 x0_0)))
  let e18 (u0 : M) : Prop := (t3 (e4 u0) (e17 u0))
  have v0 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p149 (e1 z0) (e4 z0) (e5 z0)
  have v1 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p530 (M := M) (a2 z0) (fun w0 : M => (e0 w0))
  have v2 : (∀ z0 : M, (e9 z0)) := fun z0 : M => b3 (e6 z0) (e9 z0) (v0 z0) (v1 z0)
  have v3 : (∀ z0 : M, (e14 z0)) := fun z0 : M => p530 (M := M) z0 (fun w0 : M => (a3 w0))
  have v4 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => p194 (e2 z0 z1) (e0 z1) (e13 z1) (v3 z1)
  have v5 : (∀ z0 : M, (e18 z0)) := fun z0 : M => p367 (M := M) (fun w0 : M => (e3 z0 w0)) (fun w0 : M => (e15 z0 w0)) ((fun w0 : M => v4 z0 w0))
  have v6 : (∀ z0 : M, (e7 z0)) := (show (∀ z0 : M, (e7 z0)) from v5)
  have v7 : (∀ z0 : M, (e8 z0)) := fun z0 : M => b3 (e7 z0) (e8 z0) (v2 z0) (v6 z0)
  exact v7
-- Actual MMB 533 sbid
theorem p533 (a1 : M → Prop)  : (∀ z0 : M, (g607 (M := M) a1 z0)) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e1 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e0 x0_0 u0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (a1 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e4 u0))
  let e6 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e5 x0_0 u0)))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0)))
  let e8 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a1 u0)))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e6 u1) (e5 u0 u1))
  let e10 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e2 u0 u1))
  let e11 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0) (e3 u0 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e4 u0) (a1 u1))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e12 u0 u1))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e12 u0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (a1 u1))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e5 u0 u1) (e15 u0 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e6 u1) (e15 u0 u1))
  let e18 (u0 : M) : Prop := (t0 (e1 u0) (a1 u0))
  let e19 (u0 : M) : Prop := (t0 (e6 u0) (e18 u0))
  let e20 (u0 : M) : Prop := (t0 (e6 u0) (a1 u0))
  let e21 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e22 (u0 : M) : Prop := (t3 (e21 u0) (e4 u0))
  let e23 (u0 : M) (u1 : M) : Prop := (t3 (a1 u1) (e21 u0))
  let e24 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (e23 u0 u1))
  let e25 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e23 u0 u1))
  let e26 (u0 : M) (u1 : M) : Prop := (t3 (a1 u1) (e4 u0))
  let e27 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e26 u0 u1))
  let e28 (u0 : M) (u1 : M) : Prop := (t0 (a1 u1) (e4 u0))
  let e29 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e28 u0 u1))
  let e30 (u0 : M) (u1 : M) : Prop := (t0 (a1 u1) (e5 u0 u1))
  let e31 (u0 : M) : Prop := (t0 (a1 u0) (e6 u0))
  let e32 (u0 : M) : Prop := (t3 (e6 u0) (a1 u0))
  let e33 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e34 (u0 : M) : Prop := (t3 (e33 u0) (a1 u0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => b330 (M := M) z0
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p418 (M := M) (fun w0 : M => (e5 w0 z0))
  have v2 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p405 (M := M) (a1 z0)
  have v3 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p392 (M := M) (fun w0 : M => (e5 w0 z1)) z0
  have v4 : (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) := fun z0 : M => fun z1 : M => p341 (M := M) z0 z1
  have v5 : (∀ z0 : M, (∀ z1 : M, (e11 z0 z1))) := fun z0 : M => fun z1 : M => p392 (M := M) (fun w0 : M => (e3 z0 w0)) z1
  have v6 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p23 (e4 z0) (e2 z0 z1) (a1 z1) (v5 z0 z1)
  have v7 : (∀ z0 : M, (∀ z1 : M, (e14 z0 z1))) := fun z0 : M => fun z1 : M => p11 (e0 z0 z1) (e2 z0 z1) (e12 z0 z1) (v4 z0 z1) (v6 z0 z1)
  have v8 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => p5 (e0 z0 z1) (e4 z0) (a1 z1) (v7 z0 z1)
  have v9 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p11 (e6 z1) (e5 z0 z1) (e15 z0 z1) (v3 z0 z1) (v8 z0 z1)
  have v10 : (∀ z0 : M, (e19 z0)) := fun z0 : M => p421 (M := M) (fun w0 : M => (e6 z0)) (fun w0 : M => (e0 w0 z0)) (fun w0 : M => (a1 z0)) (v1 z0) (v2 z0) ((fun w0 : M => v9 w0 z0)) 0
  have v11 : (∀ z0 : M, (e20 z0)) := fun z0 : M => p7 (e6 z0) (e1 z0) (a1 z0) (v0 z0) (v10 z0)
  have v12 : (∀ z0 : M, (e22 z0)) := fun z0 : M => p530 (M := M) z0 (fun w0 : M => (a1 w0))
  have v13 : (∀ z0 : M, (∀ z1 : M, (e24 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a1 w0)) z1
  have v14 : (∀ z0 : M, (∀ z1 : M, (e25 z0 z1))) := fun z0 : M => fun z1 : M => p10 (e0 z0 z1) (e2 z0 z1) (e23 z0 z1) (v13 z0 z1) (v4 z0 z1)
  have v15 : (∀ z0 : M, (∀ z1 : M, (e27 z0 z1))) := fun z0 : M => fun z1 : M => p159 (e0 z0 z1) (a1 z1) (e21 z0) (e4 z0) (v12 z0) (v14 z0 z1)
  have v16 : (∀ z0 : M, (∀ z1 : M, (e29 z0 z1))) := fun z0 : M => fun z1 : M => p106 (e0 z0 z1) (a1 z1) (e4 z0) (v15 z0 z1)
  have v17 : (∀ z0 : M, (∀ z1 : M, (e30 z0 z1))) := fun z0 : M => fun z1 : M => p23 (e0 z0 z1) (a1 z1) (e4 z0) (v16 z0 z1)
  have v18 : (∀ z0 : M, (e31 z0)) := fun z0 : M => p338 (M := M) (a1 z0) (fun w0 : M => (e5 w0 z0)) ((fun w0 : M => v17 w0 z0))
  have v19 : (∀ z0 : M, (e32 z0)) := fun z0 : M => p112 (e6 z0) (a1 z0) (v11 z0) (v18 z0)
  have v20 : (∀ z0 : M, (e34 z0)) := (show (∀ z0 : M, (e34 z0)) from v19)
  exact v20
-- Actual MMB 534 sbcom
theorem p539 (a2 : M) (a3 : M → M → Prop) (a4 : M → M → Prop) (h0 : (∀ z0 : M, (g620 (M := M) a2 a3 a4 z0))) (h1 : (∀ z0 : M, (g621 (M := M) a2 a3 a4 z0))) (h2 : (∀ z0 : M, (∀ z1 : M, (g622 (M := M) a2 a3 a4 z0 z1)))) : (∀ z0 : M, (∀ z1 : M, (g623 (M := M) a2 a3 a4 z0 z1))) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e1 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 u1)))
  let e2 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e0 u0 u1) (a3 u1 u2))
  let e3 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 u1 x0_0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e5 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0 u1)))
  let e6 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e4 u0 u2) (a4 u1 u2))
  let e7 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0 x0_0 u1)))
  let e8 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e9 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e0 u0 u1) (e4 u0 u2))
  let e10 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e8 u1 u2) (e9 u0 u1 u2))
  let e11 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e2 u0 u1 u2) (e6 u0 u1 u2))
  let e12 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e8 u1 u2) (e11 u0 u1 u2))
  let e13 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e2 u0 x0_0 u1)))
  let e14 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 u0 u1 x0_0)))
  let e15 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e13 u0 u2) (e14 u0 u1))
  let e16 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e16 u0) (e13 u0 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t0 (e16 u0) (e14 u0 u1))
  let e19 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e17 u0 u2) (e18 u0 u1))
  let e20 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e17 x0_0 u0)))
  let e21 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e18 x0_0 u0)))
  let e22 (u0 : M) (u1 : M) : Prop := (t3 (e20 u1) (e21 u0))
  let e23 (u0 : M) : Prop := (t14 (M := M) (a2) (fun x0_1 : M => (a3 x0_1 u0)))
  let e24 (u0 : M) : Prop := (t14 (M := M) (a2) (fun x0_1 : M => (a4 u0 x0_1)))
  let e25 (u0 : M) (u1 : M) : Prop := (t3 (e23 u1) (e24 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e1 z0 z1))) := fun z0 : M => fun z1 : M => p405 (M := M) (e0 z0 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e0 z0 z1)) (fun w0 : M => (a3 z1 w0)) (v0 z0 z1) (h0 z1)
  have v2 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p405 (M := M) (e4 z0 z1)
  have v3 : (∀ z0 : M, (∀ z1 : M, (e7 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e4 z0 z1)) (fun w0 : M => (a4 w0 z1)) (v2 z0 z1) (h1 z1)
  have v4 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e10 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p346 (M := M) z1 z2 z0
  have v5 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e12 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e8 z1 z2) (e0 z0 z1) (e4 z0 z2) (a3 z1 z2) (a4 z1 z2) (v4 z0 z1 z2) (h2 z1 z2)
  have v6 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e15 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p480 (M := M) (fun w0 : M => (fun w1 : M => (e2 z0 w0 w1))) (fun w0 : M => (fun w1 : M => (e6 z0 w0 w1))) ((fun w0 : M => v1 z0 w0)) ((fun w1 : M => v3 z0 w1)) ((fun w0 : M => (fun w1 : M => v5 z0 w0 w1))) z1 z2
  have v7 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e19 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p194 (e16 z0) (e13 z0 z2) (e14 z0 z1) (v6 z0 z1 z2)
  have v8 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := fun z0 : M => fun z1 : M => p367 (M := M) (fun w0 : M => (e17 w0 z1)) (fun w0 : M => (e18 w0 z0)) ((fun w0 : M => v7 w0 z0 z1))
  have v9 : (∀ z0 : M, (∀ z1 : M, (e25 z0 z1))) := (show (∀ z0 : M, (∀ z1 : M, (e25 z0 z1))) from v8)
  exact v9
-- Actual MMB 540 cbvsb
theorem p541 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g626 (M := M) a1 a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t0 (e0 u0) (a2 u0))
  let e2  : Prop := (t8 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e4  : Prop := (t3 (e3) (e2))
  let e5  : Prop := (t3 (e3) (a3))
  let e6  : Prop := (t3 (e2) (a3))
  let e7  : Prop := (t0 (e5) (e6))
  have v0 : ((show Prop from (t0 (e4) (e7)))) := p151 (e2) (e3) (a3)
  have v1 : (e4) := p530 (M := M) (a1) (fun w0 : M => (a2 w0))
  have v2 : (e7) := b3 (e4) (e7) (v0) (v1)
  have v3 : (e5) := p528 (M := M) (a1) (fun w0 : M => (a2 w0)) (a3) ((fun w0 : M => h0 w0))
  have v4 : (e6) := b3 (e5) (e6) (v2) (v3)
  exact v4
-- Actual MMB 542 aleqed
theorem p543 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g628 (M := M) a1 a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t2 (e0 u0) (a2 u0))
  let e2  : Prop := (t9 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e4  : Prop := (t3 (e3) (e2))
  let e5  : Prop := (t3 (e3) (a3))
  let e6  : Prop := (t3 (e2) (a3))
  let e7  : Prop := (t0 (e5) (e6))
  have v0 : ((show Prop from (t0 (e4) (e7)))) := p151 (e2) (e3) (a3)
  have v1 : (e4) := p531 (M := M) (a1) (fun w0 : M => (a2 w0))
  have v2 : (e7) := b3 (e4) (e7) (v0) (v1)
  have v3 : (e5) := p528 (M := M) (a1) (fun w0 : M => (a2 w0)) (a3) ((fun w0 : M => h0 w0))
  have v4 : (e6) := b3 (e5) (e6) (v2) (v3)
  exact v4
-- Actual MMB 544 exeqed
theorem p547 (a2 : M → Prop)  : (g632 (M := M) a2 ) := by
  let e0 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e1 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e2 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0)))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (a2 u0) (e1 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0 u1) (e4 u0 u1))
  have v0 : (∀ z0 : M, (e0 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v1 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a2 w0))
  have v2 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z1 (fun w0 : M => (a2 w0)) z0
  have v3 : ((show Prop from (t3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0)))))))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (e1 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => v2 w0 w1))) 0 0
  exact v3
-- Actual MMB 548 cbvexs
theorem p548 (a2 : M → Prop)  : (g633 (M := M) a2 ) := by
  let e0 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e1 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e2 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0)))
  let e3 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (a2 u0) (e1 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e3 u0 u1) (e4 u0 u1))
  have v0 : (∀ z0 : M, (e0 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v1 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a2 w0))
  have v2 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z1 (fun w0 : M => (a2 w0)) z0
  have v3 : ((show Prop from (t3 ((show Prop from (t9 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e1 x0_0)))))))) := p482 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (e1 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => v2 w0 w1))) 0 0
  exact v3
-- Actual MMB 549 cbvald
theorem p549 (a2 : Prop) (a3 : M → Prop) (a4 : M → Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (g634 (M := M) a2 a3 a4 z0 z1)))) : (g635 (M := M) a2 a3 a4 ) := by
  let e0  : Prop := (t8 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e1 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e2  : Prop := (t8 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : Prop := (t3 (e0) (e2))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e6 (u0 : M) (u1 : M) : Prop := (t3 (a3 u0) (a4 u1))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e5 u0 u1) (e6 u0 u1))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e9 (u0 : M) : Prop := (t3 (e1 u0) (a4 u0))
  let e10 (u0 : M) : Prop := (t0 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a2) (e8 u0))
  let e12 (u0 : M) : Prop := (t0 (a2) (e9 u0))
  let e13  : Prop := (t8 (M := M) (fun x0_0 : M => (a4 x0_0)))
  have v0 : (e3) := p547 (M := M) (fun w0 : M => (a3 w0))
  have v1 : ((show Prop from (t0 (a2) (e3)))) := p4 (a2) (e3) (v0)
  have v2 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p527 (M := M) z0 (fun w0 : M => (a3 w0)) (a4 z0)
  have v3 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p372 (M := M) (a2) (fun w0 : M => (e5 w0 z0)) (fun w0 : M => (e6 w0 z0)) ((fun w0 : M => h0 w0 z0))
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p10 (a2) (e8 z0) (e9 z0) (v2 z0) (v3 z0)
  have v5 : ((show Prop from (t0 (a2) ((show Prop from (t3 (e2) (e13))))))) := p371 (M := M) (a2) (fun w1 : M => (e1 w1)) (fun w1 : M => (a4 w1)) ((fun w1 : M => v4 w1))
  have v6 : ((show Prop from (t0 (a2) ((show Prop from (t3 (e0) (e13))))))) := p145 (a2) (e0) (e2) (e13) (v1) (v5)
  exact v6
-- Actual MMB 550 cbvexd
theorem p550 (a2 : Prop) (a3 : M → Prop) (a4 : M → Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (g634 (M := M) a2 a3 a4 z0 z1)))) : (g636 (M := M) a2 a3 a4 ) := by
  let e0  : Prop := (t9 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e1 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e2  : Prop := (t9 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e3  : Prop := (t3 (e0) (e2))
  let e5 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e6 (u0 : M) (u1 : M) : Prop := (t3 (a3 u0) (a4 u1))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e5 u0 u1) (e6 u0 u1))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e7 x0_0 u0)))
  let e9 (u0 : M) : Prop := (t3 (e1 u0) (a4 u0))
  let e10 (u0 : M) : Prop := (t0 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a2) (e8 u0))
  let e12 (u0 : M) : Prop := (t0 (a2) (e9 u0))
  let e13  : Prop := (t9 (M := M) (fun x0_0 : M => (a4 x0_0)))
  have v0 : (e3) := p548 (M := M) (fun w0 : M => (a3 w0))
  have v1 : ((show Prop from (t0 (a2) (e3)))) := p4 (a2) (e3) (v0)
  have v2 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p527 (M := M) z0 (fun w0 : M => (a3 w0)) (a4 z0)
  have v3 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p372 (M := M) (a2) (fun w0 : M => (e5 w0 z0)) (fun w0 : M => (e6 w0 z0)) ((fun w0 : M => h0 w0 z0))
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p10 (a2) (e8 z0) (e9 z0) (v2 z0) (v3 z0)
  have v5 : ((show Prop from (t0 (a2) ((show Prop from (t3 (e2) (e13))))))) := p379 (M := M) (a2) (fun w1 : M => (e1 w1)) (fun w1 : M => (a4 w1)) ((fun w1 : M => v4 w1))
  have v6 : ((show Prop from (t0 (a2) ((show Prop from (t3 (e0) (e13))))))) := p145 (a2) (e0) (e2) (e13) (v1) (v5)
  exact v6
-- Actual MMB 551 pimexeqed
theorem p554 (a0 : (M → Prop))  : (g640 (M := M) a0 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t3 (e0 u0) (e0 u0))
  let e3  : Prop := (t17 (M := M) (a0) (a0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p115 (e0 z0)
  have v1 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e3) := (show (e3) from v1)
  exact v2
-- Actual MMB 555 eqscom
theorem p555 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g641 (M := M) a0 a1 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e0 u0))
  let e4 (u0 : M) : Prop := (t0 (e2 u0) (e3 u0))
  let e10  : Prop := (t0 ((show Prop from (t17 (M := M) (a0) (a1)))) ((show Prop from (t17 (M := M) (a1) (a0)))))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p142 (e0 z0) (e1 z0)
  have v1 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e3 x0_0)))))))) := p337 (M := M) (fun w0 : M => (e2 w0)) (fun w0 : M => (e3 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e10) := (show (e10) from v1)
  exact v2
-- Actual MMB 556 eqscomb
theorem p556 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g642 (M := M) a0 a1 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e1  : Prop := (t17 (M := M) (a1) (a0))
  have v0 : ((show Prop from (t0 (e0) (e1)))) := p555 (M := M) (a0) (a1)
  have v1 : ((show Prop from (t0 (e1) (e0)))) := p555 (M := M) (a1) (a0)
  have v2 : ((show Prop from (t3 (e0) (e1)))) := p112 (e0) (e1) (v0) (v1)
  exact v2
-- Actual MMB 557 eqstr
theorem p557 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g643 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e3 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e4 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e5 (u0 : M) : Prop := (t3 (e0 u0) (e2 u0))
  let e6 (u0 : M) : Prop := (t0 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (e3 u0) (e6 u0))
  let e17  : Prop := (t0 ((show Prop from (t17 (M := M) (a0) (a1)))) ((show Prop from (t0 ((show Prop from (t17 (M := M) (a1) (a2)))) ((show Prop from (t17 (M := M) (a0) (a2))))))))
  have v0 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p149 _ _ _
  have v1 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e3 x0_0))))) ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e4 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e5 x0_0))))))))))) := p370 (M := M) (fun w0 : M => (e3 w0)) (fun w0 : M => (e4 w0)) (fun w0 : M => (e5 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e17) := (show (e17) from v1)
  exact v2
-- Actual MMB 558 eqstr2
theorem p559 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g645 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e3  : Prop := (t0 ((show Prop from (t17 (M := M) (a1) (a2)))) ((show Prop from (t17 (M := M) (a0) (a2)))))
  let e5  : Prop := (t17 (M := M) (a1) (a0))
  have v0 : ((show Prop from (t0 (e0) (e3)))) := p557 (M := M) (a0) (a1) (a2)
  have v1 : ((show Prop from (t0 (e5) (e0)))) := p555 (M := M) (a1) (a0)
  have v2 : ((show Prop from (t0 (e5) (e3)))) := p10 (e5) (e0) (e3) (v0) (v1)
  exact v2
-- Actual MMB 560 eqstr4
theorem p560 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g646 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a2) (a1))
  let e1  : Prop := (t17 (M := M) (a1) (a2))
  let e3  : Prop := (t17 (M := M) (a0) (a1))
  let e4  : Prop := (t17 (M := M) (a0) (a2))
  have v0 : ((show Prop from (t0 (e0) (e1)))) := p555 (M := M) (a2) (a1)
  have v1 : ((show Prop from (t0 (e3) ((show Prop from (t0 (e1) (e4))))))) := p557 (M := M) (a0) (a1) (a2)
  have v2 : ((show Prop from (t0 (e3) ((show Prop from (t0 (e0) (e4))))))) := p17 (e3) (e0) (e1) (e4) (v0) (v1)
  exact v2
-- Actual MMB 561 eqstr3d
theorem p561 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g647 (M := M) a0 a1 a2 a3 )) (h1 : (g648 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a1) (a0))
  let e1  : Prop := (t17 (M := M) (a1) (a2))
  let e2  : Prop := (t17 (M := M) (a0) (a2))
  have v0 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e1) (e2))))))) := p559 (M := M) (a0) (a1) (a2)
  have v1 : ((show Prop from (t0 (a3) (e2)))) := p15 (a3) (e0) (e1) (e2) (v0) (h0) (h1)
  exact v1
-- Actual MMB 562 eqsidd
theorem p562 (a0 : Prop) (a1 : (M → Prop))  : (g650 (M := M) a0 a1 ) := by
  let e0  : Prop := (t17 (M := M) (a1) (a1))
  have v0 : (e0) := p554 (M := M) (a1)
  have v1 : ((show Prop from (t0 (a0) (e0)))) := p4 (a0) (e0) (v0)
  exact v1
-- Actual MMB 563 eqscomd
theorem p563 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : Prop) (h0 : (g651 (M := M) a0 a1 a2 )) : (g652 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e1  : Prop := (t17 (M := M) (a1) (a0))
  have v0 : ((show Prop from (t0 (e0) (e1)))) := p555 (M := M) (a0) (a1)
  have v1 : ((show Prop from (t0 (a2) (e1)))) := p10 (a2) (e0) (e1) (v0) (h0)
  exact v1
-- Actual MMB 564 eqstrd
theorem p564 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g653 (M := M) a0 a1 a2 a3 )) (h1 : (g648 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e1  : Prop := (t17 (M := M) (a1) (a2))
  let e2  : Prop := (t17 (M := M) (a0) (a2))
  have v0 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e1) (e2))))))) := p557 (M := M) (a0) (a1) (a2)
  have v1 : ((show Prop from (t0 (a3) (e2)))) := p15 (a3) (e0) (e1) (e2) (v0) (h0) (h1)
  exact v1
-- Actual MMB 565 eqstr4d
theorem p565 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g653 (M := M) a0 a1 a2 a3 )) (h1 : (g654 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  let e1  : Prop := (t17 (M := M) (a2) (a1))
  let e2  : Prop := (t17 (M := M) (a0) (a2))
  have v0 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e1) (e2))))))) := p560 (M := M) (a0) (a1) (a2)
  have v1 : ((show Prop from (t0 (a3) (e2)))) := p15 (a3) (e0) (e1) (e2) (v0) (h0) (h1)
  exact v1
-- Actual MMB 566 syl5eqs
theorem p566 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g655 (M := M) a0 a1 a2 a3 )) (h1 : (g648 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t0 (a3) (e0)))) := p4 (a3) (e0) (h0)
  have v1 : ((show Prop from (t0 (a3) ((show Prop from (t17 (M := M) (a0) (a2))))))) := p564 (M := M) (a0) (a1) (a2) (a3) (v0) (h1)
  exact v1
-- Actual MMB 567 syl5eqsr
theorem p568 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g657 (M := M) a0 a1 a2 a3 )) (h1 : (g653 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a1) (a2))
  have v0 : ((show Prop from (t0 (a3) (e0)))) := p4 (a3) (e0) (h0)
  have v1 : ((show Prop from (t0 (a3) ((show Prop from (t17 (M := M) (a0) (a2))))))) := p564 (M := M) (a0) (a1) (a2) (a3) (h1) (v0)
  exact v1
-- Actual MMB 569 syl6eqsr
theorem p569 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : Prop) (h0 : (g658 (M := M) a0 a1 a2 a3 )) (h1 : (g653 (M := M) a0 a1 a2 a3 )) : (g649 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a2) (a1))
  have v0 : ((show Prop from (t0 (a3) (e0)))) := p4 (a3) (e0) (h0)
  have v1 : ((show Prop from (t0 (a3) ((show Prop from (t17 (M := M) (a0) (a2))))))) := p565 (M := M) (a0) (a1) (a2) (a3) (h1) (v0)
  exact v1
-- Actual MMB 570 eqstr3g
theorem p571 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : Prop) (h0 : (g663 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g664 (M := M) a0 a1 a2 a3 a4 )) (h2 : (g661 (M := M) a0 a1 a2 a3 a4 )) : (g662 (M := M) a0 a1 a2 a3 a4 ) := by
  have v0 : ((show Prop from (t0 (a4) ((show Prop from (t17 (M := M) (a0) (a3))))))) := p569 (M := M) (a0) (a1) (a3) (a4) (h1) (h2)
  have v1 : ((show Prop from (t0 (a4) ((show Prop from (t17 (M := M) (a2) (a3))))))) := p566 (M := M) (a2) (a0) (a3) (a4) (h0) (v0)
  exact v1
-- Actual MMB 572 eleq1
theorem p572 (a0 : (M → Prop)) (a1 : M) (a2 : M)  : (g665 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  let e1  : Prop := (t16 (M := M) (a1) (a0))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e5  : Prop := (t10 (M := M) (a2) (a1))
  let e6  : Prop := (t0 (e2) (e1))
  have v0 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e1) (e2))))))) := b553 (M := M) (a1) (a2) (a0)
  have v1 : ((show Prop from (t0 (e5) (e6)))) := b553 (M := M) (a2) (a1) (a0)
  have v2 : ((show Prop from (t0 (e0) (e5)))) := p341 (M := M) (a1) (a2)
  have v3 : ((show Prop from (t0 (e0) (e6)))) := p10 _ _ _ (v1) (v2)
  have v4 : ((show Prop from (t0 (e0) ((show Prop from (t3 (e1) (e2))))))) := p113 _ _ _ (v0) (v3)
  exact v4
-- Actual MMB 573 eleq2
theorem p573 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (g666 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e6  : Prop := (t16 (M := M) (a2) (a1))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t3 (e1 u0) (e5 u0))
  let e10  : Prop := (t3 (e2) (e6))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10))
  let e12 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  let e16  : Prop := (t0 ((show Prop from (t17 (M := M) (a0) (a1)))) (e10))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p572 (M := M) (a0) z0 (a2)
  have v1 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p572 (M := M) (a1) z0 (a2)
  have v2 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p233 (e0 z0) (e1 z0) (e2) (e5 z0) (e6) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0))))) (e10)))) := p440 (M := M) (a2) (fun w0 : M => (e9 w0)) (e10) ((fun w0 : M => v2 w0))
  have v4 : (e16) := (show (e16) from v3)
  exact v4
-- Actual MMB 574 eleq1d
theorem p574 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (h0 : (g667 (M := M) a0 a1 a2 a3 )) : (g668 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  let e3  : Prop := (t3 ((show Prop from (t16 (M := M) (a1) (a3)))) ((show Prop from (t16 (M := M) (a2) (a3)))))
  have v0 : ((show Prop from (t0 (e0) (e3)))) := p572 (M := M) (a3) (a1) (a2)
  have v1 : ((show Prop from (t0 (a0) (e3)))) := p10 (a0) (e0) (e3) (v0) (h0)
  exact v1
-- Actual MMB 575 eleq2d
theorem p575 (a0 : Prop) (a1 : M) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g669 (M := M) a0 a1 a2 a3 )) : (g670 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t17 (M := M) (a2) (a3))
  let e3  : Prop := (t3 ((show Prop from (t16 (M := M) (a1) (a2)))) ((show Prop from (t16 (M := M) (a1) (a3)))))
  have v0 : ((show Prop from (t0 (e0) (e3)))) := p573 (M := M) (a2) (a3) (a1)
  have v1 : ((show Prop from (t0 (a0) (e3)))) := p10 (a0) (e0) (e3) (v0) (h0)
  exact v1
-- Actual MMB 576 eleqd
theorem p576 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (g671 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g672 (M := M) a0 a1 a2 a3 a4 )) : (g673 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0  : Prop := (t16 (M := M) (a1) (a3))
  let e1  : Prop := (t16 (M := M) (a2) (a3))
  let e4  : Prop := (t16 (M := M) (a2) (a4))
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e0) (e1))))))) := p574 (M := M) (a0) (a1) (a2) (a3) (h0)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e1) (e4))))))) := p575 (M := M) (a0) (a2) (a3) (a4) (h1)
  have v2 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e0) (e4))))))) := p145 (a0) (e0) (e1) (e4) (v0) (v1)
  exact v2
-- Actual MMB 577 eqseqd
theorem p577 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (g674 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g675 (M := M) a0 a1 a2 a3 a4 )) : (g676 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a3))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a4))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (a0) (e6 u0))
  let e8 (u0 : M) : Prop := (t3 (e0 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t3 (e1 u0) (e5 u0))
  let e10 (u0 : M) : Prop := (t3 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a0) (e10 u0))
  let e19  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t17 (M := M) (a1) (a3)))) ((show Prop from (t17 (M := M) (a2) (a4))))))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p233 (a0) (e0 z0) (e1 z0) (e4 z0) (e5 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e8 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0))))))))))) := p371 (M := M) (a0) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e19) := (show (e19) from v3)
  exact v4
-- Actual MMB 578 eqseq
theorem p579 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g678 (M := M) a0 a1 a2 a3 )) : (g679 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a3) (a3))))))) := p562 (M := M) (a0) (a3)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t17 (M := M) (a1) (a3)))) ((show Prop from (t17 (M := M) (a2) (a3)))))))))) := p577 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 580 eqseq1
theorem p581 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g681 (M := M) a0 a1 a2 a3 )) : (g682 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a1) (a1))))))) := p562 (M := M) (a0) (a1)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t17 (M := M) (a1) (a2)))) ((show Prop from (t17 (M := M) (a1) (a3)))))))))) := p577 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 582 eqseq2
theorem p582 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g683 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a1) (a2))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t3 ((show Prop from (t17 (M := M) (a0) (a1)))) ((show Prop from (t17 (M := M) (a0) (a2)))))))))) := p581 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 583 abeq
theorem p583 (a1 : M → Prop) (a2 : M → Prop)  : (g684 (M := M) a1 a2 ) := by
  let e0  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (e4))
  let e6 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6 u0))
  let e8 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0)))
  let e9 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0)))
  let e10 (u0 : M) : Prop := (t3 (e2 u0) (e6 u0))
  let e11 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e10 u0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e13 (u0 : M) (u1 : M) : Prop := (t3 (a1 u1) (e2 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e12 u0 u1) (e13 u0 u1))
  let e15 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e6 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e12 u0 u1) (e15 u0 u1))
  let e17 (u0 : M) : Prop := (t3 (a1 u0) (a2 u0))
  let e18 (u0 : M) (u1 : M) : Prop := (t3 (e17 u1) (e10 u0))
  let e19 (u0 : M) (u1 : M) : Prop := (t0 (e12 u0 u1) (e18 u0 u1))
  let e20  : Prop := (t8 (M := M) (fun x0_0 : M => (e17 x0_0)))
  let e21 (u0 : M) : Prop := (t0 (e20) (e10 u0))
  let e22 (u0 : M) : Prop := (t3 (e1 u0) (e5 u0))
  let e23 (u0 : M) : Prop := (t0 (e20) (e22 u0))
  let e27  : Prop := (t0 (e20) ((show Prop from (t17 (M := M) (e0) (e4)))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a1 w1))
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a2 w1))
  have v2 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a1 w0))
  have v3 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a2 w0))
  have v4 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p415 (M := M) (fun w0 : M => (e2 z0)) (fun w0 : M => (e6 z0)) (v2 z0) (v3 z0)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e14 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a1 w0)) z1
  have v6 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v7 : (∀ z0 : M, (∀ z1 : M, (e19 z0 z1))) := fun z0 : M => fun z1 : M => p233 (e12 z0 z1) (a1 z1) (e2 z0) (a2 z1) (e6 z0) (v5 z0 z1) (v6 z0 z1)
  have v8 : (∀ z0 : M, (e21 z0)) := fun z0 : M => p429 (M := M) z0 (fun w0 : M => (e17 w0)) (fun w0 : M => (e10 z0)) (v4 z0) ((fun w0 : M => v7 z0 w0)) 0
  have v9 : (∀ z0 : M, (e23 z0)) := fun z0 : M => p172 (e20) (e2 z0) (e6 z0) (e1 z0) (e5 z0) (v0 z0) (v1 z0) (v8 z0)
  have v10 : ((show Prop from (t0 (e20) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e22 x0_0)))))))) := p338 (M := M) (e20) (fun w0 : M => (e22 w0)) ((fun w0 : M => v9 w0))
  have v11 : (e27) := (show (e27) from v10)
  exact v11
-- Actual MMB 584 abeqd
theorem p584 (a0 : Prop) (a2 : M → Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (g387 (M := M) a0 a2 a3 z0))) : (g685 (M := M) a0 a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t3 (a2 u0) (a3 u0))
  let e1  : Prop := (t8 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e4  : Prop := (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a3 x0_0))))))
  have v0 : ((show Prop from (t0 (e1) (e4)))) := p583 (M := M) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0))
  have v1 : ((show Prop from (t0 (a0) (e1)))) := p338 (M := M) (a0) (fun w0 : M => (e0 w0)) ((fun w0 : M => h0 w0))
  have v2 : ((show Prop from (t0 (a0) (e4)))) := p10 (a0) (e1) (e4) (v0) (v1)
  exact v2
-- Actual MMB 585 abeqi
theorem p585 (a1 : M → Prop) (a2 : M → Prop) (h0 : (∀ z0 : M, (g379 (M := M) a1 a2 z0))) : (g686 (M := M) a1 a2 ) := by
  let e0  : Prop := (t6)
  let e1 (u0 : M) : Prop := (t3 (a1 u0) (a2 u0))
  let e2 (u0 : M) : Prop := (t0 (e0) (e1 u0))
  let e5  : Prop := (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a1 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a2 x0_0))))))
  have v0 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p4 (e0) (e1 z0) (h0 z0)
  have v1 : ((show Prop from (t0 (e0) (e5)))) := p584 (M := M) (e0) (fun w1 : M => (a1 w1)) (fun w1 : M => (a2 w1)) ((fun w1 : M => v0 w1))
  have v2 : (e5) := p318 (e5) (v1)
  exact v2
-- Actual MMB 586 eqri
theorem p586 (a0 : (M → Prop)) (a1 : (M → Prop)) (h0 : (∀ z0 : M, (g687 (M := M) a0 a1 z0))) : (g688 (M := M) a0 a1 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e4  : Prop := (t17 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) := b325 (M := M) (fun w0 : M => (e2 w0)) ((fun w0 : M => h0 w0))
  have v1 : (e4) := (show (e4) from v0)
  exact v1
-- Actual MMB 587 eqrd
theorem p587 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : Prop) (h0 : (∀ z0 : M, (g689 (M := M) a0 a1 a2 z0))) : (g690 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e6  : Prop := (t0 (a2) ((show Prop from (t17 (M := M) (a0) (a1)))))
  have v0 : ((show Prop from (t0 (a2) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))))))) := p338 (M := M) (a2) (fun w0 : M => (e2 w0)) ((fun w0 : M => h0 w0))
  have v1 : (e6) := (show (e6) from v0)
  exact v1
-- Actual MMB 588 cbvabh
theorem p588 (a2 : M → M → Prop) (a3 : M → M → Prop) (h0 : (∀ z0 : M, (g529 (M := M) a2 a3 z0))) (h1 : (∀ z0 : M, (g530 (M := M) a2 a3 z0))) (h2 : (∀ z0 : M, (∀ z1 : M, (g531 (M := M) a2 a3 z0 z1)))) : (∀ z0 : M, (∀ z1 : M, (g691 (M := M) a2 a3 z0 z1))) := by
  let e0 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0 u0)))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e0 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1 u1)))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u0 u1))
  let e4 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a3 u0 x0_0)))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e4 u1))
  let e6 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 u1 x0_1)))
  let e7 (u0 : M) (u1 : M) : Prop := (t3 (e5 u0 u1) (e6 u0 u1))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e2 u0 u2) (e6 u0 u1))
  let e9 (u0 : M) (u1 : M) (u2 : M) : Prop := (t3 (e1 u0 u2) (e5 u0 u1))
  let e10 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e0 u1) (e4 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => b552 (M := M) z0 (fun w1 : M => (a2 w1 z1))
  have v1 : (∀ z0 : M, (∀ z1 : M, (e7 z0 z1))) := fun z0 : M => fun z1 : M => b552 (M := M) z0 (fun w1 : M => (a3 z1 w1))
  have v2 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e8 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p539 (M := M) z0 (fun w0 : M => (fun w1 : M => (a2 w0 w1))) (fun w0 : M => (fun w1 : M => (a3 w0 w1))) ((fun w0 : M => h0 w0)) ((fun w1 : M => h1 w1)) ((fun w0 : M => (fun w1 : M => h2 w0 w1))) z1 z2
  have v3 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e9 z0 z1 z2)))) := fun z0 : M => fun z1 : M => fun z2 : M => p174 (e2 z0 z2) (e6 z0 z1) (e1 z0 z2) (e5 z0 z1) (v0 z0 z2) (v1 z0 z1) (v2 z0 z1 z2)
  have v4 : (∀ z0 : M, (∀ z1 : M, (e10 z0 z1))) := fun z0 : M => fun z1 : M => p586 (M := M) (e0 z1) (e4 z0) ((fun w2 : M => v3 w2 z0 z1))
  exact v4
-- Actual MMB 589 cbvab
theorem p589 (a2 : M → Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (∀ z1 : M, (g533 (M := M) a2 a3 z0 z1)))) : (g692 (M := M) a2 a3 ) := by
  let e0 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a3 u0)))
  have v0 : (∀ z0 : M, (e0 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v1 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (a3 z0)
  have v2 : ((show Prop from (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a2 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a3 x0_0)))))))) := p588 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (a3 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v1 w1)) ((fun w0 : M => (fun w1 : M => h0 w0 w1))) 0 0
  exact v2
-- Actual MMB 590 cbvabs
theorem p592 (a1 : M → M) (a2 : M → Prop)  : (∀ z0 : M, (g695 (M := M) a1 a2 z0)) := by
  let e0  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e1 (u0 : M) : Prop := (t16 (M := M) (a1 u0) (e0))
  let e2 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e3 (u0 : M) : Prop := (t14 (M := M) (a1 u0) (fun x0_1 : M => (e2 x0_1)))
  let e4 (u0 : M) : Prop := (t14 (M := M) (a1 u0) (fun x0_1 : M => (a2 x0_1)))
  let e5 (u0 : M) : Prop := (t3 (e1 u0) (e3 u0))
  let e6 (u0 : M) : Prop := (t3 (e3 u0) (e4 u0))
  let e7 (u0 : M) : Prop := (t3 (e1 u0) (e4 u0))
  let e8 (u0 : M) : Prop := (t0 (e6 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (e5 u0) (e8 u0))
  let e10  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e11 (u0 : M) : Prop := (t16 (M := M) (a1 u0) (e10))
  let e12 (u0 : M) : Prop := (t3 (e1 u0) (e11 u0))
  let e13 (u0 : M) : Prop := (t3 (e11 u0) (e3 u0))
  let e14 (u0 : M) : Prop := (t0 (e13 u0) (e5 u0))
  let e15 (u0 : M) : Prop := (t0 (e12 u0) (e14 u0))
  let e16  : Prop := (t17 (M := M) (e0) (e10))
  let e17 (u0 : M) : Prop := (t0 (e16) (e12 u0))
  let e18 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a2 u0)))
  let e19 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0)))
  let e20 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e21 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e2 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e20 u0 u1) (e21 u0 u1))
  have v0 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p149 (e1 z0) (e3 z0) (e4 z0)
  have v1 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p149 (e1 z0) (e11 z0) (e3 z0)
  have v2 : (∀ z0 : M, (e17 z0)) := fun z0 : M => p573 (M := M) (e0) (e10) (a1 z0)
  have v3 : (∀ z0 : M, (e18 z0)) := fun z0 : M => p405 (M := M) (a2 z0)
  have v4 : (∀ z0 : M, (e19 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a2 w0))
  have v5 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v6 : (e16) := p588 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (e2 w1))) ((fun w0 : M => v3 w0)) ((fun w1 : M => v4 w1)) ((fun w0 : M => (fun w1 : M => v5 w1 w0))) 0 0
  have v7 : (∀ z0 : M, (e12 z0)) := fun z0 : M => b3 (e16) (e12 z0) (v2 z0) (v6)
  have v8 : (∀ z0 : M, (e14 z0)) := fun z0 : M => b3 (e12 z0) (e14 z0) (v1 z0) (v7 z0)
  have v9 : (∀ z0 : M, (e13 z0)) := fun z0 : M => b552 (M := M) (a1 z0) (fun w1 : M => (e2 w1))
  have v10 : (∀ z0 : M, (e5 z0)) := fun z0 : M => b3 (e13 z0) (e5 z0) (v8 z0) (v9 z0)
  have v11 : (∀ z0 : M, (e8 z0)) := fun z0 : M => b3 (e5 z0) (e8 z0) (v0 z0) (v10 z0)
  have v12 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p532 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (a2 w0)) z0
  have v13 : (∀ z0 : M, (e7 z0)) := fun z0 : M => b3 (e6 z0) (e7 z0) (v11 z0) (v12 z0)
  exact v13
-- Actual MMB 593 elabe
theorem p593 (a1 : M) (a2 : M → Prop) (a3 : Prop) (h0 : (∀ z0 : M, (g468 (M := M) a1 a2 a3 z0))) : (g696 (M := M) a1 a2 a3 ) := by
  let e1  : Prop := (t16 (M := M) (a1) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a2 x0_0))))))
  let e2  : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e3  : Prop := (t3 (e1) (e2))
  let e4  : Prop := (t3 (e2) (a3))
  let e5  : Prop := (t3 (e1) (a3))
  let e6  : Prop := (t0 (e4) (e5))
  have v0 : ((show Prop from (t0 (e3) (e6)))) := p149 (e1) (e2) (a3)
  have v1 : (e3) := p592 (M := M) (fun w0 : M => (a1)) (fun w0 : M => (a2 w0)) 0
  have v2 : (e6) := b3 (e3) (e6) (v0) (v1)
  have v3 : (e4) := p528 (M := M) (a1) (fun w0 : M => (a2 w0)) (a3) ((fun w0 : M => h0 w0))
  have v4 : (e5) := b3 (e4) (e5) (v2) (v3)
  exact v4
-- Actual MMB 594 elabed
theorem p594 (a0 : Prop) (a2 : M) (a3 : M → Prop) (a4 : Prop) (h0 : (∀ z0 : M, (g602 (M := M) a0 a2 a3 a4 z0))) : (g697 (M := M) a0 a2 a3 a4 ) := by
  let e1  : Prop := (t16 (M := M) (a2) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a3 x0_0))))))
  let e2  : Prop := (t14 (M := M) (a2) (fun x0_1 : M => (a3 x0_1)))
  have v0 : ((show Prop from (t3 (e1) (e2)))) := p592 (M := M) (fun w0 : M => (a2)) (fun w0 : M => (a3 w0)) 0
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e2) (a4))))))) := p529 (M := M) (a0) (a2) (fun w1 : M => (a3 w1)) (a4) ((fun w1 : M => h0 w1))
  have v2 : ((show Prop from (t0 (a0) ((show Prop from (t3 (e1) (a4))))))) := p157 (a0) (e1) (e2) (a4) (v0) (v1)
  exact v2
-- Actual MMB 595 ssabed
theorem p598 (a1 : M → Prop)  : (∀ z0 : M, (g704 (M := M) a1 z0)) := by
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a1 x0_0))))))
  let e2 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t3 (e2 u0) (a1 u0))
  let e5 (u0 : M) : Prop := (t3 (e1 u0) (a1 u0))
  let e6 (u0 : M) : Prop := (t0 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (e3 u0) (e6 u0))
  have v0 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p149 (e1 z0) (e2 z0) (a1 z0)
  have v1 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p592 (M := M) (fun w0 : M => w0) (fun w0 : M => (a1 w0)) z0
  have v2 : (∀ z0 : M, (e6 z0)) := fun z0 : M => b3 (e3 z0) (e6 z0) (v0 z0) (v1 z0)
  have v3 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p533 (M := M) (fun w0 : M => (a1 w0)) z0
  have v4 : (∀ z0 : M, (e5 z0)) := fun z0 : M => b3 (e4 z0) (e5 z0) (v2 z0) (v3 z0)
  exact v4
-- Actual MMB 599 abid2
theorem p600 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (g674 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g675 (M := M) a0 a1 a2 a3 a4 )) : (g706 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a3))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a4))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (a0) (e6 u0))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t0 (e1 u0) (e5 u0))
  let e10 (u0 : M) : Prop := (t3 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a0) (e10 u0))
  let e19  : Prop := (t0 (a0) ((show Prop from (t3 ((show Prop from (t18 (M := M) (a1) (a3)))) ((show Prop from (t18 (M := M) (a2) (a4))))))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p188 (a0) (e0 z0) (e1 z0) (e4 z0) (e5 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e8 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0))))))))))) := p371 (M := M) (a0) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e19) := (show (e19) from v3)
  exact v4
-- Actual MMB 601 sseq
theorem p602 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g678 (M := M) a0 a1 a2 a3 )) : (g708 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a3) (a3))))))) := p562 (M := M) (a0) (a3)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t18 (M := M) (a1) (a3)))) ((show Prop from (t18 (M := M) (a2) (a3)))))))))) := p600 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 603 sseq1
theorem p603 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g709 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t3 ((show Prop from (t18 (M := M) (a0) (a2)))) ((show Prop from (t18 (M := M) (a1) (a2)))))))))) := p602 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 604 sseq2d
theorem p604 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g681 (M := M) a0 a1 a2 a3 )) : (g710 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a1) (a1))))))) := p562 (M := M) (a0) (a1)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t3 ((show Prop from (t18 (M := M) (a1) (a2)))) ((show Prop from (t18 (M := M) (a1) (a3)))))))))) := p600 (M := M) (a0) (a1) (a1) (a2) (a3) (v0) (h0)
  exact v1
-- Actual MMB 605 sseq2
theorem p605 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g711 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a1) (a2))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t3 ((show Prop from (t18 (M := M) (a0) (a1)))) ((show Prop from (t18 (M := M) (a0) (a2)))))))))) := p604 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 606 dfss
theorem p607 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (g713 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e6  : Prop := (t16 (M := M) (a2) (a1))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (e1 u0) (e5 u0))
  let e10  : Prop := (t0 (e2) (e6))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10))
  let e12 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  let e16  : Prop := (t0 ((show Prop from (t18 (M := M) (a0) (a1)))) (e10))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p572 (M := M) (a0) z0 (a2)
  have v1 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p572 (M := M) (a1) z0 (a2)
  have v2 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p188 (e0 z0) (e1 z0) (e2) (e5 z0) (e6) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0))))) (e10)))) := p440 (M := M) (a2) (fun w0 : M => (e9 w0)) (e10) ((fun w0 : M => v2 w0))
  have v4 : (e16) := (show (e16) from v3)
  exact v4
-- Actual MMB 608 sseld
theorem p608 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : Prop) (a3 : M) (h0 : (g714 (M := M) a0 a1 a2 a3 )) (h1 : (g715 (M := M) a0 a1 a2 a3 )) : (g716 (M := M) a0 a1 a2 a3 ) := by
  let e0  : Prop := (t18 (M := M) (a0) (a1))
  let e1  : Prop := (t16 (M := M) (a3) (a0))
  let e2  : Prop := (t16 (M := M) (a3) (a1))
  have v0 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e1) (e2))))))) := p607 (M := M) (a0) (a1) (a3)
  have v1 : ((show Prop from (t0 (a2) (e2)))) := p15 (a2) (e0) (e1) (e2) (v0) (h0) (h1)
  exact v1
-- Actual MMB 609 ssid
theorem p609 (a0 : (M → Prop))  : (g717 (M := M) a0 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t0 (e0 u0) (e0 u0))
  let e3  : Prop := (t18 (M := M) (a0) (a0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p8 (e0 z0)
  have v1 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e3) := (show (e3) from v1)
  exact v2
-- Actual MMB 610 sstr
theorem p610 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g718 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t18 (M := M) (a0) (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e3 (u0 : M) : Prop := (t0 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t0 (e0) (e3 u0))
  let e5  : Prop := (t18 (M := M) (a1) (a2))
  let e6  : Prop := (t2 (e0) (e5))
  let e7 (u0 : M) : Prop := (t0 (e6) (e3 u0))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e9 (u0 : M) : Prop := (t0 (e2 u0) (e8 u0))
  let e10 (u0 : M) : Prop := (t0 (e5) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (e6) (e9 u0))
  let e12 (u0 : M) : Prop := (t0 (e1 u0) (e8 u0))
  let e13 (u0 : M) : Prop := (t0 (e6) (e12 u0))
  let e16  : Prop := (t18 (M := M) (a0) (a2))
  let e17  : Prop := (t0 (e6) (e16))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p607 (M := M) (a0) (a1) z0
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p62 (e0) (e5) (e3 z0) (v0 z0)
  have v2 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p607 (M := M) (a1) (a2) z0
  have v3 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p63 (e0) (e5) (e9 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e13 z0)) := fun z0 : M => p16 (e6) (e1 z0) (e2 z0) (e8 z0) (v1 z0) (v3 z0)
  have v5 : ((show Prop from (t0 (e6) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e12 x0_0)))))))) := p338 (M := M) (e6) (fun w0 : M => (e12 w0)) ((fun w0 : M => v4 w0))
  have v6 : (e17) := (show (e17) from v5)
  have v7 : ((show Prop from (t0 (e0) ((show Prop from (t0 (e5) (e16))))))) := p84 (e0) (e5) (e16) (v6)
  exact v7
-- Actual MMB 611 eqss
theorem p611 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g719 (M := M) a0 a1 ) := by
  let e0  : Prop := (t18 (M := M) (a0) (a0))
  let e1  : Prop := (t17 (M := M) (a0) (a1))
  let e2  : Prop := (t18 (M := M) (a0) (a1))
  have v0 : (e0) := p609 (M := M) (a0)
  have v1 : ((show Prop from (t0 (e1) ((show Prop from (t3 (e0) (e2))))))) := p605 (M := M) (a0) (a0) (a1)
  have v2 : ((show Prop from (t0 (e1) (e2)))) := p121 (e1) (e0) (e2) (v0) (v1)
  exact v2
-- Actual MMB 612 eqssr
theorem p612 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g720 (M := M) a0 a1 ) := by
  let e0  : Prop := (t18 (M := M) (a0) (a0))
  let e1  : Prop := (t17 (M := M) (a0) (a1))
  let e2  : Prop := (t18 (M := M) (a1) (a0))
  have v0 : (e0) := p609 (M := M) (a0)
  have v1 : ((show Prop from (t0 (e1) ((show Prop from (t3 (e0) (e2))))))) := p603 (M := M) (a0) (a1) (a0)
  have v2 : ((show Prop from (t0 (e1) (e2)))) := p121 (e1) (e0) (e2) (v0) (v1)
  exact v2
-- Actual MMB 613 ssasym
theorem p613 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g721 (M := M) a0 a1 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (e1 u0) (e0 u0))
  let e4 (u0 : M) : Prop := (t2 (e2 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t0 (e3 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t0 (e2 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e8 (u0 : M) : Prop := (t0 (e3 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t0 (e2 u0) (e8 u0))
  let e19  : Prop := (t0 ((show Prop from (t18 (M := M) (a0) (a1)))) ((show Prop from (t0 ((show Prop from (t18 (M := M) (a1) (a0)))) ((show Prop from (t17 (M := M) (a0) (a1))))))))
  have v0 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p57 _ _
  have v1 : (∀ z0 : M, (e9 z0)) := (show (∀ z0 : M, (e9 z0)) from v0)
  have v2 : ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e2 x0_0))))) ((show Prop from (t0 ((show Prop from (t8 (M := M) (fun x0_0 : M => (e3 x0_0))))) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e7 x0_0))))))))))) := p370 (M := M) (fun w0 : M => (e2 w0)) (fun w0 : M => (e3 w0)) (fun w0 : M => (e7 w0)) ((fun w0 : M => v1 w0))
  have v3 : (e19) := (show (e19) from v2)
  exact v3
-- Actual MMB 614 ssasymd
theorem p616 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (g674 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g675 (M := M) a0 a1 a2 a3 a4 )) : (g725 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a3))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a4))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (a0) (e6 u0))
  let e8 (u0 : M) : Prop := (t2 (e0 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t2 (e1 u0) (e5 u0))
  let e10 (u0 : M) : Prop := (t3 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a0) (e10 u0))
  let e19  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t19 (M := M) (a1) (a3)))) ((show (M → Prop) from (t19 (M := M) (a2) (a4))))))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p196 (a0) (e0 z0) (e1 z0) (e4 z0) (e5 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e8 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0))))))))))) := p584 (M := M) (a0) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e19) := (show (e19) from v3)
  exact v4
-- Actual MMB 617 ineq
theorem p618 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g678 (M := M) a0 a1 a2 a3 )) : (g727 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a3) (a3))))))) := p562 (M := M) (a0) (a3)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t19 (M := M) (a1) (a3)))) ((show (M → Prop) from (t19 (M := M) (a2) (a3)))))))))) := p616 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 619 ineq1
theorem p619 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g728 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t19 (M := M) (a0) (a2)))) ((show (M → Prop) from (t19 (M := M) (a1) (a2)))))))))) := p618 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 620 ineq2d
theorem p622 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (g731 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e6  : Prop := (t16 (M := M) (a2) (a1))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t2 (e1 u0) (e5 u0))
  let e10  : Prop := (t2 (e2) (e6))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10))
  let e12 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  let e18  : Prop := (t3 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t19 (M := M) (a0) (a1))))))) (e10))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p572 (M := M) (a0) z0 (a2)
  have v1 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p572 (M := M) (a1) z0 (a2)
  have v2 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p196 (e0 z0) (e1 z0) (e2) (e5 z0) (e6) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t3 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0)))))))) (e10)))) := p593 (M := M) (a2) (fun w0 : M => (e9 w0)) (e10) ((fun w0 : M => v2 w0))
  have v4 : (e18) := (show (e18) from v3)
  exact v4
-- Actual MMB 623 incom
theorem p625 (a0 : (M → Prop)) (a1 : (M → Prop))  : (g734 (M := M) a0 a1 ) := by
  let e0  : (M → Prop) := (t19 (M := M) (a0) (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e4 (u0 : M) : Prop := (t2 (e2 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t3 (e1 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t0 (e4 u0) (e2 u0))
  let e7 (u0 : M) : Prop := (t0 (e1 u0) (e2 u0))
  let e9  : Prop := (t18 (M := M) (e0) (a0))
  have v0 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p622 (M := M) (a0) (a1) z0
  have v1 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p53 (e2 z0) (e3 z0)
  have v2 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p155 (e1 z0) (e4 z0) (e2 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e7 x0_0))))) := b325 (M := M) (fun w0 : M => (e7 w0)) ((fun w0 : M => v2 w0))
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 626 inss2
theorem p632 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (a4 : (M → Prop)) (h0 : (g674 (M := M) a0 a1 a2 a3 a4 )) (h1 : (g675 (M := M) a0 a1 a2 a3 a4 )) : (g741 (M := M) a0 a1 a2 a3 a4 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a2))
  let e2 (u0 : M) : Prop := (t3 (e0 u0) (e1 u0))
  let e3 (u0 : M) : Prop := (t0 (a0) (e2 u0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a3))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a4))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t0 (a0) (e6 u0))
  let e8 (u0 : M) : Prop := (t4 (e0 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t4 (e1 u0) (e5 u0))
  let e10 (u0 : M) : Prop := (t3 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a0) (e10 u0))
  let e19  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t20 (M := M) (a1) (a3)))) ((show (M → Prop) from (t20 (M := M) (a2) (a4))))))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a1) (a2) (h0)
  have v1 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p575 (M := M) (a0) z0 (a3) (a4) (h1)
  have v2 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p243 (a0) (e0 z0) (e1 z0) (e4 z0) (e5 z0) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e8 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0))))))))))) := p584 (M := M) (a0) (fun w1 : M => (e8 w1)) (fun w1 : M => (e9 w1)) ((fun w1 : M => v2 w1))
  have v4 : (e19) := (show (e19) from v3)
  exact v4
-- Actual MMB 633 uneq
theorem p634 (a0 : Prop) (a1 : (M → Prop)) (a2 : (M → Prop)) (a3 : (M → Prop)) (h0 : (g678 (M := M) a0 a1 a2 a3 )) : (g743 (M := M) a0 a1 a2 a3 ) := by
  have v0 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) (a3) (a3))))))) := p562 (M := M) (a0) (a3)
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t20 (M := M) (a1) (a3)))) ((show (M → Prop) from (t20 (M := M) (a2) (a3)))))))))) := p632 (M := M) (a0) (a1) (a2) (a3) (a3) (h0) (v0)
  exact v1
-- Actual MMB 635 uneq1
theorem p635 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : (M → Prop))  : (g744 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t17 (M := M) (a0) (a1))
  have v0 : ((show Prop from (t0 (e0) (e0)))) := p8 (e0)
  have v1 : ((show Prop from (t0 (e0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t20 (M := M) (a0) (a2)))) ((show (M → Prop) from (t20 (M := M) (a1) (a2)))))))))) := p634 (M := M) (e0) (a0) (a1) (a2) (v0)
  exact v1
-- Actual MMB 636 uneq2d
theorem p638 (a0 : (M → Prop)) (a1 : (M → Prop)) (a2 : M)  : (g747 (M := M) a0 a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2  : Prop := (t16 (M := M) (a2) (a0))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2))
  let e4 (u0 : M) : Prop := (t0 (e0 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t16 (M := M) u0 (a1))
  let e6  : Prop := (t16 (M := M) (a2) (a1))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9 (u0 : M) : Prop := (t4 (e1 u0) (e5 u0))
  let e10  : Prop := (t4 (e2) (e6))
  let e11 (u0 : M) : Prop := (t3 (e9 u0) (e10))
  let e12 (u0 : M) : Prop := (t0 (e0 u0) (e11 u0))
  let e18  : Prop := (t3 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t20 (M := M) (a0) (a1))))))) (e10))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p572 (M := M) (a0) z0 (a2)
  have v1 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p572 (M := M) (a1) z0 (a2)
  have v2 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p243 (e0 z0) (e1 z0) (e2) (e5 z0) (e6) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t3 ((show Prop from (t16 (M := M) (a2) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e9 x0_0)))))))) (e10)))) := p593 (M := M) (a2) (fun w0 : M => (e9 w0)) (e10) ((fun w0 : M => v2 w0))
  have v4 : (e18) := (show (e18) from v3)
  exact v4
-- Actual MMB 639 uncom
theorem p663 (a0 : M)  : (g773 (M := M) a0 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e1  : Prop := (t6)
  let e3 (u0 : M) : Prop := (t0 (e0 u0) ((show Prop from (t3 (e1) (e1)))))
  let e8  : Prop := (t16 (M := M) (a0) ((show (M → Prop) from (t22 (M := M)))))
  let e9  : Prop := (t3 (e8) (e1))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p116 (e0 z0) (e1)
  have v1 : ((show Prop from (t3 ((show Prop from (t16 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e1)))))))) (e1)))) := p593 (M := M) (a0) (fun w0 : M => (e1)) (e1) ((fun w0 : M => v0 w0))
  have v2 : (e9) := (show (e9) from v1)
  have v3 : (e1) := b317
  have v4 : (e8) := p118 (e1) (e8) (v2) (v3)
  exact v4
-- Actual MMB 664 inv1
theorem p664 (a0 : (M → Prop))  : (g774 (M := M) a0 ) := by
  let e0  : (M → Prop) := (t22 (M := M))
  let e1  : (M → Prop) := (t19 (M := M) (e0) (a0))
  let e2 (u0 : M) : Prop := (t16 (M := M) u0 (e1))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e5 (u0 : M) : Prop := (t2 (e3 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t3 (e2 u0) (e5 u0))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e4 u0))
  let e8 (u0 : M) : Prop := (t3 (e2 u0) (e4 u0))
  let e9 (u0 : M) : Prop := (t0 (e7 u0) (e8 u0))
  let e10 (u0 : M) : Prop := (t0 (e6 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (e3 u0) (e7 u0))
  have v0 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p149 (e2 z0) (e5 z0) (e4 z0)
  have v1 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p622 (M := M) (e0) (a0) z0
  have v2 : (∀ z0 : M, (e9 z0)) := fun z0 : M => b3 (e6 z0) (e9 z0) (v0 z0) (v1 z0)
  have v3 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p181 (e3 z0) (e4 z0)
  have v4 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p663 (M := M) z0
  have v5 : (∀ z0 : M, (e7 z0)) := fun z0 : M => b3 (e3 z0) (e7 z0) (v3 z0) (v4 z0)
  have v6 : (∀ z0 : M, (e8 z0)) := fun z0 : M => b3 (e7 z0) (e8 z0) (v2 z0) (v5 z0)
  have v7 : ((show Prop from (t17 (M := M) (e1) (a0)))) := p586 (M := M) (e1) (a0) ((fun w2 : M => v6 w2))
  exact v7
-- Actual MMB 665 inv2
theorem p673 (a0 : (M → Prop))  : (g785 (M := M) a0 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0)))
  let e3  : Prop := (t23 (M := M) (fun x0_0 : M => (a0)))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (e0 z0)
  have v1 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e3) := (show (e3) from v1)
  exact v2
-- Actual MMB 674 nfnv
theorem p674 (a0 : M)  : (g786 (M := M) a0 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0)))
  let e3  : Prop := (t24 (M := M) (fun x0_0 : M => (a0)))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (e0 z0)
  have v1 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => v0 w0))
  have v2 : (e3) := (show (e3) from v1)
  exact v2
-- Actual MMB 675 nfsri
theorem p675 (a2 : M → (M → Prop)) (h0 : (∀ z0 : M, (g787 (M := M) a2 z0))) : (g788 (M := M) a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (a2 u0))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 x0_0 u0)))
  let e3  : Prop := (t23 (M := M) (fun x0_0 : M => (a2 x0_0)))
  have v0 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 676 nfnri
theorem p676 (a2 : M → M) (h0 : (∀ z0 : M, (g789 (M := M) a2 z0))) : (g790 (M := M) a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 (a2 u0))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 x0_0 u0)))
  let e3  : Prop := (t24 (M := M) (fun x0_0 : M => (a2 x0_0)))
  have v0 : ((show Prop from (t8 (M := M) (fun x0_0 : M => (e1 x0_0))))) := b325 (M := M) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v1 : (e3) := (show (e3) from v0)
  exact v1
-- Actual MMB 677 nfel2
theorem p677 (a1 : M) (a2 : M → (M → Prop)) (h0 : (g791 (M := M) a1 a2 )) : (g792 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e2 (u0 : M) : Prop := (t16 (M := M) (a1) (a2 u0))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0) (e3 u0 u1))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e6  : Prop := (t11 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e7 (u0 : M) : Prop := (t3 (e5 u0) (e6))
  let e8 (u0 : M) : Prop := (t0 (e0 u0) (e7 u0))
  let e9  : Prop := (t8 (M := M) (fun x0_0 : M => (e5 x0_0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (a2 z1) z0 (a1)
  have v1 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p404 (M := M) (e0 z0) (fun w1 : M => (e1 z0 w1)) (fun w1 : M => (e2 w1)) ((fun w1 : M => v0 z0 w1))
  have v2 : ((show Prop from (t0 (e9) (e6)))) := p440 (M := M) (a1) (fun w0 : M => (e5 w0)) (e6) ((fun w0 : M => v1 w0))
  have v3 : (e9) := (show (e9) from h0)
  have v4 : (e6) := b3 (e9) (e6) (v2) (v3)
  exact v4
-- Actual MMB 678 nfsx
theorem p679 (a1 : M → M) (a2 : M → M) (h0 : (g796 (M := M) a1 a2 )) (h1 : (g797 (M := M) a1 a2 )) : (g798 (M := M) a1 a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0 u1) (e1 u0 u1))
  let e3 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e4 (u0 : M) : Prop := (t10 (M := M) (a1 u0) (a2 u0))
  let e5 (u0 : M) : Prop := (t3 (e3 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e3 u0))
  let e7 (u0 : M) : Prop := (t0 (e5 u0) (e6 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e4 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e8 u0 u1))
  let e10 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e11  : Prop := (t8 (M := M) (fun x0_0 : M => (e10 x0_0)))
  let e12 (u0 : M) : Prop := (t0 (e11) (e10 u0))
  let e13 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e14  : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15 (u0 : M) : Prop := (t0 (e14) (e13 u0))
  let e16 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  have v0 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p142 (e3 z0) (e4 z0)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p346 (M := M) z0 (a1 z1) (a2 z1)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p543 (M := M) (a1 z0) (fun w0 : M => (e1 w0 z0)) (e4 z0) ((fun w0 : M => v1 w0 z0))
  have v3 : (∀ z0 : M, (e6 z0)) := fun z0 : M => b3 (e5 z0) (e6 z0) (v0 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e10 w0)) z0
  have v5 : (e11) := (show (e11) from h0)
  have v6 : (∀ z0 : M, (e10 z0)) := fun z0 : M => b3 (e11) (e10 z0) (v4 z0) (v5)
  have v7 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e13 w0)) z0
  have v8 : (e14) := (show (e14) from h1)
  have v9 : (∀ z0 : M, (e13 z0)) := fun z0 : M => b3 (e14) (e13 z0) (v7 z0) (v8)
  have v10 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p413 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e1 z0 w0)) (v6 z0) (v9 z0)
  have v11 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3 x0_0))))) := p417 (M := M) (fun w0 : M => (fun w1 : M => (e2 w1 w0))) ((fun w1 : M => v10 w1))
  have v12 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e4 x0_0))))) := p409 (M := M) (fun w0 : M => (e4 w0)) (fun w0 : M => (e3 w0)) ((fun w0 : M => v3 w0)) (v11)
  exact v12
-- Actual MMB 680 nfeq2
theorem p680 (a0 : M) (a2 : M → M) (h0 : (g799 (M := M) a0 a2 )) : (g800 (M := M) a0 a2 ) := by
  let e1 (u0 : M) : Prop := (t10 (M := M) (a0) (a2 u0))
  have v0 : ((show Prop from (t24 (M := M) (fun x0_0 : M => (a0))))) := p674 (M := M) (a0)
  have v1 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e1 x0_0))))) := p679 (M := M) (fun w0 : M => (a0)) (fun w0 : M => (a2 w0)) (v0) (h0)
  exact v1
-- Actual MMB 681 nfsb1h
theorem p681 (a1 : M → M) (a2 : M → Prop) (h0 : (g801 (M := M) a1 a2 )) : (g802 (M := M) a1 a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (e2 u0 u1) (a2 u1))
  let e4 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0)))
  let e6 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e4 u0))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e8 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0 u0)))
  let e10 (u0 : M) : Prop := (t14 (M := M) (a1 u0) (fun x0_1 : M => (a2 x0_1)))
  let e11  : Prop := (t11 (M := M) (fun x0_0 : M => (e10 x0_0)))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p680 (M := M) z0 (fun w1 : M => (a1 w1)) (h0)
  have v1 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p418 (M := M) (fun w0 : M => (e3 z0 w0))
  have v2 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e4 z0)) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e8 x0_0))))) := p410 (M := M) (fun w0 : M => (fun w1 : M => (e6 w1 w0))) ((fun w1 : M => v2 w1))
  have v4 : (e11) := (show (e11) from v3)
  exact v4
-- Actual MMB 682 nfsbh
theorem p682 (a2 : M → M → M) (a3 : M → M → Prop) (h0 : (∀ z0 : M, (g803 (M := M) a2 a3 z0))) (h1 : (∀ z0 : M, (g804 (M := M) a2 a3 z0))) : (∀ z0 : M, (g805 (M := M) a2 a3 z0)) := by
  let e0 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u0 (a2 u1 u2))
  let e1 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0 u1)))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 u1)))
  let e4 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e2 u0 u2) (a3 u1 u2))
  let e5 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0 x0_0 u1)))
  let e6 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 u0 u1 x0_0)))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0 x0_0)))
  let e8 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e0 u0 u1 u2) (e6 u0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e8 u0 x0_0 u1)))
  let e10 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e8 x0_0 u0 u1)))
  let e11 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e10 x0_0 u0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u0 u1) (fun x0_1 : M => (a3 u0 x0_1)))
  let e13 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e12 x0_0 u0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e1 z0 z1))) := fun z0 : M => fun z1 : M => p680 (M := M) z0 (fun w1 : M => (a2 w1 z1)) (h0 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => p405 (M := M) (e2 z0 z1)
  have v2 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e2 z0 z1)) (fun w0 : M => (a3 w0 z1)) (v1 z0 z1) (h1 z1)
  have v3 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p410 (M := M) (fun w0 : M => (fun w1 : M => (e4 z0 w0 w1))) ((fun w1 : M => v2 z0 w1))
  have v4 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p412 (M := M) (fun w0 : M => (e0 z0 w0 z1)) (fun w0 : M => (e6 z0 w0)) (v0 z0 z1) (v3 z0)
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p410 (M := M) (fun w0 : M => (fun w1 : M => (e8 w1 w0 z0))) ((fun w1 : M => v4 w1 z0))
  have v6 : (∀ z0 : M, (e13 z0)) := (show (∀ z0 : M, (e13 z0)) from v5)
  exact v6
-- Actual MMB 683 nfel
theorem p683 (a1 : M → M) (a2 : M → (M → Prop)) (h0 : (g806 (M := M) a1 a2 )) (h1 : (g807 (M := M) a1 a2 )) : (g808 (M := M) a1 a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0 u1) (e1 u0 u1))
  let e3 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e2 x0_0 u0)))
  let e4 (u0 : M) : Prop := (t16 (M := M) (a1 u0) (a2 u0))
  let e5 (u0 : M) : Prop := (t3 (e3 u0) (e4 u0))
  let e6 (u0 : M) : Prop := (t3 (e4 u0) (e3 u0))
  let e7 (u0 : M) : Prop := (t0 (e5 u0) (e6 u0))
  let e8 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e4 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e0 u0 u1) (e8 u0 u1))
  let e10 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e11  : Prop := (t8 (M := M) (fun x0_0 : M => (e10 x0_0)))
  let e12 (u0 : M) : Prop := (t0 (e11) (e10 u0))
  let e13 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  let e14  : Prop := (t8 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e15 (u0 : M) : Prop := (t0 (e14) (e13 u0))
  let e16 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  have v0 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p142 (e3 z0) (e4 z0)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (a2 z1) z0 (a1 z1)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p543 (M := M) (a1 z0) (fun w0 : M => (e1 w0 z0)) (e4 z0) ((fun w0 : M => v1 w0 z0))
  have v3 : (∀ z0 : M, (e6 z0)) := fun z0 : M => b3 (e5 z0) (e6 z0) (v0 z0) (v2 z0)
  have v4 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e10 w0)) z0
  have v5 : (e11) := (show (e11) from h0)
  have v6 : (∀ z0 : M, (e10 z0)) := fun z0 : M => b3 (e11) (e10 z0) (v4 z0) (v5)
  have v7 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p392 (M := M) (fun w0 : M => (e13 w0)) z0
  have v8 : (e14) := (show (e14) from h1)
  have v9 : (∀ z0 : M, (e13 z0)) := fun z0 : M => b3 (e14) (e13 z0) (v7 z0) (v8)
  have v10 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p413 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e1 z0 w0)) (v6 z0) (v9 z0)
  have v11 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e3 x0_0))))) := p417 (M := M) (fun w0 : M => (fun w1 : M => (e2 w1 w0))) ((fun w1 : M => v10 w1))
  have v12 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e4 x0_0))))) := p409 (M := M) (fun w0 : M => (e4 w0)) (fun w0 : M => (e3 w0)) ((fun w0 : M => v3 w0)) (v11)
  exact v12
-- Actual MMB 684 nfab1
theorem p684 (a1 : M → Prop)  : (g809 (M := M) a1 ) := by
  let e0  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0)))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0)))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a1 w1))
  have v1 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a1 w0))
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p409 (M := M) (fun w0 : M => (e1 z0)) (fun w0 : M => (e2 z0)) ((fun w0 : M => v0 z0)) (v1 z0)
  have v3 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e0))))) := p675 (M := M) (fun w0 : M => (e0)) ((fun w1 : M => v2 w1))
  exact v3
-- Actual MMB 685 nfab
theorem p685 (a2 : M → M → Prop) (h0 : (∀ z0 : M, (g431 (M := M) a2 z0))) : (g810 (M := M) a2 ) := by
  let e0 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 u0 x0_0)))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e0 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 u1 x0_1)))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u0 u1))
  let e4 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => b552 (M := M) z0 (fun w1 : M => (a2 z1 w1))
  have v1 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p519 (M := M) (fun w1 : M => z0) (fun w0 : M => (fun w1 : M => (a2 w0 w1))) ((fun w1 : M => h0 w1)) 0
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p409 (M := M) (fun w0 : M => (e1 z0 w0)) (fun w0 : M => (e2 z0 w0)) ((fun w0 : M => v0 z0 w0)) (v1 z0)
  have v3 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e0 x0_0))))) := p675 (M := M) (fun w0 : M => (e0 w0)) ((fun w1 : M => v2 w1))
  exact v3
-- Actual MMB 686 nfeqs
theorem p686 (a1 : M → (M → Prop)) (a2 : M → (M → Prop)) (h0 : (g795 (M := M) a1 a2 )) (h1 : (g794 (M := M) a1 a2 )) : (g811 (M := M) a1 a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a1 u1))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e3 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e2 u0 u1))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e6 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e4 x0_0 u0)))
  let e8 (u0 : M) : Prop := (t17 (M := M) (a1 u0) (a2 u0))
  let e9  : Prop := (t11 (M := M) (fun x0_0 : M => (e8 x0_0)))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (a1 w0)) (h0)
  have v1 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (a2 w0)) (h1)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p415 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e2 z0 w0)) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t11 (M := M) (fun x0_0 : M => (e6 x0_0))))) := p410 (M := M) (fun w0 : M => (fun w1 : M => (e4 w1 w0))) ((fun w1 : M => v2 w1))
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 687 nfnx
theorem p687 (a1 : M → M) (a2 : M → M) (h0 : (∀ z0 : M, (g812 (M := M) a1 a2 z0))) (h1 : (g797 (M := M) a1 a2 )) : (g796 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) (a1 u0) (a2 u0))
  let e1 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a1 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (a2 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e2 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e3 u0 u1))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e6 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p347 (M := M) z0 (a1 z1) (a2 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => b3 (e0 z1) (e3 z0 z1) (v0 z0 z1) (h0 z1)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p680 (M := M) z0 (fun w1 : M => (a2 w1)) (h1)
  have v3 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p409 (M := M) (fun w0 : M => (e1 z0 w0)) (fun w0 : M => (e2 z0 w0)) ((fun w0 : M => v1 z0 w0)) (v2 z0)
  have v4 : ((show Prop from (t24 (M := M) (fun x0_0 : M => (a1 x0_0))))) := p676 (M := M) (fun w0 : M => (a1 w0)) ((fun w1 : M => v3 w1))
  exact v4
-- Actual MMB 688 nfin
theorem p688 (a1 : M → (M → Prop)) (a2 : M → (M → Prop)) (h0 : (g795 (M := M) a1 a2 )) (h1 : (g794 (M := M) a1 a2 )) : (g813 (M := M) a1 a2 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a1 u1))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0 x0_0)))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e3 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0)))
  let e4 (u0 : M) (u1 : M) : Prop := (t2 (e0 u0 u1) (e2 u0 u1))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0 x0_0)))
  let e6 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e4 x0_0 u0)))
  let e8 (u0 : M) : (M → Prop) := (t19 (M := M) (a1 u0) (a2 u0))
  let e9  : Prop := (t23 (M := M) (fun x0_0 : M => (e8 x0_0)))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (a1 w0)) (h0)
  have v1 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (a2 w0)) (h1)
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p413 (M := M) (fun w0 : M => (e0 z0 w0)) (fun w0 : M => (e2 z0 w0)) (v0 z0) (v1 z0)
  have v3 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e6 x0_0))))) := p685 (M := M) (fun w0 : M => (fun w1 : M => (e4 w1 w0))) ((fun w1 : M => v2 w1))
  have v4 : (e9) := (show (e9) from v3)
  exact v4
-- Actual MMB 689 nfss
theorem p691 (a0 : (M → Prop)) (a1 : Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (g816 (M := M) a0 a1 a3 z0))) : (g817 (M := M) a0 a1 a3 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t3 (e0 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e3 u0)))
  let e5  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e7 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e8 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e7 u0)))
  let e9 (u0 : M) : Prop := (t3 (e3 u0) (e7 u0))
  let e10 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e9 u0)))
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e12 (u0 : M) (u1 : M) : Prop := (t3 (e0 u1) (e3 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e12 u0 u1))
  let e14 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e15 (u0 : M) : Prop := (t3 (e14 u0) (a3 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t3 (e14 u1) (e7 u0))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e16 u0 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t3 (a3 u1) (e7 u0))
  let e19 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e18 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t3 (e1 u1) (e9 u0))
  let e21 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e20 u0 u1))
  let e22  : Prop := (t8 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e25  : Prop := (t17 (M := M) (a0) (e5))
  let e26  : Prop := (t3 (e22) (e25))
  have v0 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p405 (M := M) (e1 z0)
  have v1 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p405 (M := M) (e3 z0)
  have v2 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e5))))) := p684 (M := M) (fun w0 : M => (a3 w0))
  have v3 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (e5)) (v2)
  have v4 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p415 (M := M) (fun w0 : M => (e3 z0)) (fun w0 : M => (e7 z0)) (v1 z0) (v3 z0)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v6 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p598 (M := M) (fun w0 : M => (a3 w0)) z0
  have v7 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (e5) z1 z0
  have v8 : (∀ z0 : M, (∀ z1 : M, (e19 z0 z1))) := fun z0 : M => fun z1 : M => p158 (e11 z0 z1) (a3 z1) (e14 z1) (e7 z0) (v6 z1) (v7 z0 z1)
  have v9 : (∀ z0 : M, (∀ z1 : M, (e21 z0 z1))) := fun z0 : M => fun z1 : M => p233 (e11 z0 z1) (e0 z1) (e3 z0) (a3 z1) (e7 z0) (v5 z0 z1) (v8 z0 z1)
  have v10 : ((show Prop from (t3 (e22) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0)))))))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (e1 w0))) (fun w0 : M => (fun w1 : M => (e9 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v4 w1)) ((fun w0 : M => (fun w1 : M => v9 w1 w0))) 0 0
  have v11 : (e26) := (show (e26) from v10)
  have v12 : ((show Prop from (t0 (a1) (e22)))) := p338 (M := M) (a1) (fun w0 : M => (e1 w0)) ((fun w0 : M => h0 w0))
  have v13 : ((show Prop from (t0 (a1) (e25)))) := p153 (a1) (e22) (e25) (v11) (v12)
  exact v13
-- Actual MMB 692 eqab2i
theorem p692 (a0 : (M → Prop)) (a2 : M → Prop) (h0 : (∀ z0 : M, (g818 (M := M) a0 a2 z0))) : (g819 (M := M) a0 a2 ) := by
  let e0  : Prop := (t6)
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e2 (u0 : M) : Prop := (t3 (e1 u0) (a2 u0))
  let e3 (u0 : M) : Prop := (t0 (e0) (e2 u0))
  let e5  : Prop := (t17 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (a2 x0_0))))))
  have v0 : (∀ z0 : M, (e3 z0)) := fun z0 : M => p4 (e0) (e2 z0) (h0 z0)
  have v1 : ((show Prop from (t0 (e0) (e5)))) := p691 (M := M) (a0) (e0) (fun w2 : M => (a2 w2)) ((fun w2 : M => v0 w2))
  have v2 : (e5) := p318 (e5) (v1)
  exact v2
-- Actual MMB 693 eqab1d
theorem p693 (a0 : (M → Prop)) (a1 : Prop) (a3 : M → Prop) (h0 : (∀ z0 : M, (g820 (M := M) a0 a1 a3 z0))) : (g821 (M := M) a0 a1 a3 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t3 (e0 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t0 (a1) (e1 u0))
  let e3  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a3 x0_0)))
  have v0 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p144 (a1) (a3 z0) (e0 z0) (h0 z0)
  have v1 : ((show Prop from (t0 (a1) ((show Prop from (t17 (M := M) (a0) (e3))))))) := p691 (M := M) (a0) (a1) (fun w2 : M => (a3 w2)) ((fun w2 : M => v0 w2))
  have v2 : ((show Prop from (t0 (a1) ((show Prop from (t17 (M := M) (e3) (a0))))))) := p563 (M := M) (a0) (e3) (a1) (v1)
  exact v2
-- Actual MMB 694 eqab1i
theorem p695 (a1 : M → Prop) (a2 : M → Prop)  : (g824 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : Prop := (t0 (a1 u0) (a2 u0))
  let e1 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e0 u0)))
  let e2  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a1 x0_0)))
  let e4 (u0 : M) : Prop := (t16 (M := M) u0 (e2))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e4 u0)))
  let e6  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e8 (u0 : M) : Prop := (t16 (M := M) u0 (e6))
  let e9 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e8 u0)))
  let e10 (u0 : M) : Prop := (t0 (e4 u0) (e8 u0))
  let e11 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e10 u0)))
  let e12 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a1 x0_1)))
  let e13 (u0 : M) : Prop := (t3 (e4 u0) (e12 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e15 (u0 : M) (u1 : M) : Prop := (t3 (a1 u1) (e12 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e15 u0 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t3 (a1 u1) (e4 u0))
  let e18 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e17 u0 u1))
  let e19 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e20 (u0 : M) : Prop := (t3 (e8 u0) (e19 u0))
  let e21 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e19 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e21 u0 u1))
  let e23 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e8 u0))
  let e24 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e23 u0 u1))
  let e25 (u0 : M) (u1 : M) : Prop := (t3 (e0 u1) (e10 u0))
  let e26 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e25 u0 u1))
  let e27  : Prop := (t8 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e31  : Prop := (t3 (e27) ((show Prop from (t18 (M := M) (e2) (e6)))))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p405 (M := M) (e0 z0)
  have v1 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e2))))) := p684 (M := M) (fun w0 : M => (a1 w0))
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (e2)) (v1)
  have v3 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e6))))) := p684 (M := M) (fun w0 : M => (a2 w0))
  have v4 : (∀ z0 : M, (e9 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (e6)) (v3)
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (e4 z0)) (fun w0 : M => (e8 z0)) (v2 z0) (v4 z0)
  have v6 : (∀ z0 : M, (e13 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a1 w1))
  have v7 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a1 w0)) z1
  have v8 : (∀ z0 : M, (∀ z1 : M, (e18 z0 z1))) := fun z0 : M => fun z1 : M => p160 (e14 z0 z1) (a1 z1) (e12 z0) (e4 z0) (v6 z0) (v7 z0 z1)
  have v9 : (∀ z0 : M, (e20 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a2 w1))
  have v10 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v11 : (∀ z0 : M, (∀ z1 : M, (e24 z0 z1))) := fun z0 : M => fun z1 : M => p160 (e14 z0 z1) (a2 z1) (e19 z0) (e8 z0) (v9 z0) (v10 z0 z1)
  have v12 : (∀ z0 : M, (∀ z1 : M, (e26 z0 z1))) := fun z0 : M => fun z1 : M => p188 (e14 z0 z1) (a1 z1) (e4 z0) (a2 z1) (e8 z0) (v8 z0 z1) (v11 z0 z1)
  have v13 : ((show Prop from (t3 (e27) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e10 x0_0)))))))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (e0 w0))) (fun w0 : M => (fun w1 : M => (e10 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v5 w1)) ((fun w0 : M => (fun w1 : M => v12 w1 w0))) 0 0
  have v14 : (e31) := (show (e31) from v13)
  exact v14
-- Actual MMB 696 ssabi
theorem p699 (a0 : (M → Prop)) (a2 : M → Prop)  : (g829 (M := M) a0 a2 ) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) : Prop := (t0 (e0 u0) (a2 u0))
  let e2 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0)))
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e3 u0)))
  let e5  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e7 (u0 : M) : Prop := (t16 (M := M) u0 (e5))
  let e8 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e7 u0)))
  let e9 (u0 : M) : Prop := (t0 (e3 u0) (e7 u0))
  let e10 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e9 u0)))
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e12 (u0 : M) (u1 : M) : Prop := (t3 (e0 u1) (e3 u0))
  let e13 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e12 u0 u1))
  let e14 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a2 x0_1)))
  let e15 (u0 : M) : Prop := (t3 (e7 u0) (e14 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e14 u0))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e16 u0 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t3 (a2 u1) (e7 u0))
  let e19 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e18 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t3 (e1 u1) (e9 u0))
  let e21 (u0 : M) (u1 : M) : Prop := (t0 (e11 u0 u1) (e20 u0 u1))
  let e22  : Prop := (t8 (M := M) (fun x0_0 : M => (e1 x0_0)))
  let e26  : Prop := (t3 (e22) ((show Prop from (t18 (M := M) (a0) (e5)))))
  have v0 : (∀ z0 : M, (e2 z0)) := fun z0 : M => p405 (M := M) (e1 z0)
  have v1 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p405 (M := M) (e3 z0)
  have v2 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e5))))) := p684 (M := M) (fun w0 : M => (a2 w0))
  have v3 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (e5)) (v2)
  have v4 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (e3 z0)) (fun w0 : M => (e7 z0)) (v1 z0) (v3 z0)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e13 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v6 : (∀ z0 : M, (e15 z0)) := fun z0 : M => b552 (M := M) z0 (fun w1 : M => (a2 w1))
  have v7 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a2 w0)) z1
  have v8 : (∀ z0 : M, (∀ z1 : M, (e19 z0 z1))) := fun z0 : M => fun z1 : M => p160 (e11 z0 z1) (a2 z1) (e14 z0) (e7 z0) (v6 z0) (v7 z0 z1)
  have v9 : (∀ z0 : M, (∀ z1 : M, (e21 z0 z1))) := fun z0 : M => fun z1 : M => p188 (e11 z0 z1) (e0 z1) (e3 z0) (a2 z1) (e7 z0) (v5 z0 z1) (v8 z0 z1)
  have v10 : ((show Prop from (t3 (e22) ((show Prop from (t8 (M := M) (fun x0_0 : M => (e9 x0_0)))))))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (e1 w0))) (fun w0 : M => (fun w1 : M => (e9 w1))) ((fun w0 : M => v0 w0)) ((fun w1 : M => v4 w1)) ((fun w0 : M => (fun w1 : M => v9 w1 w0))) 0 0
  have v11 : (e26) := (show (e26) from v10)
  exact v11
-- Actual MMB 700 elabed1
theorem p703 (a1 : M → M) (a2 : M) (a3 : M → (M → Prop))  : (∀ z0 : M, (g835 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : (M → Prop) := (t25 (M := M) (a1 u0) (fun x0_1 : M => (a3 x0_1)))
  let e1 (u0 : M) : Prop := (t16 (M := M) (a2) (e0 u0))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a3 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a1 u1) (fun x0_1 : M => (e2 u0 x0_1)))
  let e4 (u0 : M) : Prop := (t14 (M := M) (a2) (fun x0_1 : M => (e3 x0_1 u0)))
  let e5 (u0 : M) : Prop := (t16 (M := M) (a2) (a3 u0))
  let e6 (u0 : M) : Prop := (t14 (M := M) (a1 u0) (fun x0_1 : M => (e5 x0_1)))
  let e7 (u0 : M) : Prop := (t3 (e1 u0) (e4 u0))
  let e8 (u0 : M) : Prop := (t3 (e4 u0) (e6 u0))
  let e9 (u0 : M) : Prop := (t3 (e1 u0) (e6 u0))
  let e10 (u0 : M) : Prop := (t0 (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (e7 u0) (e10 u0))
  let e12 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e3 x0_0 u0)))
  let e13 (u0 : M) : Prop := (t16 (M := M) (a2) (e12 u0))
  let e14 (u0 : M) : Prop := (t3 (e13 u0) (e4 u0))
  let e15 (u0 : M) : Prop := (t10 (M := M) u0 (a2))
  let e16 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e5 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0) (e16 u0 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t3 (e3 u0 u1) (e6 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t0 (e15 u0) (e18 u0 u1))
  have v0 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p149 (e1 z0) (e4 z0) (e6 z0)
  have v1 : (∀ z0 : M, (e14 z0)) := fun z0 : M => b552 (M := M) (a2) (fun w1 : M => (e3 w1 z0))
  have v2 : (∀ z0 : M, (e7 z0)) := (show (∀ z0 : M, (e7 z0)) from v1)
  have v3 : (∀ z0 : M, (e10 z0)) := fun z0 : M => b3 (e7 z0) (e10 z0) (v0 z0) (v2 z0)
  have v4 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p572 (M := M) (a3 z1) z0 (a2)
  have v5 : (∀ z0 : M, (∀ z1 : M, (e19 z0 z1))) := fun z0 : M => fun z1 : M => p523 (M := M) (e15 z0) (fun w1 : M => (a1 w1)) (fun w1 : M => (e2 z0 w1)) (fun w1 : M => (e5 w1)) ((fun w1 : M => v4 z0 w1)) z1
  have v6 : (∀ z0 : M, (e8 z0)) := fun z0 : M => p528 (M := M) (a2) (fun w0 : M => (e3 w0 z0)) (e6 z0) ((fun w0 : M => v5 w0 z0))
  have v7 : (∀ z0 : M, (e9 z0)) := fun z0 : M => b3 (e8 z0) (e9 z0) (v3 z0) (v6 z0)
  exact v7
-- Actual MMB 704 sbsq
theorem p704 (a1 : M) (a2 : M → (M → Prop))  : (∀ z0 : M, (g836 (M := M) a1 a2 z0)) := by
  let e0  : (M → Prop) := (t25 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e3 (u0 : M) : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (e2 u0 x0_1)))
  let e4 (u0 : M) : Prop := (t3 (e1 u0) (e3 u0))
  let e5 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e6 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e3 u0))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (e5 u1) (e6 u0 u1))
  let e8 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e1 u0))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e5 u1) (e8 u0 u1))
  let e10 (u0 : M) : Prop := (t17 (M := M) (a2 u0) (e0))
  let e11 (u0 : M) : Prop := (t0 (e5 u0) (e10 u0))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p703 (M := M) (fun w0 : M => (a1)) z0 (fun w0 : M => (a2 w0)) 0
  have v1 : (∀ z0 : M, (∀ z1 : M, (e7 z0 z1))) := fun z0 : M => fun z1 : M => p516 (M := M) (a1) (fun w0 : M => (e2 z0 w0)) z1
  have v2 : (∀ z0 : M, (∀ z1 : M, (e9 z0 z1))) := fun z0 : M => fun z1 : M => p160 (e5 z1) (e2 z0 z1) (e3 z0) (e1 z0) (v0 z0) (v1 z0 z1)
  have v3 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p587 (M := M) (a2 z0) (e0) (e5 z0) ((fun w3 : M => v2 w3 z0))
  exact v3
-- Actual MMB 705 nfsbs1h
theorem p705 (a1 : M → M) (a2 : M → (M → Prop)) (h0 : (g806 (M := M) a1 a2 )) : (g837 (M := M) a1 a2 ) := by
  let e0 (u0 : M) : (M → Prop) := (t25 (M := M) (a1 u0) (fun x0_1 : M => (a2 x0_1)))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e0 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a1 u1) (fun x0_1 : M => (e2 u0 x0_1)))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e3 u0 u1))
  let e5 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e6 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p703 (M := M) (fun w0 : M => (a1 w0)) z0 (fun w0 : M => (a2 w0)) z1
  have v1 : (∀ z0 : M, (e5 z0)) := fun z0 : M => p681 (M := M) (fun w0 : M => (a1 w0)) (fun w0 : M => (e2 z0 w0)) (h0)
  have v2 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p409 (M := M) (fun w0 : M => (e1 z0 w0)) (fun w0 : M => (e3 z0 w0)) ((fun w0 : M => v0 z0 w0)) (v1 z0)
  have v3 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e0 x0_0))))) := p675 (M := M) (fun w0 : M => (e0 w0)) ((fun w1 : M => v2 w1))
  exact v3
-- Actual MMB 706 nfsbs1
theorem p706 (a1 : M) (a2 : M → (M → Prop))  : (g838 (M := M) a1 a2 ) := by
  have v0 : ((show Prop from (t24 (M := M) (fun x0_0 : M => (a1))))) := p674 (M := M) (a1)
  have v1 : ((show Prop from (t23 (M := M) (fun x0_0 : M => ((show (M → Prop) from (t25 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))))))) := p705 (M := M) (fun w0 : M => (a1)) (fun w0 : M => (a2 w0)) (v0)
  exact v1
-- Actual MMB 707 nfsbsh
theorem p707 (a2 : M → M) (a3 : M → M → (M → Prop)) (h0 : (g839 (M := M) a2 a3 )) (h1 : (∀ z0 : M, (g840 (M := M) a2 a3 z0))) : (g841 (M := M) a2 a3 ) := by
  let e0 (u0 : M) : (M → Prop) := (t25 (M := M) (a2 u0) (fun x0_1 : M => (a3 u0 x0_1)))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e0 u1))
  let e2 (u0 : M) (u1 : M) (u2 : M) : Prop := (t16 (M := M) u0 (a3 u1 u2))
  let e3 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (e2 u0 u1 x0_1)))
  let e4 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0 u1) (e3 u0 u1))
  let e5 (u0 : M) (u1 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e2 u0 x0_0 u1)))
  let e6 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e7 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e1 u0 x0_0)))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e4 z0 z1))) := fun z0 : M => fun z1 : M => p703 (M := M) (fun w0 : M => (a2 z1)) z0 (fun w0 : M => (a3 z1 w0)) 0
  have v1 : (∀ z0 : M, (∀ z1 : M, (e5 z0 z1))) := fun z0 : M => fun z1 : M => p677 (M := M) z0 (fun w0 : M => (a3 w0 z1)) (h1 z1)
  have v2 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p682 (M := M) (fun w0 : M => (fun w1 : M => (a2 w0))) (fun w0 : M => (fun w1 : M => (e2 z0 w0 w1))) ((fun w1 : M => h0)) ((fun w1 : M => v1 z0 w1)) 0
  have v3 : (∀ z0 : M, (e7 z0)) := fun z0 : M => p409 (M := M) (fun w0 : M => (e1 z0 w0)) (fun w0 : M => (e3 z0 w0)) ((fun w0 : M => v0 z0 w0)) (v2 z0)
  have v4 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e0 x0_0))))) := p675 (M := M) (fun w0 : M => (e0 w0)) ((fun w1 : M => v3 w1))
  exact v4
-- Actual MMB 708 nfsbs
theorem p708 (a2 : M) (a3 : M → M → (M → Prop)) (h0 : (∀ z0 : M, (g842 (M := M) a2 a3 z0))) : (g843 (M := M) a2 a3 ) := by
  let e1 (u0 : M) : (M → Prop) := (t25 (M := M) (a2) (fun x0_1 : M => (a3 u0 x0_1)))
  have v0 : ((show Prop from (t24 (M := M) (fun x0_0 : M => (a2))))) := p674 (M := M) (a2)
  have v1 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (e1 x0_0))))) := p707 (M := M) (fun w0 : M => (a2)) (fun w0 : M => (fun w1 : M => (a3 w0 w1))) (v0) ((fun w1 : M => h0 w1))
  exact v1
-- Actual MMB 709 sbseq1d
theorem p709 (a0 : Prop) (a2 : M) (a3 : M) (a4 : M → (M → Prop)) (h0 : (g844 (M := M) a0 a2 a3 a4 )) : (g845 (M := M) a0 a2 a3 a4 ) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a4 u1))
  let e1 (u0 : M) : Prop := (t14 (M := M) (a2) (fun x0_1 : M => (e0 u0 x0_1)))
  let e2 (u0 : M) : Prop := (t14 (M := M) (a3) (fun x0_1 : M => (e0 u0 x0_1)))
  let e3 (u0 : M) : Prop := (t3 (e1 u0) (e2 u0))
  let e4 (u0 : M) : Prop := (t0 (a0) (e3 u0))
  let e12  : Prop := (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t25 (M := M) (a2) (fun x0_1 : M => (a4 x0_1))))) ((show (M → Prop) from (t25 (M := M) (a3) (fun x0_1 : M => (a4 x0_1)))))))))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p521 (M := M) (fun w0 : M => (a0)) (fun w0 : M => (a2)) (fun w0 : M => (a3)) (fun w0 : M => (e0 z0 w0)) ((fun w0 : M => h0)) 0
  have v1 : ((show Prop from (t0 (a0) ((show Prop from (t17 (M := M) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e1 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e2 x0_0))))))))))) := p584 (M := M) (a0) (fun w1 : M => (e1 w1)) (fun w1 : M => (e2 w1)) ((fun w1 : M => v0 w1))
  have v2 : (e12) := (show (e12) from v1)
  exact v2
-- Actual MMB 710 sbseq2d
theorem p710 (a0 : Prop) (a2 : M → M) (a3 : M → (M → Prop)) (a4 : M → (M → Prop)) (h0 : (∀ z0 : M, (g846 (M := M) a0 a2 a3 a4 z0))) : (∀ z0 : M, (g847 (M := M) a0 a2 a3 a4 z0)) := by
  let e0 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a3 u1))
  let e1 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a4 u1))
  let e2 (u0 : M) (u1 : M) : Prop := (t3 (e0 u0 u1) (e1 u0 u1))
  let e3 (u0 : M) (u1 : M) : Prop := (t0 (a0) (e2 u0 u1))
  let e4 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (e0 u0 x0_1)))
  let e5 (u0 : M) (u1 : M) : Prop := (t14 (M := M) (a2 u1) (fun x0_1 : M => (e1 u0 x0_1)))
  let e6 (u0 : M) (u1 : M) : Prop := (t3 (e4 u0 u1) (e5 u0 u1))
  let e7 (u0 : M) (u1 : M) : Prop := (t0 (a0) (e6 u0 u1))
  let e8 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e4 x0_0 u0)))
  let e9 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e5 x0_0 u0)))
  let e10 (u0 : M) : Prop := (t17 (M := M) (e8 u0) (e9 u0))
  let e11 (u0 : M) : Prop := (t0 (a0) (e10 u0))
  let e12 (u0 : M) : (M → Prop) := (t25 (M := M) (a2 u0) (fun x0_1 : M => (a3 x0_1)))
  let e13 (u0 : M) : (M → Prop) := (t25 (M := M) (a2 u0) (fun x0_1 : M => (a4 x0_1)))
  let e14 (u0 : M) : Prop := (t17 (M := M) (e12 u0) (e13 u0))
  let e15 (u0 : M) : Prop := (t0 (a0) (e14 u0))
  have v0 : (∀ z0 : M, (∀ z1 : M, (e3 z0 z1))) := fun z0 : M => fun z1 : M => p575 (M := M) (a0) z0 (a3 z1) (a4 z1) (h0 z1)
  have v1 : (∀ z0 : M, (∀ z1 : M, (e7 z0 z1))) := fun z0 : M => fun z1 : M => p523 (M := M) (a0) (fun w1 : M => (a2 w1)) (fun w1 : M => (e0 z0 w1)) (fun w1 : M => (e1 z0 w1)) ((fun w1 : M => v0 z0 w1)) z1
  have v2 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p584 (M := M) (a0) (fun w1 : M => (e4 w1 z0)) (fun w1 : M => (e5 w1 z0)) ((fun w1 : M => v1 w1 z0))
  have v3 : (∀ z0 : M, (e15 z0)) := (show (∀ z0 : M, (e15 z0)) from v2)
  exact v3
-- Actual MMB 711 sbseqd
theorem p712 (a1 : M) (a2 : M → (M → Prop)) (a3 : M → (M → Prop)) (h0 : (g851 (M := M) a1 a2 a3 )) : (∀ z0 : M, (g852 (M := M) a1 a2 a3 z0)) := by
  let e0  : (M → Prop) := (t25 (M := M) (a1) (fun x0_1 : M => (a2 x0_1)))
  let e1 (u0 : M) : Prop := (t16 (M := M) u0 (e0))
  let e2 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a2 u1))
  let e3 (u0 : M) : Prop := (t14 (M := M) (a1) (fun x0_1 : M => (e2 u0 x0_1)))
  let e4 (u0 : M) : Prop := (t3 (e1 u0) (e3 u0))
  let e5 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (a3 u1))
  let e6 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e5 u0 x0_0)))
  let e7 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e8 (u0 : M) (u1 : M) : Prop := (t3 (e2 u0 u1) (e5 u0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t0 (e7 u1) (e8 u0 u1))
  let e10 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e9 u0 x0_0)))
  let e11 (u0 : M) (u1 : M) : Prop := (t3 (e3 u0) (e5 u0 u1))
  let e12 (u0 : M) (u1 : M) : Prop := (t0 (e10 u0) (e11 u0 u1))
  let e13 (u0 : M) : Prop := (t17 (M := M) (a2 u0) (a3 u0))
  let e14 (u0 : M) (u1 : M) : Prop := (t0 (e13 u1) (e8 u0 u1))
  let e15 (u0 : M) : Prop := (t0 (e7 u0) (e13 u0))
  let e16 (u0 : M) (u1 : M) : Prop := (t0 (e15 u1) (e9 u0 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t0 (e14 u0 u1) (e16 u0 u1))
  let e18  : Prop := (t8 (M := M) (fun x0_0 : M => (e15 x0_0)))
  let e19 (u0 : M) : Prop := (t0 (e18) (e10 u0))
  let e20 (u0 : M) (u1 : M) : Prop := (t0 (e18) (e11 u0 u1))
  let e21 (u0 : M) (u1 : M) : Prop := (t3 (e1 u0) (e5 u0 u1))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e18) (e21 u0 u1))
  let e23 (u0 : M) : Prop := (t17 (M := M) (e0) (a3 u0))
  let e24 (u0 : M) : Prop := (t0 (e18) (e23 u0))
  have v0 : (∀ z0 : M, (e4 z0)) := fun z0 : M => p703 (M := M) (fun w0 : M => (a1)) z0 (fun w0 : M => (a2 w0)) 0
  have v1 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p677 (M := M) z0 (fun w0 : M => (a3 w0)) (h0)
  have v2 : (∀ z0 : M, (∀ z1 : M, (e12 z0 z1))) := fun z0 : M => fun z1 : M => p525 (M := M) (a1) (fun w0 : M => (e2 z0 w0)) (fun w0 : M => (e5 z0 w0)) (v1 z0) z1
  have v3 : (∀ z0 : M, (∀ z1 : M, (e17 z0 z1))) := fun z0 : M => fun z1 : M => p19 (e7 z1) (e13 z1) (e8 z0 z1)
  have v4 : (∀ z0 : M, (∀ z1 : M, (e14 z0 z1))) := fun z0 : M => fun z1 : M => p573 (M := M) (a2 z1) (a3 z1) z0
  have v5 : (∀ z0 : M, (∀ z1 : M, (e16 z0 z1))) := fun z0 : M => fun z1 : M => b3 (e14 z0 z1) (e16 z0 z1) (v3 z0 z1) (v4 z0 z1)
  have v6 : (∀ z0 : M, (e19 z0)) := fun z0 : M => p337 (M := M) (fun w0 : M => (e15 w0)) (fun w0 : M => (e9 z0 w0)) ((fun w0 : M => v5 z0 w0))
  have v7 : (∀ z0 : M, (∀ z1 : M, (e20 z0 z1))) := fun z0 : M => fun z1 : M => p10 (e18) (e10 z0) (e11 z0 z1) (v2 z0 z1) (v6 z0)
  have v8 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := fun z0 : M => fun z1 : M => p157 (e18) (e1 z0) (e3 z0) (e5 z0 z1) (v0 z0) (v7 z0 z1)
  have v9 : (∀ z0 : M, (e24 z0)) := fun z0 : M => p587 (M := M) (e0) (a3 z0) (e18) ((fun w3 : M => v8 w3 z0))
  exact v9
-- Actual MMB 713 sbsco
theorem p714 (a1 : M) (a2 : M → (M → Prop)) (a3 : M → (M → Prop)) (h0 : (g851 (M := M) a1 a2 a3 )) (h1 : (∀ z0 : M, (g854 (M := M) a1 a2 a3 z0))) : (∀ z0 : M, (g855 (M := M) a1 a2 a3 z0)) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) : Prop := (t17 (M := M) (a2 u0) (a3 u0))
  let e2 (u0 : M) : Prop := (t0 (e0 u0) (e1 u0))
  let e3  : Prop := (t8 (M := M) (fun x0_0 : M => (e2 x0_0)))
  let e5 (u0 : M) : Prop := (t17 (M := M) ((show (M → Prop) from (t25 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3 u0))
  let e6 (u0 : M) : Prop := (t0 (e3) (e5 u0))
  have v0 : (∀ z0 : M, (e6 z0)) := fun z0 : M => p712 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3 w0)) (h0) z0
  have v1 : (e3) := b325 (M := M) (fun w0 : M => (e2 w0)) ((fun w0 : M => h1 w0))
  have v2 : (∀ z0 : M, (e5 z0)) := fun z0 : M => b3 (e3) (e5 z0) (v0 z0) (v1)
  exact v2
-- Actual MMB 715 sbset
theorem p716 (a1 : M) (a2 : M → (M → Prop)) (a3 : (M → Prop)) (h0 : (∀ z0 : M, (g857 (M := M) a1 a2 a3 z0))) : (g858 (M := M) a1 a2 a3 ) := by
  have v0 : ((show Prop from (t23 (M := M) (fun x0_0 : M => (a3))))) := p673 (M := M) (a3)
  have v1 : ((show Prop from (t17 (M := M) ((show (M → Prop) from (t25 (M := M) (a1) (fun x0_1 : M => (a2 x0_1))))) (a3)))) := p714 (M := M) (a1) (fun w0 : M => (a2 w0)) (fun w0 : M => (a3)) (v0) ((fun w0 : M => h0 w0)) 0
  exact v1
-- Actual MMB 717 sbsed
theorem p737   : (g885 (M := M)  ) := by
  let e0  : M := (t28 (M := M))
  let e4  : Prop := (t13 (M := M) ((show M from (t30 (M := M)))) (e0))
  have v0 : ((show Prop from (t13 (M := M) ((show M from (t29 (M := M) (e0)))) (e0)))) := b734 (M := M) (e0)
  have v1 : (e4) := (show (e4) from v0)
  exact v1
-- Actual MMB 738 d2ne0
theorem p738   : (g886 (M := M)  ) := by
  let e0  : M := (t30 (M := M))
  let e2  : M := (t28 (M := M))
  let e5  : Prop := (t13 (M := M) ((show M from (t31 (M := M)))) (e2))
  have v0 : ((show Prop from (t13 (M := M) ((show M from (t29 (M := M) (e0)))) (e2)))) := b734 (M := M) (e0)
  have v1 : (e5) := (show (e5) from v0)
  exact v1
-- Actual MMB 739 suceq
theorem p739 (a0 : M) (a1 : M)  : (g887 (M := M) a0 a1 ) := by
  let e2  : Prop := (t10 (M := M) ((show M from (t29 (M := M) (a0)))) ((show M from (t29 (M := M) (a1)))))
  let e3  : Prop := (t10 (M := M) (a0) (a1))
  let e4  : Prop := (t3 (e2) (e3))
  let e5  : Prop := (t0 (e3) (e2))
  have v0 : ((show Prop from (t0 (e4) (e5)))) := p108 (e2) (e3)
  have v1 : (e4) := b735 (M := M) (a0) (a1)
  have v2 : (e5) := b3 (e4) (e5) (v0) (v1)
  exact v2
-- Actual MMB 740 suceqd
theorem p740 (a0 : Prop) (a1 : M) (a2 : M) (h0 : (g364 (M := M) a0 a1 a2 )) : (g888 (M := M) a0 a1 a2 ) := by
  let e0  : Prop := (t10 (M := M) (a1) (a2))
  let e3  : Prop := (t10 (M := M) ((show M from (t29 (M := M) (a1)))) ((show M from (t29 (M := M) (a2)))))
  have v0 : ((show Prop from (t0 (e0) (e3)))) := p739 (M := M) (a1) (a2)
  have v1 : ((show Prop from (t0 (a0) (e3)))) := p10 (a0) (e0) (e3) (v0) (h0)
  exact v1
-- Actual MMB 741 ind
theorem p741 (e : Nat → M) (a2 : M → M) (a3 : M → Prop) (a4 : M → Prop) (a5 : M → Prop) (a6 : M → Prop) (a7 : M → Prop) (certificate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a3 (v 0))) (h0 : (∀ z0 : M, (∀ z1 : M, (g889 (M := M) a2 a3 a4 a5 a6 a7 z0 z1)))) (h1 : (∀ z0 : M, (∀ z1 : M, (g890 (M := M) a2 a3 a4 a5 a6 a7 z0 z1)))) (h2 : (∀ z0 : M, (∀ z1 : M, (g891 (M := M) a2 a3 a4 a5 a6 a7 z0 z1)))) (h3 : (∀ z0 : M, (∀ z1 : M, (g892 (M := M) a2 a3 a4 a5 a6 a7 z0 z1)))) (h4 : (∀ z0 : M, (g893 (M := M) a2 a3 a4 a5 a6 a7 z0))) (h5 : (∀ z0 : M, (g894 (M := M) a2 a3 a4 a5 a6 a7 z0))) : (∀ z0 : M, (g895 (M := M) a2 a3 a4 a5 a6 a7 z0)) := by
  let e0  : Prop := (t8 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e1 (u0 : M) : Prop := (t0 (e0) (a5 u0))
  let e2  : M := (t28 (M := M))
  let e3  : Prop := (t14 (M := M) (e2) (fun x0_1 : M => (a3 x0_1)))
  let e4 (u0 : M) : M := (t29 (M := M) u0)
  let e5 (u0 : M) : Prop := (t14 (M := M) (e4 u0) (fun x0_1 : M => (a3 x0_1)))
  let e6 (u0 : M) : Prop := (t0 (a3 u0) (e5 u0))
  let e7  : Prop := (t8 (M := M) (fun x0_0 : M => (e6 x0_0)))
  let e8  : Prop := (t0 (e7) (e0))
  let e10 (u0 : M) : Prop := (t3 (e3) (a4 u0))
  let e11 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e6 u0)))
  let e12 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (a6 u0)))
  let e13 (u0 : M) : M := (t29 (M := M) u0)
  let e14 (u0 : M) : Prop := (t14 (M := M) (e13 u0) (fun x0_1 : M => (a3 x0_1)))
  let e15 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e14 u0)))
  let e16 (u0 : M) : Prop := (t0 (a6 u0) (e14 u0))
  let e17 (u0 : M) : Prop := (t11 (M := M) (fun x0_0 : M => (e16 u0)))
  let e18 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e19 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e4 u0) (e13 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t0 (e18 u0 u1) (e19 u0 u1))
  let e21 (u0 : M) (u1 : M) : Prop := (t3 (e5 u0) (e14 u1))
  let e22 (u0 : M) (u1 : M) : Prop := (t0 (e18 u0 u1) (e21 u0 u1))
  let e23 (u0 : M) (u1 : M) : Prop := (t3 (e6 u0) (e16 u1))
  let e24 (u0 : M) (u1 : M) : Prop := (t0 (e18 u0 u1) (e23 u0 u1))
  let e25  : Prop := (t8 (M := M) (fun x0_0 : M => (e16 x0_0)))
  let e27 (u0 : M) : Prop := (t3 (e14 u0) (a7 u0))
  let e28 (u0 : M) : Prop := (t0 (a7 u0) (e14 u0))
  have v0 : (∀ z0 : M, (e1 z0)) := fun z0 : M => p440 (M := M) (a2 z0) (fun w0 : M => (a3 w0)) (a5 z0) ((fun w0 : M => h0 w0 z0))
  have v1 : ((show Prop from (t0 (e3) (e8)))) := b736 (M := M) (fun w0 : M => (a3 w0)) e certificate
  have v2 : (∀ z0 : M, (e10 z0)) := fun z0 : M => p528 (M := M) (e2) (fun w0 : M => (a3 w0)) (a4 z0) ((fun w0 : M => h1 w0 z0))
  have v3 : (e3) := p118 (a4 0) (e3) (v2 0) (h4 0)
  have v4 : (e8) := b3 (e3) (e8) (v1) (v3)
  have v5 : (∀ z0 : M, (e11 z0)) := fun z0 : M => p405 (M := M) (e6 z0)
  have v6 : (∀ z0 : M, (e12 z0)) := fun z0 : M => p405 (M := M) (a6 z0)
  have v7 : (∀ z0 : M, (e15 z0)) := fun z0 : M => p518 (M := M) (e13 z0) (fun w0 : M => (a3 w0))
  have v8 : (∀ z0 : M, (e17 z0)) := fun z0 : M => p412 (M := M) (fun w0 : M => (a6 z0)) (fun w0 : M => (e14 z0)) (v6 z0) (v7 z0)
  have v9 : (∀ z0 : M, (∀ z1 : M, (e20 z0 z1))) := fun z0 : M => fun z1 : M => p739 (M := M) z0 z1
  have v10 : (∀ z0 : M, (∀ z1 : M, (e22 z0 z1))) := fun z0 : M => fun z1 : M => p521 (M := M) (fun w0 : M => (e18 w0 z1)) (fun w0 : M => (e4 w0)) (fun w0 : M => (e13 z1)) (fun w0 : M => (a3 w0)) ((fun w0 : M => v9 w0 z1)) z0
  have v11 : (∀ z0 : M, (∀ z1 : M, (e24 z0 z1))) := fun z0 : M => fun z1 : M => p188 (e18 z0 z1) (a3 z0) (a6 z1) (e5 z0) (e14 z1) (h2 z0 z1) (v10 z0 z1)
  have v12 : ((show Prop from (t3 (e7) (e25)))) := p480 (M := M) (fun w0 : M => (fun w1 : M => (e6 w0))) (fun w0 : M => (fun w1 : M => (e16 w1))) ((fun w0 : M => v5 w0)) ((fun w1 : M => v8 w1)) ((fun w0 : M => (fun w1 : M => v11 w0 w1))) 0 0
  have v13 : (∀ z0 : M, (e27 z0)) := fun z0 : M => p528 (M := M) (e13 z0) (fun w0 : M => (a3 w0)) (a7 z0) ((fun w0 : M => h3 w0 z0))
  have v14 : (∀ z0 : M, (e28 z0)) := fun z0 : M => p109 (e14 z0) (a7 z0) (v13 z0)
  have v15 : (∀ z0 : M, (e16 z0)) := fun z0 : M => p11 (a6 z0) (a7 z0) (e14 z0) (h5 z0) (v14 z0)
  have v16 : (e25) := b325 (M := M) (fun w0 : M => (e16 w0)) ((fun w0 : M => v15 w0))
  have v17 : (e7) := p118 (e25) (e7) (v12) (v16)
  have v18 : (e0) := b3 (e7) (e0) (v4) (v17)
  have v19 : (∀ z0 : M, (a5 z0)) := fun z0 : M => b3 (e0) (a5 z0) (v0 z0) (v18)
  exact v19
end ZF209.MM0ModelReplay
end


