-- Prove2me | solution 1 for ChachaPolyCt.minv_libcFreeOk_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:11:35.349639+00:00
-- url     : https://prove2.me/submissions/c1204ef9-c55f-40a1-8a56-ef44c59984f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_55.hex_f4.Thm_ChachaPolyCt_minv_libcFreeOk_nested
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
section
section
/-!
# q812: the `_v2` heap contracts from their stack-weakened (`_nested`) forms

The `_nested` contracts ask only `heapStackNeed - 256` stack bytes; `HeapCallPre` asks
`heapStackNeed`, so the `_v2` contracts follow by strengthening the precondition.
-/

open Arm64 ChachaPolyCt

namespace Q812Wk

/-- `CtCall` is antitone in its precondition. -/
theorem ctCall_pre_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre Pre' : P → State → Prop} {secIn : P → Arm64Ct.Secrets}
    {secOut : P → State → State → Arm64Ct.Secrets} {Post : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s, Pre' p s → Pre p s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre' secIn secOut Post := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h7
    obtain ⟨e2, d2, a2, r2, q2⟩ := h8
    exact hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 ⟨e1, d1, a1, r1, hm _ _ q1⟩ ⟨e2, d2, a2, r2, hm _ _ q2⟩ h9
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h5
    exact hnest p s h1 h2 h3 h4 ⟨e1, d1, a1, r1, hm _ _ q1⟩

theorem stackOk_weaken {lo : BitVec 64} {s : State} (h : StackOk lo heapStackNeed s) :
    StackOk lo (heapStackNeed - 256) s :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

theorem pre_weaken {env : HeapEnv} {p : HeapArgs} {s : State} (h : HeapCallPre MInv_v2 env p s) :
    MInv_v2 env p.L p.R p.b p.n p.t s ∧
      (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
      StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, stackOk_weaken h.2.2.2.2.1, h.2.2.2.2.2⟩

end Q812Wk

theorem ChachaPolyCt.minv_libcFreeOk_v2_dev :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv_v2 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  intro k hk env
  exact Q812Wk.ctCall_pre_mono (ChachaPolyCt.minv_libcFreeOk_nested k hk env)
    (fun _ _ h => ⟨Q812Wk.pre_weaken h.1, h.2⟩)

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv_v2 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  apply ChachaPolyCt.minv_libcFreeOk_v2_dev <;> assumption

end
