-- Prove2me | solution 1 for ChachaPolyCt.minv_mallocImplOk_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:11:35.447811+00:00
-- url     : https://prove2.me/submissions/d95b99a5-4f54-43bf-922c-abeb0daee5a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9c.hex_0e.Thm_ChachaPolyCt_minv_mallocImplZOk_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section
section
/-!
# q812: `__libc_malloc_impl` over `MInv_v2` from the `MInvZ_v2` contract

`minv_mallocImplZOk_v2` has the same contract with the stronger postcondition `MInvZ_v2` (`MInv_v2`'s
conjuncts in one pure state, and `ZeroFresh`); dropping `ZeroFresh` gives `MInv_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Z

/-- `CtCall` is monotone in its postcondition. -/
theorem ctCall_post_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre : P → State → Prop} {secIn : P → Arm64Ct.Secrets}
    {secOut : P → State → State → Arm64Ct.Secrets} {Post Post' : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s₀ s, Post p s₀ s → Post' p s₀ s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post' := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, hnest⟩
  obtain ⟨hr, hall⟩ := hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨hr, fun s₁' s₂' tr₁ tr₂ r1 r2 => ?_⟩
  obtain ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, p1⟩, ⟨k2, d2, p2⟩⟩ := hall s₁' s₂' tr₁ tr₂ r1 r2
  exact ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, hm _ _ _ p1⟩, ⟨k2, d2, hm _ _ _ p2⟩⟩

theorem minv_of_minvZ {env : HeapEnv} {L : Live} {R b n t : Nat} {p : BitVec 64} {req : Nat}
    {s : State} (h : MInvZ_v2 env L R b n t p req s) : MInv_v2 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Q812Z

theorem ChachaPolyCt.minv_mallocImplOk_v2_dev :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInv_v2 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s) := by
  intro k hk env
  exact Q812Z.ctCall_post_mono (ChachaPolyCt.minv_mallocImplZOk_v2 k hk env)
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, Q812Z.minv_of_minvZ h3⟩)

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInv_v2 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s) := by
  apply ChachaPolyCt.minv_mallocImplOk_v2_dev <;> assumption

end
