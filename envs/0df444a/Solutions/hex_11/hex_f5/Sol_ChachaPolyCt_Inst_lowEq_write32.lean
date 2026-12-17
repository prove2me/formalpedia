-- Prove2me | solution 1 for ChachaPolyCt.Inst.lowEq_write32
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:41.02748+00:00
-- url     : https://prove2.me/submissions/33a97b3d-3e98-40dd-aa0b-14fb8dd263d0

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_64.hex_49.Thm_Arm64Ct_perm_write8
import Theorems.hex_cc.hex_ae.Thm_Arm64Ct_read8_write8
import Theorems.hex_cd.hex_9a.Thm_Arm64Ct_isRw_write8

section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

theorem h_vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · unfold Mem.vmMeta Mem.write8
    simp only [if_neg e]

theorem lowEq_write8_dev {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂)
    (a : BitVec 64) (x : BitVec 8) (h1 : IsRw s₁.mem a) (h2 : IsRw s₂.mem a) :
    Arm64Ct.LowEq S { s₁ with mem := s₁.mem.write8 a x } { s₂ with mem := s₂.mem.write8 a x } := by
  obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, rest⟩ := h
  refine ⟨hr0, hv0, hh0, hf0, fun y => ?_, fun y => ?_, fun y hy => ?_, rest⟩
  · show (s₁.mem.write8 a x).perm y = (s₂.mem.write8 a x).perm y
    rw [Arm64Ct.perm_write8, Arm64Ct.perm_write8]; exact hp0 y
  · show (s₁.mem.write8 a x).vmMeta y = (s₂.mem.write8 a x).vmMeta y
    rw [h_vmMeta_write8 _ _ _ _ h1, h_vmMeta_write8 _ _ _ _ h2]; exact hm0 y
  · show (s₁.mem.write8 a x).read8 y = (s₂.mem.write8 a x).read8 y
    rw [Arm64Ct.read8_write8, Arm64Ct.read8_write8]
    split
    · rfl
    · exact hb0 y hy

theorem lowEq_write32_dev {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂)
    (a : BitVec 64) (x : BitVec 32) (h1 : Arm64Ct.RwN s₁.mem a 4) (h2 : Arm64Ct.RwN s₂.mem a 4) :
    Arm64Ct.LowEq S { s₁ with mem := s₁.mem.write32 a x } { s₂ with mem := s₂.mem.write32 a x } := by
  unfold Mem.write32
  simp only
  have g : ∀ {m : Memory} (h : Arm64Ct.RwN m a 4) (i : Nat) (hi : i < 4)
      (l : List (BitVec 64 × BitVec 8)),
      IsRw (l.foldl (fun m p => m.write8 p.1 p.2) m) (a + BitVec.ofNat 64 i) := by
    intro m h i hi l
    induction l generalizing m with
    | nil => exact h i hi
    | cons p l ih => exact ih (fun j hj => Arm64Ct.isRw_write8 _ _ _ _ (h j hj))
  have l0 := lowEq_write8_dev h (a + 0#64) (x.extractLsb' 0 8) (h1 0 (by omega)) (h2 0 (by omega))
  have l1 := lowEq_write8_dev l0 (a + 1#64) (x.extractLsb' 8 8)
    (g h1 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
    (g h2 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
  have l2 := lowEq_write8_dev l1 (a + 2#64) (x.extractLsb' 16 8)
    (g h1 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
    (g h2 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
  exact lowEq_write8_dev l2 (a + 3#64) (x.extractLsb' 24 8)
    (g h1 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8)])
    (g h2 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8)])

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂)
    (a : BitVec 64) (x : BitVec 32) (h1 : Arm64Ct.RwN s₁.mem a 4) (h2 : Arm64Ct.RwN s₂.mem a 4) :
    Arm64Ct.LowEq S { s₁ with mem := s₁.mem.write32 a x } { s₂ with mem := s₂.mem.write32 a x } := by
  apply ChachaPolyCt.Inst.lowEq_write32_dev <;> assumption

end
