-- Prove2me | solution 1 for AesGcmKdw256.tstart_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:54:14.741798+00:00
-- url     : https://prove2.me/submissions/841b86a7-6079-4c9e-a20b-9176c6d0775d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
import Theorems.hex_4e.hex_3b.Thm_AesGcmFw_canRead_slice
import Theorems.hex_58.hex_2d.Thm_AesGcmKdw256_TStartSeg_agree
import Theorems.hex_a8.hex_88.Thm_AesGcmKdw256_TStartSeg_out_flags
import Theorems.hex_85.hex_e0.Thm_AesGcmKdw256_TStartSeg_out_mem
import Theorems.hex_d2.hex_18.Thm_AesGcmKdw256_TStartSeg_out_v1
import Theorems.hex_75.hex_e1.Thm_AesGcmKdw256_TStartSeg_out_v12
import Theorems.hex_a3.hex_a3.Thm_AesGcmKdw256_TStartSeg_out_v16
import Theorems.hex_67.hex_de.Thm_AesGcmKdw256_TStartSeg_out_v2
import Theorems.hex_4d.hex_0a.Thm_AesGcmKdw256_TStartSeg_out_v20
import Theorems.hex_15.hex_54.Thm_AesGcmKdw256_TStartSeg_out_v21
import Theorems.hex_85.hex_f3.Thm_AesGcmKdw256_TStartSeg_out_v22
import Theorems.hex_86.hex_8a.Thm_AesGcmKdw256_TStartSeg_out_v23
import Theorems.hex_c7.hex_a9.Thm_AesGcmKdw256_TStartSeg_out_v24
import Theorems.hex_2e.hex_4a.Thm_AesGcmKdw256_TStartSeg_out_v25
import Theorems.hex_e9.hex_83.Thm_AesGcmKdw256_TStartSeg_out_v29
import Theorems.hex_6a.hex_ca.Thm_AesGcmKdw256_TStartSeg_out_v3
import Theorems.hex_03.hex_e5.Thm_AesGcmKdw256_TStartSeg_out_v30
import Theorems.hex_8e.hex_85.Thm_AesGcmKdw256_TStartSeg_out_v31
import Theorems.hex_b3.hex_51.Thm_AesGcmKdw256_TStartSeg_out_v4
import Theorems.hex_d9.hex_96.Thm_AesGcmKdw256_TStartSeg_out_v5
import Theorems.hex_0f.hex_2f.Thm_AesGcmKdw256_TStartSeg_out_v6
import Theorems.hex_d6.hex_c9.Thm_AesGcmKdw256_TStartSeg_out_v7
import Theorems.hex_f5.hex_c9.Thm_AesGcmKdw256_TStartSeg_out_v9
import Theorems.hex_48.hex_b0.Thm_AesGcmKdw256_TStartSeg_out_x0
import Theorems.hex_f7.hex_be.Thm_AesGcmKdw256_TStartSeg_out_x5
import Theorems.hex_be.hex_ce.Thm_AesGcmKdw256_br_f2c
import Theorems.hex_b6.hex_63.Thm_AesGcmKdw256_ext8_self
import Theorems.hex_4a.hex_2c.Thm_AesGcmKdw256_goTStart
import Theorems.hex_5f.hex_5c.Thm_AesGcmKdw256_in_block
import Theorems.hex_30.hex_c5.Thm_AesGcmKdw256_ks_of_tail
import Theorems.hex_2c.hex_3b.Thm_AesGcmKdw256_out_of_ks
import Theorems.hex_34.hex_fc.Thm_AesGcmKdw256_sub_off
import Theorems.hex_66.hex_9a.Thm_AesGcmKdw256_tab_read
import Theorems.hex_8b.hex_2b.Thm_AesGcmKdw256_toInt_rem

section
-- module Solutions.AesGcmDebianKdec.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **`TStart`**: to stage 1 (eight blocks left) or to the cascade. -/
theorem tstart_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 1 k t ∨ CIn pl ex g m0 k 1 t) := by
  have hbd := L.bound
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans E.r3
  have e4 : s.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N) :=
    (I.xother _ (by decide) (by decide)).trans E.r4
  have trs : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]; exact tab_read L I.mem (by omega) o h1 h2
  have nest : ∀ o : Nat, (s.regs.regs 3#5 + BitVec.ofNat 64 o) + 16#64 =
      s.regs.regs 3#5 + BitVec.ofNat 64 (o + 16) := by
    intro o; rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine goTStart hP s _ I.run I.code I.pc I.al ?_ ?_ ?_
  · intro a len hl
    show s.mem.canRead (s.regs.regs 0#5 + _) len = true
    rw [I.x0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → (runI iTStart s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → decide (TStartSeg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h5
    rw [(TStartSeg.agree s).x, of_decide_eq_true (h r h0 h5)]
    simp only [T.A.den]
  have h5 : s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [e4, I.x0, sub_off _ _ _ (by omega)]; congr 1
    try omega
  refine br_f2c hP (runI iTStart s) _ hrun hCL hpc _ _ (TStartSeg.out_flags s) ?_
  -- facts on the state after the segment
  have v9 : leBytes 16 ((runI iTStart s).vregs.regs 9#5) = inB g k := by
    rw [TStartSeg.out_v9, I.x0]; exact in_block L I.mem k (Nat.le_refl _) hk1
  have v29 : (runI iTStart s).vregs.regs 29#5 = K14 g m0 := by
    rw [TStartSeg.out_v29, BitVec.or_self]; exact I.v28
  have v12 : leBytes 16 ((runI iTStart s).vregs.regs 12#5) = outB g k := by
    rw [TStartSeg.out_v12, BitVec.or_self, I.v28]
    have := ks_of_tail I 0 (by decide) (by omega)
    rw [Nat.add_zero] at this
    exact out_of_ks L this hk1 (by rw [← TStartSeg.out_v9]; exact v9)
  have v16 : (runI iTStart s).vregs.regs 16#5 = swap64 (g.acc k) := by
    rw [TStartSeg.out_v16, ext8_self, I.v19]
  have hv : ∀ j, 1 ≤ j → j < 8 → (runI iTStart s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 j) := by
    intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · exact TStartSeg.out_v1 s
    · exact TStartSeg.out_v2 s
    · exact TStartSeg.out_v3 s
    · exact TStartSeg.out_v4 s
    · exact TStartSeg.out_v5 s
    · exact TStartSeg.out_v6 s
    · exact TStartSeg.out_v7 s
  have t8 : (runI iTStart s).vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8) := by
    rw [TStartSeg.out_v25, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p8 L.tab.p8
  have t78 : (runI iTStart s).vregs.regs 24#5 = kara (pw g.H 8) ++ kara (pw g.H 7) := by
    rw [TStartSeg.out_v24, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      trs _ (by decide) (by decide)]; exact L.tab.k78
  have t7 : (runI iTStart s).vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7) := by
    rw [TStartSeg.out_v23, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p7 L.tab.p7
  have t6 : (runI iTStart s).vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6) := by
    rw [TStartSeg.out_v22, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p6 L.tab.p6
  have t56 : (runI iTStart s).vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5) := by
    rw [TStartSeg.out_v21, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      nest, trs _ (by decide) (by decide)]; exact L.tab.k56
  have t5 : (runI iTStart s).vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5) := by
    rw [TStartSeg.out_v20, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p5 L.tab.p5
  have x0 : (runI iTStart s).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [TStartSeg.out_x0, I.x0, show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat, show 16 * (k + 1) = 16 * k + 16 by omega]
  have x2 : (runI iTStart s).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k) := by
    rw [hx _ (by decide) (by decide)]; exact I.x2
  have xo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 →
      (runI iTStart s).regs.regs r = g.r0 r := fun r h0 h2 h5 => by
    rw [hx r h0 h5]; exact I.xother r h0 h2
  have mem : MemAt g m0 (runI iTStart s).mem k := by rw [TStartSeg.out_mem]; exact I.mem
  have hcond : (((0x070#12).zeroExtend 64 : BitVec 64).toInt <
      (s.regs.regs 4#5 - s.regs.regs 0#5).toInt) ↔ g.N = k + 8 := by
    rw [h5, toInt_rem _ (by omega), show ((0x070#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * 7)
      by decide +kernel, toInt_rem _ (by omega)]
    omega
  have v30 := TStartSeg.out_v30 s
  have v31 := TStartSeg.out_v31 s
  have x5 := TStartSeg.out_x5 s
  generalize runI iTStart s = s' at hrun hCL hsp hal v9 v29 v12 v16 hv t8 t78 t7 t6 t56 t5 x0 x2 xo mem v30 v31 x5 ⊢
  by_cases h8 : g.N = k + 8
  · rw [if_pos (hcond.mpr h8)]
    refine Reach.done (Or.inl ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hb := by omega, hkb := Nat.le_refl _, hk8 := hk2, x0 := x0, x2 := x2, xother := xo
        v9 := v9, v12 := v12, v16 := by rw [if_pos rfl]; exact v16, v29 := v29
        ks := fun j hj1 hj2 => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + 1 + (j - 1) = k + j by omega]
          exact ks_of_tail I j hj2 (by omega)
        a17 := fun h => absurd h (by decide), a19 := fun h => absurd h (by decide)
        a18 := fun h => absurd h (by decide)
        tab := ⟨fun _ => t8, fun _ => t78, fun _ => t7, fun _ => t6, fun _ => t56, fun _ => t5,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, h8]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }
  · rw [if_neg (fun h => h8 (hcond.mp h))]
    refine Reach.done (Or.inr ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hr := by omega, hk := hk1, x0 := x0, x2 := x2
        x5 := by
          show s'.regs.regs 5#5 = _
          rw [x5, h5]
        xother := xo, v9 := v9, v12 := v12, v16 := v16, v29 := v29
        ks1 := fun h => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 1)) _
          rw [hv 1 (Nat.le_refl _) (by decide)]
          exact ks_of_tail I 1 (by decide) h
        ks := fun j hj1 hj2 hjN => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + j + 1 - 1 = k + j by omega]
          exact ks_of_tail I j hj2 (by omega)
        z := fun h => absurd h (by decide)
        t8 := t8, t7 := t7, t6 := t6, t5 := t5, t56 := t56
        t24 := by rw [if_pos (by decide)]; exact t78
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, show k + 9 - 1 = k + 8 by omega]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.tstart_step_oai := @AesGcmKdw256.tstart_step_oai
