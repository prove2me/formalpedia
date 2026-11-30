-- Prove2me | solution 1 for AesGcmKdw256.casc5_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:47:08.81413+00:00
-- url     : https://prove2.me/submissions/0915bca1-0268-453d-aff2-4090f8639e9b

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
import Theorems.hex_a1.hex_28.Thm_AesGcmKdw256_Casc5Seg_agree
import Theorems.hex_33.hex_07.Thm_AesGcmKdw256_Casc5Seg_out_flags
import Theorems.hex_23.hex_5d.Thm_AesGcmKdw256_Casc5Seg_out_mem
import Theorems.hex_15.hex_c9.Thm_AesGcmKdw256_Casc5Seg_out_v1
import Theorems.hex_b1.hex_ce.Thm_AesGcmKdw256_Casc5Seg_out_v12
import Theorems.hex_9d.hex_98.Thm_AesGcmKdw256_Casc5Seg_out_v16
import Theorems.hex_48.hex_5e.Thm_AesGcmKdw256_Casc5Seg_out_v17
import Theorems.hex_e8.hex_a5.Thm_AesGcmKdw256_Casc5Seg_out_v18
import Theorems.hex_60.hex_a7.Thm_AesGcmKdw256_Casc5Seg_out_v19
import Theorems.hex_df.hex_4c.Thm_AesGcmKdw256_Casc5Seg_out_v20
import Theorems.hex_b2.hex_cc.Thm_AesGcmKdw256_Casc5Seg_out_v21
import Theorems.hex_3a.hex_1b.Thm_AesGcmKdw256_Casc5Seg_out_v22
import Theorems.hex_14.hex_52.Thm_AesGcmKdw256_Casc5Seg_out_v23
import Theorems.hex_ad.hex_91.Thm_AesGcmKdw256_Casc5Seg_out_v24
import Theorems.hex_fa.hex_fd.Thm_AesGcmKdw256_Casc5Seg_out_v25
import Theorems.hex_2f.hex_83.Thm_AesGcmKdw256_Casc5Seg_out_v29
import Theorems.hex_90.hex_68.Thm_AesGcmKdw256_Casc5Seg_out_v30
import Theorems.hex_38.hex_3e.Thm_AesGcmKdw256_Casc5Seg_out_v31
import Theorems.hex_7e.hex_f1.Thm_AesGcmKdw256_Casc5Seg_out_v6
import Theorems.hex_95.hex_07.Thm_AesGcmKdw256_Casc5Seg_out_v7
import Theorems.hex_b0.hex_55.Thm_AesGcmKdw256_Casc5Seg_out_v9
import Theorems.hex_8a.hex_76.Thm_AesGcmKdw256_br_fc8
import Theorems.hex_f8.hex_e0.Thm_AesGcmKdw256_casc_cond
import Theorems.hex_34.hex_fe.Thm_AesGcmKdw256_casc_to_c
import Theorems.hex_17.hex_d3.Thm_AesGcmKdw256_casc_to_s
import Theorems.hex_f1.hex_22.Thm_AesGcmKdw256_goCasc5
import Theorems.hex_66.hex_9a.Thm_AesGcmKdw256_tab_read

section
-- module Solutions.AesGcmDebianKdec.K256.TRunC5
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

theorem casc5_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 5 s) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 6 k t ∨ CIn pl ex g m0 k 6 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc5 hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc5 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc5Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc5Seg.agree s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc5Seg.out_mem s
  have h9 := Casc5Seg.out_v9 s
  have h12 := Casc5Seg.out_v12 s
  have h16 := Casc5Seg.out_v16 s
  have h29 := Casc5Seg.out_v29 s
  have h1 := Casc5Seg.out_v1 s
  have h25 := Casc5Seg.out_v25 s
  have h23 := Casc5Seg.out_v23 s
  have h22 := Casc5Seg.out_v22 s
  have h20 := Casc5Seg.out_v20 s
  have h31 := Casc5Seg.out_v31 s
  have h30 := Casc5Seg.out_v30 s
  have h21 := Casc5Seg.out_v21 s
  have hs1 : (runI iCasc5 s).vregs.regs (BitVec.ofNat 5 6) = s.vregs.regs 1#5 := by
    show (runI iCasc5 s).vregs.regs 6#5 = _
    rw [Casc5Seg.out_v6, BitVec.or_self]
  have hsh : ∀ j, 5 + 2 ≤ j → j < 8 → (runI iCasc5 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl : j = 7 := by omega
    show (runI iCasc5 s).vregs.regs 7#5 = s.vregs.regs 6#5
    rw [Casc5Seg.out_v7, BitVec.or_self]
  have hz : (runI iCasc5 s).vregs.regs 17#5 = 0 ∧ (runI iCasc5 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc5 s).vregs.regs 19#5 = 0 := by
    rw [Casc5Seg.out_v17, Casc5Seg.out_v18, Casc5Seg.out_v19]; exact I.z (by decide)
  have h24 : (runI iCasc5 s).vregs.regs 24#5 = if 5 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc5Seg.out_v24, if_neg (by decide), e3,
      show (0x0000000000000060#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
      tab_read L I.mem (by omega) 96 (by decide) (by decide)]
    exact L.tab.k34
  refine br_fc8 hP (runI iCasc5 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc5Seg.out_flags s) ?_
  have hcond := casc_cond I (by decide) 0x020#12 (by decide +kernel)
  generalize runI iCasc5 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 5 = k + 8
  · rw [if_pos (hcond.mpr hN)]
    exact Reach.done (Or.inl (casc_to_s (by decide) (by decide) I rfl hrun hCL hal hsp hN hx hm h9 h12
      h16 h29 (fun _ => hs1) hsh hz h23 h22 h20 (fun _ => h21) (fun h => absurd h (by decide)) h24
      h30 h31))
  · rw [if_neg (fun h => hN (hcond.mp h))]
    exact Reach.done (Or.inr (casc_to_c (by decide) I rfl hrun hCL hal hsp
      (by have := I.hr; omega) hx hm h9 h12 h16 h29 h1 hs1 hsh hz h25 h23 h22 h20 h21 h24 h30 h31))

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.casc5_step_oai := @AesGcmKdw256.casc5_step_oai
