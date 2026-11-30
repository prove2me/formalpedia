-- Prove2me | solution 1 for AesGcmKdw256.casc4_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:46:45.281061+00:00
-- url     : https://prove2.me/submissions/73f36af8-7a1d-49d7-ac44-ca896574128b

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
import Theorems.hex_e9.hex_56.Thm_AesGcmKdw256_Casc4Seg_agree
import Theorems.hex_5a.hex_95.Thm_AesGcmKdw256_Casc4Seg_out_flags
import Theorems.hex_fe.hex_38.Thm_AesGcmKdw256_Casc4Seg_out_mem
import Theorems.hex_20.hex_7a.Thm_AesGcmKdw256_Casc4Seg_out_v1
import Theorems.hex_1e.hex_3f.Thm_AesGcmKdw256_Casc4Seg_out_v12
import Theorems.hex_ff.hex_7a.Thm_AesGcmKdw256_Casc4Seg_out_v16
import Theorems.hex_b6.hex_5b.Thm_AesGcmKdw256_Casc4Seg_out_v17
import Theorems.hex_3b.hex_0e.Thm_AesGcmKdw256_Casc4Seg_out_v18
import Theorems.hex_45.hex_1c.Thm_AesGcmKdw256_Casc4Seg_out_v19
import Theorems.hex_a2.hex_22.Thm_AesGcmKdw256_Casc4Seg_out_v20
import Theorems.hex_79.hex_d6.Thm_AesGcmKdw256_Casc4Seg_out_v21
import Theorems.hex_71.hex_c0.Thm_AesGcmKdw256_Casc4Seg_out_v22
import Theorems.hex_b5.hex_e2.Thm_AesGcmKdw256_Casc4Seg_out_v23
import Theorems.hex_23.hex_ae.Thm_AesGcmKdw256_Casc4Seg_out_v24
import Theorems.hex_41.hex_ff.Thm_AesGcmKdw256_Casc4Seg_out_v25
import Theorems.hex_3c.hex_84.Thm_AesGcmKdw256_Casc4Seg_out_v29
import Theorems.hex_0b.hex_8c.Thm_AesGcmKdw256_Casc4Seg_out_v30
import Theorems.hex_35.hex_02.Thm_AesGcmKdw256_Casc4Seg_out_v31
import Theorems.hex_ff.hex_e7.Thm_AesGcmKdw256_Casc4Seg_out_v5
import Theorems.hex_ff.hex_7b.Thm_AesGcmKdw256_Casc4Seg_out_v6
import Theorems.hex_88.hex_53.Thm_AesGcmKdw256_Casc4Seg_out_v7
import Theorems.hex_51.hex_a9.Thm_AesGcmKdw256_Casc4Seg_out_v9
import Theorems.hex_70.hex_d1.Thm_AesGcmKdw256_br_fb0
import Theorems.hex_f8.hex_e0.Thm_AesGcmKdw256_casc_cond
import Theorems.hex_34.hex_fe.Thm_AesGcmKdw256_casc_to_c
import Theorems.hex_17.hex_d3.Thm_AesGcmKdw256_casc_to_s
import Theorems.hex_d8.hex_84.Thm_AesGcmKdw256_goCasc4

section
-- module Solutions.AesGcmDebianKdec.K256.TRunC4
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

theorem casc4_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 4 s) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 5 k t ∨ CIn pl ex g m0 k 5 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc4 hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc4 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc4Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc4Seg.agree s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc4Seg.out_mem s
  have h9 := Casc4Seg.out_v9 s
  have h12 := Casc4Seg.out_v12 s
  have h16 := Casc4Seg.out_v16 s
  have h29 := Casc4Seg.out_v29 s
  have h1 := Casc4Seg.out_v1 s
  have h25 := Casc4Seg.out_v25 s
  have h23 := Casc4Seg.out_v23 s
  have h22 := Casc4Seg.out_v22 s
  have h20 := Casc4Seg.out_v20 s
  have h31 := Casc4Seg.out_v31 s
  have h30 := Casc4Seg.out_v30 s
  have h21 := Casc4Seg.out_v21 s
  have hs1 : (runI iCasc4 s).vregs.regs (BitVec.ofNat 5 5) = s.vregs.regs 1#5 := by
    show (runI iCasc4 s).vregs.regs 5#5 = _
    rw [Casc4Seg.out_v5, BitVec.or_self]
  have hsh : ∀ j, 4 + 2 ≤ j → j < 8 → (runI iCasc4 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl | rfl : j = 6 ∨ j = 7 := by
      omega
    · show (runI iCasc4 s).vregs.regs 6#5 = s.vregs.regs 5#5
      rw [Casc4Seg.out_v6, BitVec.or_self]
    · show (runI iCasc4 s).vregs.regs 7#5 = s.vregs.regs 6#5
      rw [Casc4Seg.out_v7, BitVec.or_self]
  have hz : (runI iCasc4 s).vregs.regs 17#5 = 0 ∧ (runI iCasc4 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc4 s).vregs.regs 19#5 = 0 := by
    rw [Casc4Seg.out_v17, Casc4Seg.out_v18, Casc4Seg.out_v19]; exact I.z (by decide)
  have h24 : (runI iCasc4 s).vregs.regs 24#5 = if 4 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc4Seg.out_v24, I.t24, if_pos (by decide), if_pos (by decide)]
  refine br_fb0 hP (runI iCasc4 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc4Seg.out_flags s) ?_
  have hcond := casc_cond I (by decide) 0x030#12 (by decide +kernel)
  generalize runI iCasc4 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 4 = k + 8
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

theorem solution : type_of% @AesGcmKdw256.casc4_step_oai := @AesGcmKdw256.casc4_step_oai
