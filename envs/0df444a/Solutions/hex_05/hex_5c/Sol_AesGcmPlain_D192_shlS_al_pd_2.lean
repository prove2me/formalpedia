-- Prove2me | solution 2 for AesGcmPlain.D192.shlS_al_pd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:31.371721+00:00
-- url     : https://prove2.me/submissions/6e76ac42-c5a0-4908-877e-a4461379a52e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
open AesGcmPlain
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain
attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
theorem solution (s : State) (pc : BitVec 64) : (shlS s pc).spAligned = s.spAligned := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold shlS; try unfold spAligned; try unfold s.spAligned; first | rfl | ring | abel | norm_num | simp_all | grind)
