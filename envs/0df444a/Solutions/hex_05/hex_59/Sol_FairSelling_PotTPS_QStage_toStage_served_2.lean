-- Prove2me | solution 2 for FairSelling.PotTPS.QStage.toStage_served
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:50.971692+00:00
-- url     : https://prove2.me/submissions/facebd35-ec0d-4197-97d3-3184f669ea35

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_f8.hex_8f.Thm_FairSelling_ChargeTPS_CStage_toStage_served
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_served


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
variable {v p eps}
omit [Fintype G]
theorem solution (s : QStage G n) : (s.toStage).served = s.served := by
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
  | (try unfold s.toStage; try unfold served; try unfold s.served; first | rfl | ring | abel | norm_num | simp_all | grind)
