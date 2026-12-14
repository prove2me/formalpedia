-- Prove2me | solution 2 for NRR.Config.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:39.302914+00:00
-- url     : https://prove2.me/submissions/08f5c988-03ff-4a34-b1f1-b449f70a5099

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config
theorem solution {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) :
    σ • s = relabel σ s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold relabel; first | rfl | simp_all | ring | omega | grind | aesop)
