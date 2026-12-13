-- Prove2me | solution 2 for FD1D.FiniteLaw.toPMF_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:01.273356+00:00
-- url     : https://prove2.me/submissions/0ce19103-67a1-4c8d-bce4-13e6b98d0d3d

import Mathlib
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]
theorem solution (μ : FiniteLaw α) (x : α) :
    μ.toPMF x = ENNReal.ofReal (μ.mass x) := by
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
  | (try unfold toPMF; try unfold ENNReal.ofReal; try unfold mass; first | rfl | simp_all | ring | omega | grind | aesop)
