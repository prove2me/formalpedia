-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.branchIntegral_eq_branchIntegralAux_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:55:20.55949+00:00
-- url     : https://prove2.me/submissions/889af386-ca2c-4bc5-aed9-da5186c1124e

import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : OrderedGrowth F order G)
    (u : F.EdgeParam → ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    h.branchIntegral u ρ = h.branchIntegralAux 1 u ρ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
