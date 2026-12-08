-- Prove2me | solution 3 for BKAR.Forest.OrderedGrowth.branchIntegral_eq_branchIntegralAux_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:43.519394+00:00
-- url     : https://prove2.me/submissions/680cb313-a93e-497c-86e7-b9ea3a4cd7d7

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
  | (try unfold h.branchIntegral; try unfold h.branchIntegralAux; first | rfl | simp_all | ring | omega | grind | aesop)
