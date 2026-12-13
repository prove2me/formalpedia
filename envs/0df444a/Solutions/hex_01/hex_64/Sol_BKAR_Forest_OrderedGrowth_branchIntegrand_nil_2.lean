-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.branchIntegrand_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:18.940827+00:00
-- url     : https://prove2.me/submissions/84ed0034-9c34-4aae-aee9-9d0728563098

import Mathlib
import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (F : Forest V)
    (u : F.EdgeParam → ℝ) (ρ : (Edge V → ℝ) → ℝ) (ts : List ℝ) :
    (OrderedGrowth.nil F).branchIntegrand u ρ ts = ρ (F.standardInterp u) := by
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
  | (try unfold OrderedGrowth.nil; try unfold branchIntegrand; try unfold F.standardInterp; first | rfl | simp_all | ring | omega | grind | aesop)
