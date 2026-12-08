-- Prove2me | solution 3 for QEC.Locality.WeightedConnectedSetMass.prefix_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:19.278509+00:00
-- url     : https://prove2.me/submissions/1ee4e3ca-b440-4dd4-83d5-5f9f3c3e777f

import Definitions.hex_90.hex_d4.Def_QEC_Locality_Graph_ConnectedSetCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_71.hex_27.Def_QEC_Locality_Graph_WeightedConnectedSetMass
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality QEC.Locality.WeightedConnectedSetMass
open Classical ConnectedSetCounting
open scoped BigOperators Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
theorem solution (b : ℝ) (l n : ℕ) :
    b*(∑ j ∈ Finset.range n, (1 : ℝ)^(l+j)) = b*n := by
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
