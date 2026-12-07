-- Prove2me | solution 2 for QEC.Locality.WeightedConnectedSetMass.prefix_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:59.867227+00:00
-- url     : https://prove2.me/submissions/43e513f2-cad5-4f51-992b-119a3a96fc1a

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
