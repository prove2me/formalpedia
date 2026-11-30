-- Prove2me | solution 1 for Formalism.L2.Geo.one_le_weylDim
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:34.76851+00:00
-- url     : https://prove2.me/submissions/d52a2ea8-aade-43a7-a3b9-c482f1d953ac

import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
theorem _root_.solution {n : ℕ} (a : Fin n → ℤ) (ha : Antitone a) : 1 ≤ weylDim a  := by
  unfold Formalism.L2.Geo.weylDim
  refine Finset.one_le_prod fun i _ => Finset.one_le_prod fun k _ => ?_
  split_ifs with h
  · have h1 : a k ≤ a i := ha h.le
    have h2 : ((i : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast h
    have h3 : (a k : ℝ) ≤ (a i : ℝ) := by exact_mod_cast h1
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_rfl

