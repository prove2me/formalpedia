-- Prove2me | solution 2 for Formalism.L2.Geo.one_le_weylDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:11.401898+00:00
-- url     : https://prove2.me/submissions/af517aa7-0ece-4b25-8627-6050d2bc712a

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
import Theorems.hex_3e.hex_b2.Thm_Formalism_L2_Geo_one_le_prod_of_one_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.L2.Geo
theorem _root_.solution {n : ℕ} (a : Fin n → ℤ) (ha : Antitone a) : 1 ≤ weylDim a := by
  unfold weylDim
  refine one_le_prod_of_one_le _ _ fun i _ => ?_
  refine one_le_prod_of_one_le _ _ fun k _ => ?_
  split_ifs with h
  · have h1 : (a k : ℝ) ≤ a i := by exact_mod_cast ha h.le
    have h2 : (0 : ℝ) < ((k : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      have : (i : ℕ) < (k : ℕ) := h
      have : ((i : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [le_div_iff₀ h2]; linarith
  · exact le_rfl
end Formalism.L2.Geo
