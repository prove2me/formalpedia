-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_pow_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:57:12.140078+00:00
-- url     : https://prove2.me/submissions/4b596a6e-5a6c-4924-a382-2978b4c54af6

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JSL
theorem _root_.solution (K : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → x ^ K ≤ Real.exp (x ^ e) := by
  have h1 := (isLittleO_rpow_exp_atTop ((K : ℝ) / e)).bound one_pos
  have h2 := (tendsto_rpow_atTop he).eventually h1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (h2.and (Filter.eventually_ge_atTop 0))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨ha, hb⟩ := hx0 x hx
  have he' : e * ((K : ℝ) / e) = K := by field_simp
  rw [← Real.rpow_mul hb, he', Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hb K), abs_of_pos (Real.exp_pos _)] at ha
  exact ha
end Formalism.MainNotions.GlobalTheoryTheory.JSL
