-- Prove2me | solution 1 for UpperTheory.N.Num.ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:48:30.9603+00:00
-- url     : https://prove2.me/submissions/883720f5-b0dc-46d5-b2fb-deeb47fd3dce

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (D : D7) : (1 : ℝ) ≤ D.R.m ∧ (D.R.m : ℝ) ≤ D.R.f ∧ (D.R.f : ℝ) ≤ D.R.k ∧ (D.R.k : ℝ) ≤ D.R.r ∧
    (D.R.r : ℝ) ≤ D.R.t ∧ (D.R.t : ℝ) ≤ D.R.nV ∧ (D.R.nV : ℝ) ≤ 2 * D.R.t := by
  have h1 := D.R.two_le_m
  have h2 := D.R.m_le_f
  have h3 := D.R.f_le_k
  have h4 := D.R.rank_add_five_le
  have e1 : D.R.f = 2 * D.R.ord := rfl
  have e2 : D.R.r = D.R.k + D.R.m - 1 := rfl
  have e3 : D.R.nV = D.R.r + D.R.t := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;> omega
end UpperTheory.N.Num
