-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.second_proposition_every_localisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:10.452135+00:00
-- url     : https://prove2.me/submissions/9b16b4bf-02ff-4594-ae17-bec741b8cb06

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Module Polynomial
attribute [instance] LzData.finIrr
variable {D : D7}
namespace Formalism.MainNotions.PairedCharacterCondition
theorem _root_.solution (C δ : ℝ) : Conclusion2 (D := D) C δ := by
  intro hC hδ b eta hb he0 he hf hn
  have hx1 : 1 ≤ b ^ δ := Real.one_le_rpow hb hδ
  have h6 : b ^ (6 * δ) = (b ^ δ) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  rw [h6]
  generalize b ^ δ = x at *
  have ht : (D.R.t : ℝ) ≤ D.R.nV := by
    have : D.R.t ≤ D.R.nV := by unfold Ranks.nV; omega
    exact_mod_cast this
  have hr : (D.R.r : ℝ) ≤ D.R.nV := by
    have : D.R.r ≤ D.R.nV := by unfold Ranks.nV; omega
    exact_mod_cast this
  have hx0 : 0 ≤ x := by linarith
  have A1 : 4 * (D.R.f : ℝ) * D.R.nV * (C * (D.R.nV : ℝ) ^ 2 * ((D.R.nV : ℝ) + eta + D.R.t)) ≤
      4 * x * x * (C * x ^ 2 * (x + x + x)) := by
    gcongr
    exact ht.trans hn
  have A2 : 2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 ≤ 2 * x * x ^ 2 := by
    gcongr
    exact hr.trans hn
  have p5 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
  have p3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left p5 hC]
end Formalism.MainNotions.PairedCharacterCondition
