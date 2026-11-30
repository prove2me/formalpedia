-- Prove2me | solution 1 for GlobalTheory.T.exists_finset_valuation_div_le_one_of_isLocGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:47.729039+00:00
-- url     : https://prove2.me/submissions/416b3204-9b4e-4040-a5fd-48156b94825e

import Mathlib
import Definitions.hex_b5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDivLeOneCofinite
import Mathlib
import Definitions.hex_e8.hex_a5.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_DetIdeal
import Definitions.hex_e2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDivLeOneCofiniteStatement
import Theorems.hex_a8.hex_eb.Thm_GlobalTheory_LocGenVal_valuation_div_le_one_cofinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (I : FractionalIdeal (𝓞 K)⁰ K) (u : K),
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p ∉ S, ∀ a : K, Formalism.L2.LamCM.IsLocGen p a I → u ≠ 0 →
      p.valuation K (a / u) ≤ 1 := by
  first | exact @GlobalTheory.LocGenVal.valuation_div_le_one_cofinite | exact GlobalTheory.LocGenVal.valuation_div_le_one_cofinite | (intros; apply GlobalTheory.LocGenVal.valuation_div_le_one_cofinite <;> assumption)
end _root_.GlobalTheory.T
