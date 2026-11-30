-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.GenLow.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:04:39.171355+00:00
-- url     : https://prove2.me/submissions/6ad83da9-605c-4b0f-9091-2dec2ba0cddf

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_70.hex_60.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_add
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_zero
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
namespace GenLow
theorem _root_.solution {N : ℕ} {A R : MvPowerSeries (Fin 2) C} (hA : GenLow V N A) (hR : IntS V R) :
    GenLow V N (A * R) := by
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_induction _ (fun x => V.MM x) (fun _ _ => gen_mm_add) gen_mm_zero ?_
  rintro ⟨a, b⟩ hab
  have hab' : a + b = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  have ha0 : a 0 ≤ N := by
    have : a 0 + b 0 = μ 0 := by rw [← hab', Finsupp.add_apply]
    omega
  rw [mul_comm]
  exact MaximalIdealCongruence.mm_mul_ge' (hR b) (hA a ha0)
end GenLow
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
