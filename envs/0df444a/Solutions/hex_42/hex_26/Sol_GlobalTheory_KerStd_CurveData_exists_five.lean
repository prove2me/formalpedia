-- Prove2me | solution 1 for GlobalTheory.KerStd.CurveData.exists_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:27.89506+00:00
-- url     : https://prove2.me/submissions/d323fd66-6bd8-40a2-bff0-3309b0c9f263

import Mathlib
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_ed.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_IsHypPair
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Theorems.hex_87.hex_35.Thm_GlobalTheory_KerStd_CurveData_exists_of_cm
import Theorems.hex_0b.hex_b4.Thm_Formalism_L2_Th1_F_cmPairHasCMBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (thetaS phFF NormRel)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog at1 lgF)
open GlobalTheory GlobalTheory.KerStd
namespace GlobalTheory.KerStd
namespace CurveData
theorem _root_.solution [Fact (Nat.Prime 5)] (h2 : Formalism.L2.Th1.CM.CM2) (h3 : Formalism.L2.Th1.CM.CM3) (h4 : Formalism.L2.Th1.CM.CM4) :
    ∃ (g2 g3 s2 ε : MaximalUnramifiedExtension 5) (σ : MaximalUnramifiedExtension 5 →+* MaximalUnramifiedExtension 5) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension 5)),
      CurveData 5 g2 g3 s2 ε σ F ∧ ‖(g2 : ℂ_[5]) ^ 3 - 27 * (g3 : ℂ_[5]) ^ 2‖ = 1 := by
  have h0 : ∀ a : Fin 5, a * a + 2 ≠ 0 := by decide
  refine CurveData.exists_of_cm h2 h3 h4 7 _ (by norm_num : Nat.Prime 7).prime.squarefree (by norm_num)
    (Formalism.L2.Th1.F.cmPairHasCMBy 1 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by decide)) 5 le_rfl (by decide) ?_
  rintro ⟨a, ha⟩
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
  have h1 : a * a + 2 = 0 := by
    push_cast at ha h5
    linear_combination ha - h5
  exact h0 a h1
end CurveData
end GlobalTheory.KerStd
