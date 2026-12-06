-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.InertBaseP.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:09.184104+00:00
-- url     : https://prove2.me/submissions/e6553b48-2c93-47c5-81ba-4dcdce6aa8d2

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_71.hex_f5.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PInertBase
import Theorems.hex_d4.hex_60.Thm_CompanionTheory_Rg_BcB_G3_InertBaseP_exists_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.InertBaseP
namespace CompanionTheory.Rg.BcB.G3.InertBaseP
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (s : E) (hs : s ≠ 0)
    (hcs : IsCMField.complexConj E s = -s) (x : E) :
    ∃ p q : maximalRealSubfield E, x = algebraMap _ E p + s * algebraMap _ E q := by
  obtain ⟨p, hp⟩ := exists_real E ((x + IsCMField.complexConj E x) / 2) (by
    rw [map_div₀, map_add, IsCMField.complexConj_apply_apply, map_ofNat]; ring)
  obtain ⟨q, hq⟩ := exists_real E ((x - IsCMField.complexConj E x) / (2 * s)) (by
    rw [map_div₀, map_sub, map_mul, IsCMField.complexConj_apply_apply, map_ofNat, hcs]
    field_simp; ring)
  refine ⟨p, q, ?_⟩
  rw [hp, hq]; field_simp; ring
end CompanionTheory.Rg.BcB.G3.InertBaseP
