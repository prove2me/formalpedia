-- Prove2me | solution 1 for Formalism.MainNotions.Pk.admissible_complement_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:46.898661+00:00
-- url     : https://prove2.me/submissions/82b8a89d-8a82-4b2b-8dae-69453c6cb33a

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_e7.hex_31.Thm_Formalism_MainNotions_WeightDegreeSizes_secondComplement_family_of_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution (hc : Fm.cX.err.Large) (h : WeightDegreeSizes.FamilySecondComplementInputs Fm) :
    ∃ C, DIV.Ev Fm fun x _ i => LocalQuadraticParts.adm11 (Fm.D x i) (Fm.L x i) C := by
  obtain ⟨C, x0, h⟩ := WeightDegreeSizes.secondComplement_family_of_large Fm hc h
  exact ⟨C, x0, fun x hx h1 i => h x hx h1 i⟩
end Formalism.MainNotions.Pk
