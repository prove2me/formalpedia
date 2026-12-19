-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.LeviConeB.absE_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:43:04.133184+00:00
-- url     : https://prove2.me/submissions/3fdc43b7-399e-422a-bccd-741638888e65

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsECAUnits
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEmbeddingCharacterInverse
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_2f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentityStatement
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentity
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviConeB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.LemF.LeviConeB
theorem _root_.solution (t : (AE F E)ˣ) : (0 : ℝ) < absE F E t := by
  have h : absE F E t ≠ 0 := fun h => by
    have e := map_mul (absE F E) t t⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at e
    exact one_ne_zero e
  exact_mod_cast pos_iff_ne_zero.2 h
end GlobalTheory.ThK.LemF.LeviConeB
