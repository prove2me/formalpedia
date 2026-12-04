-- Prove2me | solution 1 for GlobalTheory.RepCompare.trivAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:30:09.278415+00:00
-- url     : https://prove2.me/submissions/cd80ba61-e8ff-4df4-96e2-a0fd4093abed

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UnitaryDetClass
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PushMemHarmK
import Definitions.hex_66.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColumnMapShift
import Definitions.hex_30.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqOneOfSameClass
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_80.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaIsPrincipal
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_75.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstIffSecondAndResiduals
import Theorems.hex_6e.hex_20.Thm_GlobalTheory_RepCompare_smul_le_iff
import Theorems.hex_a4.hex_43.Thm_GlobalTheory_RepCompare_gcd_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.RepCompare
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.RepCompare
theorem _root_.solution (Λ : GenLat E n) (a b : ℕ) : Λ.TrivAt (a * b) ↔ Λ.TrivAt a ∧ Λ.TrivAt b := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨⟨k, hk.coprime_mul_right_right, h⟩, ⟨k, hk.coprime_mul_left_right, h⟩⟩
  · rintro ⟨⟨k, hk, h1, h2⟩, ⟨k', hk', h1', h2'⟩⟩
    rw [smul_le_iff] at h1 h2 h1' h2'
    refine ⟨Nat.gcd k k', Nat.Coprime.mul_right (hk.coprime_dvd_left (Nat.gcd_dvd_left _ _))
      (hk'.coprime_dvd_left (Nat.gcd_dvd_right _ _)), ?_, ?_⟩ <;> rw [smul_le_iff]
    exacts [fun v hv => gcd_smul_mem (h1 v hv) (h1' v hv), fun v hv => gcd_smul_mem (h2 v hv) (h2' v hv)]
end GlobalTheory.RepCompare
