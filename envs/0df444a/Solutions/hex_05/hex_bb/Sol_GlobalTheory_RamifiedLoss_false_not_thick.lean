-- Prove2me | solution 1 for GlobalTheory.RamifiedLoss.false_not_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:37:15.061023+00:00
-- url     : https://prove2.me/submissions/1098f0d6-2ddb-4688-b4ce-8dc408065b57

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_04.hex_80.Thm_GlobalTheory_RamifiedLoss_ramifiedTau1_ne_ramifiedTau2
import Theorems.hex_34.hex_55.Thm_GlobalTheory_RamifiedLoss_eTau_false
import Theorems.hex_db.hex_eb.Thm_Formalism_HC_Frame_ramifiedTau1_ne_ramifiedTau2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.RamifiedLoss
theorem _root_.solution (D : D7) (t : HH D) :
    (D.eTau (tauPl D (false, t)) : D.R.GG) ∉ D.host.thickPlaces := by
  rw [eTau_false]
  intro h
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
  exact ramifiedTau1_ne_ramifiedTau2 _ _ hs.symm
end GlobalTheory.RamifiedLoss
