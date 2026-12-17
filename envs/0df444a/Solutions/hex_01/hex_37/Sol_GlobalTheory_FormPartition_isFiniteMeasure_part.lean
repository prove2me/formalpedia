-- Prove2me | solution 1 for GlobalTheory.FormPartition.isFiniteMeasure_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:23.952658+00:00
-- url     : https://prove2.me/submissions/a87cbd32-7f88-45ec-ae02-d25e5588b27e

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_69.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompact
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_72.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlas
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
import Theorems.hex_fc.hex_4b.Thm_GlobalTheory_FormPartition_good_sign
import Theorems.hex_49.hex_fd.Thm_GlobalTheory_FormPartition_part_eq
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_77.hex_a3.Thm_GlobalTheory_glueMeas_univ_ne_top_of_compact
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal ContDiff
open GlobalTheory.CxForm GlobalTheory.ChartGlue GlobalTheory.LineForm
open GlobalTheory GlobalTheory.FormPartition
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M] [BorelSpace M]
variable [SecondCountableTopology M]
namespace GlobalTheory.FormPartition
theorem _root_.solution [CompactSpace M] {α : A.Fld} (hα : A.IsForm α) (ε : ℤˣ) :
    IsFiniteMeasure (A.part α ε) :=
  ⟨by
    rw [part_eq]
    exact lt_top_iff_ne_top.2 (glueMeas_univ_ne_top_of_compact A.e A.cover A.holo
      (fun i v => ((ε : ℤ) : ℝ) * rd A α i v) (good_sign A hα ε).1 (good_sign A hα ε).2)⟩
end GlobalTheory.FormPartition
