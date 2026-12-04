-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.divisor_cover_of_chart_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:04:30.587286+00:00
-- url     : https://prove2.me/submissions/945c1d76-6319-4a5c-9879-7657aaf629fb

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_dc.hex_5a.Thm_CrystallineSemistableComparison_Onto_isSeparated_of_over_field
import Theorems.hex_e5.hex_39.Thm_CrystallineSemistableComparison_Onto_good_open_off_centre
import Theorems.hex_43.hex_d9.Thm_CrystallineSemistableComparison_Onto_good_chart2
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hCL : ChartLaws) : DivCover := by
  intro K _ W Z Y q _ _ i π _ D d B
  haveI := B.closed
  haveI hsep : Y.IsSeparated := isSeparated_of_over_field (π ≫ q)
  have hpt : ∀ y : Y, ∃ (V' : Y.Opens) (σ' : (V' : Scheme.{0}) ⟶ D.Y), y ∈ V' ∧ DGood2 B V' σ' := by
    intro y
    by_cases hy : π y ∈ B.U
    · exact good_open_off_centre B y hy
    · have hz : π y ∈ Set.range i := by
        have h0 : π y ∉ (B.U : Set Z) := hy
        rw [B.U_eq] at h0
        simpa using h0
      obtain ⟨w, hw⟩ := hz
      have hw' : w ∈ i ⁻¹ᵁ (⨆ α, B.V α) := B.cover trivial
      have h5 : π y ∈ ⨆ α, B.V α := by rw [← hw]; exact hw'
      obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.mp h5
      have h6 : y ∈ ⨆ k, (B.c α).C k := (B.c α).C_cover hα
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp h6
      exact ⟨_, _, hk, good_chart2 hCL B α k⟩
  choose V' σ' hyV hG using hpt
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (π ≫ q)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (V' y : Set Y)) (fun y => (V' y).2)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hyV y⟩)
  refine ⟨t.card, fun α => V' (t.equivFin.symm α), fun α => σ' (t.equivFin.symm α), fun α => (hG _).1, ?_,
    fun α α' => ((hG _).2.1).inf (hG _).2.1, fun α V h hV => (hG _).2.2 V h hV⟩
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hxt⟩, by simpa using hyx⟩
end CrystallineSemistableComparison.Onto
