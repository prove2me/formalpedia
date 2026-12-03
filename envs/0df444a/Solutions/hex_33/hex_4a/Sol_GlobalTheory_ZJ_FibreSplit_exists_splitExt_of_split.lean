-- Prove2me | solution 1 for GlobalTheory.ZJ.FibreSplit.exists_splitExt_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:30.375198+00:00
-- url     : https://prove2.me/submissions/9f05b657-b2c6-45c4-b34d-3a811ad388ba

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitChartsTorusExtensionOverFieldStatement
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedProjectiveChartsSplitGenericPointStatement
import Definitions.hex_e3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDenseClosedPointsChartSplitting
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_f7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfSplitAll
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitAllAndIsSemiAbelian
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_T_splitCharts_torus_extension_over_field
import Theorems.hex_e7.hex_e5.Thm_GlobalTheory_exists_splitExt_isGt_of_torusExtension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreSplit
namespace GlobalTheory.ZJ.FibreSplit
theorem _root_.solution (K : Type) [Field K] (H : Over (Sp K)) [GrpObj H] [IsCommMonObj H] [Smooth H.hom]
    [IsSeparated H.hom] [QuasiCompact H.hom] (C : Charts H.left) (d : ℕ) (c : Fin d → C.Cl) (h : C.Split c) :
    ∃ E : SplitExt (Sp K), E.IsGt H := by
  obtain ⟨hc, i, hT⟩ := h
  obtain ⟨B, gB, q, hB, hq, hf, hs, ha, hk, -⟩ := GlobalTheory.T.splitCharts_torus_extension_over_field K H C d c i hc hT
  exact GlobalTheory.exists_splitExt_isGt_of_torusExtension K H ⟨{
    X := Fin d → ℤ, B := B, grpB := gB, isAbelian := hB, i := i, q := q, i_hom := hT.hom, q_hom := hq,
    q_flat := hf, q_surjective := hs, q_quasiCompact := inferInstance, isKernel := hk }⟩
end GlobalTheory.ZJ.FibreSplit
