-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.formulaC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:12.863207+00:00
-- url     : https://prove2.me/submissions/3dc7d41b-5c0b-4901-8036-fabd75656543

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
import Definitions.hex_27.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCard
import Definitions.hex_36.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitFiniteOf
import Definitions.hex_da.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFinal
import Definitions.hex_80.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRGa
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Definitions.hex_b4.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TotallyPositiveAll
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_fc.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AssembleM
import Definitions.hex_cb.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormulaCOf
import Theorems.hex_bf.hex_7a.Thm_P2M_Formalism_L2_SG_Pf_Cnt_cExpl_pos__cab15bde49c2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_44.hex_b3.Thm_Formalism_FourierDecayAlt_P_UnipotentUpperFacts_agree
import Theorems.hex_32.hex_e4.Thm_Formalism_L2_SG_Pf_Cnt_densAll_of
import Theorems.hex_c1.hex_fc.Thm_Formalism_L2_SG_Pf_Cnt_field_dictionary_holds
import Theorems.hex_3f.hex_7a.Thm_Formalism_L2_SG_Pf_Cnt_glueExists_holds
import Theorems.hex_48.hex_89.Thm_Formalism_L2_SG_Pf_Cnt_gluing_mass_holds
import Theorems.hex_8e.hex_16.Thm_Formalism_L2_SG_Pf_Cnt_lattice_groupoid_holds
import Theorems.hex_17.hex_b9.Thm_Formalism_L2_SG_Pf_Cnt_local_unimodular_holds
import Theorems.hex_a5.hex_a0.Thm_Formalism_L2_SG_Pf_Cnt_mmChar_of
import Theorems.hex_f3.hex_c4.Thm_Formalism_L2_SG_Pf_Cnt_perpendicular_definition_holds
import Theorems.hex_eb.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_rational_pair_holds
import Theorems.hex_80.hex_70.Thm_Formalism_L2_SG_Pf_formulaExplicit_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_51.hex_77.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_norm_mass_of_jordan
import Theorems.hex_b8.hex_11.Thm_PI_UnitaryGroupMassFormula_CntFormula_hFE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (h1 : LocSelfDual) (h2 : GaPlusDiag) (h3 : NotIntDens) (h5 : DensProdVal)
    (h6 : DensMultInt) (hOF : OrbitFiniteR) (hEx : RowLatExists) : Formalism.L2.SG.PoincareAmplitudeLowerBounds.FormulaC := by
  intro D T u u' Lsp _ _ hT
  have hR := T.Y.rowsOK u
  obtain ⟨Λ0, hΛ0⟩ := hEx D T u
  have hne : (T.Y.what₂ u).Nonempty := by
    obtain ⟨Λ', ⟨hΛ', -⟩, -⟩ := hR.2 Λ0 hΛ0
    exact ⟨Λ', hΛ'⟩
  have hDA : DensAll := densAll_of h1 h2 h3 h5 h6
  have hFE : FormulaExplicit := Formalism.L2.SG.Pf.formulaExplicit_of field_dictionary_holds rational_pair_holds perpendicular_definition_holds
    (mmChar_of local_unimodular_holds) lattice_groupoid_holds hDA PI.UnitaryGroupMassFormula.CntFormula.R6.norm_mass_of_jordan glueExists_holds
    gluing_mass_holds
  refine ⟨cExpl_pos' D u (T.X.Fu u) (T.Y.what₂ u) hR hne, fun ϖ hϖ Z =>
    ⟨hOF D T.Y.δ T.Y.M T.Y.agree Lsp u u' hT (T.X.Fu u) (T.Y.what₂ u) hR Z, fun hP => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨F', hz, hZ⟩ := rational_pair_holds D u u' hT (T.X.Fu u) (T.Y.what₂ u) hR Z hP
    by_cases hI : Formalism.HermitianLatticesTheory.IsIntegralLat (VS D).hT (MMof D (T.X.Fu u) F')
    · exact h6 D T.Y.δ T.Y.M T.Y.agree Lsp u u' hT (T.X.Fu u) (T.Y.what₂ u) hR ϖ hϖ Z F' hz hZ hP hI
    · obtain ⟨p, hp⟩ := h3 D T.Y.δ T.Y.M T.Y.agree Lsp u u' hT (T.X.Fu u) (T.Y.what₂ u) hR ϖ hϖ Z F' hz hZ hP hI
      exact (hasProd_zero_of_exists_eq_zero ⟨p, hp⟩).multipliable
  · exact hFE D T.Y.δ T.Y.M T.Y.agree Lsp u u' hT (T.X.Fu u) (T.Y.what₂ u) hR ϖ hϖ Z hP
end Formalism.L2.SG.Pf.Cnt
