-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_form_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:33.093263+00:00
-- url     : https://prove2.me/submissions/de0aceaf-4edd-4819-ad1e-a2e0be9e3692

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_e6.hex_3a.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_localForm_add_left__5b8c1fb4f8a9
import Theorems.hex_d0.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_localForm_smul_left__1e6ffc4064a2
import Theorems.hex_2b.hex_c7.Thm_Formalism_L2_SG_Pf_LocFacts_localForm_add_right
import Theorems.hex_a4.hex_d5.Thm_Formalism_L2_SG_Pf_LocFacts_localForm_smul_right
import Theorems.hex_9c.hex_22.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_localForm_zero_left__b95aba2939e8
import Theorems.hex_ea.hex_fd.Thm_Formalism_L2_SG_Pf_LocFacts_localForm_zero_right
import Theorems.hex_b8.hex_d6.Thm_Formalism_L2_SG_Pf_LocFacts_lf_cjM_mem
import Theorems.hex_61.hex_55.Thm_Formalism_L2_SG_Pf_LocFacts_lf_int_of_unimod
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hU : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
    {x y : Vp D p} (hx : x ∈ lattice₂ D Z.M p Λ) (hy : y ∈ lattice₂ D Z.M p Λ) :
    LocFacts₂ Z.M p x y ∈ (Z.M p).L.O := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      exact lf_int_of_unimod Z p hU ha hb
    | zero => rw [localForm_zero_right]; exact zero_mem _
    | add y y' _ _ h1 h2 => rw [localForm_add_right]; exact add_mem h1 h2
    | smul o y _ h =>
      rw [Subring.smul_def, localForm_smul_right]
      exact mul_mem (lf_cjM_mem Z p _ o.2) h
  | zero => rw [localForm_zero_left₂]; exact zero_mem _
  | add x x' _ _ h1 h2 => rw [localForm_add_left₂]; exact add_mem h1 h2
  | smul o x _ h =>
    rw [Subring.smul_def, localForm_smul_left₂]
    exact mul_mem o.2 h
end Formalism.L2.SG.Pf.LocFacts
