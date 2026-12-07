-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.irreducible_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:03.5746+00:00
-- url     : https://prove2.me/submissions/f6a04447-ce31-4762-8ac3-a56a19e1d69b

import Mathlib
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Definitions.hex_21.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IrrSub
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Theorems.hex_e2.hex_8f.Thm_PositivityTheory_RgUd_Prod_Asm_DM_proj_incl
import Theorems.hex_f8.hex_cd.Thm_PositivityTheory_RgUd_Prod_Asm_DM_subIncl_injective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right
import Theorems.hex_96.hex_92.Thm_PositivityTheory_RgUd_Prod_Asm_DM_comm
import Theorems.hex_bd.hex_df.Thm_PositivityTheory_RgUd_Prod_Asm_DM_comp
import Theorems.hex_77.hex_19.Thm_PositivityTheory_RgUd_Prod_Asm_DM_zero
import Theorems.hex_ed.hex_11.Thm_PositivityTheory_RgUd_Prod_Asm_nd_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
open PositivityTheory.PfBern.Assembly (subIncl subProj subProj_subIncl_left subProj_subIncl_right isSmooth_sub
  eq_bot_or_eq_top_of_equiv_twist range_ne_bot_ne_top)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) {N n h : ℕ} (X : GRep k N) (e : N = n + h) [Nontrivial X.V]
    (hcompl : ∀ S : Subrepresentation X.ρ, ∃ T : Subrepresentation X.ρ, IsCompl S.toSubmodule T.toSubmodule)
    (hdepth : ∀ S : Subrepresentation X.ρ, S ≠ ⊥ → ND ψ (subG S) h)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ (GL (Fin n) k) Z) (hτ : τ.IsIrreducible)
    (χ : GL (Fin n) k →* ℂˣ) (eqv : (derivB ψ h (X.cast e)).ρ.Equiv (twist τ χ)) : X.ρ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h0 => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · exact bot_ne_top (α := Submodule ℂ X.V) (congrArg Subrepresentation.toSubmodule h0)
  · by_contra hS
    rw [not_or] at hS
    obtain ⟨hS0, hS1⟩ := hS
    obtain ⟨T, hc⟩ := hcompl S
    have hT0 : T ≠ ⊥ := by
      rintro rfl
      apply hS1
      apply Subrepresentation.toSubmodule_injective
      have h2 := hc.sup_eq_top
      rw [show (⊥ : Subrepresentation X.ρ).toSubmodule = ⊥ from rfl, sup_bot_eq] at h2
      exact h2
    have := (nd_iff ψ (subG S) e).1 (hdepth S hS0)
    have := (nd_iff ψ (subG T) e).1 (hdepth T hT0)
    have h0 : ∀ a, DM ψ h e (X := X) (Y := subG T) (subProj S T hc)
        (DM ψ h e (X := subG S) (Y := X) (subIncl S) a) = 0 := fun a =>
      (DM_comp ψ h e (X := subG S) (Y := X) (Z := subG T) (subIncl S) (subProj S T hc) (zeroH _ _)
        (fun v => (subProj_subIncl_left S T hc v).symm) a).symm.trans (DM_zero ψ h e _ (fun _ => rfl) a)
    have key := range_ne_bot_ne_top (DM ψ h e (X := subG S) (Y := X) (subIncl S)).toLinearMap
      (DM ψ h e (X := subG T) (Y := X) (subIncl T)).toLinearMap
      (DM ψ h e (X := X) (Y := subG T) (subProj S T hc)).toLinearMap
      (DM_subIncl_injective ψ h e S T hc.symm)
      h0 (DM_proj_incl ψ h e T S hc)
    rcases eq_bot_or_eq_top_of_equiv_twist eqv hτ
        (LinearMap.range (DM ψ h e (X := subG S) (Y := X) (subIncl S)).toLinearMap) (by
        rintro g _ ⟨a, rfl⟩
        exact ⟨_, DM_comm ψ h e (subIncl S) g a⟩) with h1 | h1
    · exact key.1 h1
    · exact key.2 h1
end PositivityTheory.RgUd.Prod.Asm
