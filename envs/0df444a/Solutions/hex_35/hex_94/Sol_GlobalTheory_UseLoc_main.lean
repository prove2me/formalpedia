-- Prove2me | solution 1 for GlobalTheory.UseLoc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T04:00:16.720836+00:00
-- url     : https://prove2.me/submissions/4c9a7646-f7f0-4bdc-a71d-3cad7c7fd108

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactLocalConditionDataAtPlaceStatement
import Definitions.hex_d2.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedEnlargementCutCocyclesBlochKatoStatement
import Definitions.hex_87.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFinitePartOfLiftStatement
import Definitions.hex_4b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDescentEnlargementCoefficientsStatement
import Definitions.hex_ea.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCocycleDescentEnlargementStatement
import Definitions.hex_06.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfLargeResidueChar
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_BridgeInertia_inertEq
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_71.hex_b9.Thm_GlobalTheory_SmGL_Segment_Linked_inert
import Theorems.hex_63.hex_40.Thm_GlobalTheory_T_coboundary_descent_enlargement_coefficients
import Theorems.hex_0e.hex_2d.Thm_GlobalTheory_T_exists_exactLocalConditionData_at_place
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_T_mem_finite_part_of_lift
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_T_unramifiedCocycle_descent_enlargement
import Theorems.hex_15.hex_89.Thm_GlobalTheory_T_unramifiedEnlargement_cut_cocycles_blochKato
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UseLoc
open Module
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace GlobalTheory.UseLoc
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i), tableLineDegreeTwo.aux₃ D HW F → tableLineDegreeTwo.adm20 D HW F → AdmissibleParameterJ.ConclusionJa D → GoodR D.nd i r → π ∈ D.nd.Z i → TruncatedSeriesCountingIdentities.admG2 i r ρ π → TruncatedSeriesCountingIdentities.admG3 i r ρ π → TruncatedSeriesCountingIdentities.FamilyContinuous i r → TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π → TruncatedSeriesCountingIdentities.CyclotomicInertiaImage (D := D) i → 5 ≤ D.nd.l i → D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → (∀ (n : ℕ) [NeZero n] (up : ZMod n → Bool) (τ : ZMod n → D.what₂.Tau), ∃ (h w η : ZMod n → ℕ) (typ : ZMod n → Bool) (U : ZMod n → Multiset ℤ), tableLineDegreeTwo.PositionHyps (D.nd.l i) n D.R.t h w η typ U ∧ ∀ (a : ZMod n) (b : ℤ), ((U a).count (b + w a) = 1 ↔ (b : ℚ) ∈ AdmissibleParameterJ.JW D (up a) (D.nd.j i) (τ a)) ∧ (U a).count (b + w a) ≤ 1) → ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)), (LocBound i w hw r Set.univ (WpO D.nd i ρ π) 0 ∧ (∀ c ∈ Finset.Icc 2 D.R.t, ∀ z ∈ cutCoc i w hw r Set.univ (chiRatO D.nd i c), z ∈ BD (Br.locLat D.nbr i w hw (chiRatO D.nd i c))) ∧ ∀ z ∈ cutCoc i w hw r Set.univ (chiRatO D.nd i 1), z ∈ Z1urD (Br.locLat D.nbr i w hw (chiRatO D.nd i 1)) (Br.inert D.nbr i w hw)) := by
  intro D HW F i r ρ π hconds hadm20 hJa hGood hπ hG2 hG3 hCont hDec hEps h5 hsm hq hd hposition w hw
  obtain ⟨C, hA, lam, hlam, θ, h, w', η, typ, U, hS⟩ :=
    GlobalTheory.T.exists_exactLocalConditionData_at_place D HW F i r ρ π hadm20 hJa hGood hπ hG2 hG3 hCont hDec hEps h5 hsm hq hd hposition w hw
  have hTop : tableLineDegreeTwo.TopCore (Br.PD D.loc D.nbr i w hw) (embC HW C hA) lam (IK (D.nbr i w hw).Kw) :=
    hconds (D.nd.l i) (D.nbr i w hw).Kw C.LL hA lam hlam
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.unramifiedEnlargement_cut_cocycles_blochKato D HW i r ρ π w hw C hA lam hlam θ h w' η typ U hTop h5 hS hGood hπ hDec hCont
  refine ⟨?_, ?_, ?_⟩
  · have hsub : ∀ z ∈ cutCoc i w hw r Set.univ (WpO D.nd i ρ π),
        z ∈ HfD (Br.PD D.loc D.nbr i w hw) (Br.locLat D.nbr i w hw (WpO D.nd i ρ π)) :=
      fun z hz => GlobalTheory.T.mem_finite_part_of_lift D i w hw C D.R.r _ z (h1 z hz)
    have hle := Submodule.span_le.2 hsub
    unfold LocBound lenModN
    have h0 : Module.length (Br.OLL D.nbr i w hw)
        (↥(Submodule.span (Br.OLL D.nbr i w hw) (cutCoc i w hw r Set.univ (WpO D.nd i ρ π))) ⧸
          (HfD (Br.PD D.loc D.nbr i w hw) (Br.locLat D.nbr i w hw (WpO D.nd i ρ π))).comap
            (Submodule.span (Br.OLL D.nbr i w hw) (cutCoc i w hw r Set.univ (WpO D.nd i ρ π))).subtype) = 0 := by
      rw [Module.length_eq_zero_iff, Submodule.comap_subtype_eq_top.2 hle]
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on
      induction b using Submodule.Quotient.induction_on
      exact (Submodule.Quotient.eq _).2 Submodule.mem_top
    rw [h0]
    exact zero_le
  · intro c hc z hz
    exact GlobalTheory.T.coboundary_descent_enlargement_coefficients D i w hw C 1 _ z (h2 c hc z hz)
  · intro z hz
    have := GlobalTheory.T.unramifiedCocycle_descent_enlargement D i w hw C 1 _ _ z (h3 z hz)
    rwa [← GlobalTheory.BridgeInertia.inertEq D i w hw] at this
end GlobalTheory.UseLoc
