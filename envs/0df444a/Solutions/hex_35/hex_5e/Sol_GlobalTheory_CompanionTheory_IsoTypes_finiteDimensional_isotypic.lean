-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:26:32.591264+00:00
-- url     : https://prove2.me/submissions/96dd6145-8376-472b-a010-c608e29164a9

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_d4.hex_0f.Thm_GlobalTheory_CompanionTheory_IsoTypes_finiteDimensional_types_of_irred
import Theorems.hex_1a.hex_b2.Thm_GlobalTheory_CompanionTheory_IsoTypes_continuous_infGL
import Theorems.hex_f0.hex_55.Thm_GlobalTheory_CompanionTheory_IsoTypes_fixedPart_le
import Theorems.hex_f6.hex_fd.Thm_GlobalTheory_CompanionTheory_IsoTypes_enoughCompact_fixedPart
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_R
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_GLIntegral_exists_isOpen_isCompact
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_29.hex_51.Thm_GlobalTheory_T_unitary_K_type_finite
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
namespace GlobalTheory.CompanionTheory.IsoTypes
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (H : Submodule ℂ (L2 (latticeGL E a) μ)), H ≤ L2cusp μ → IsIrredSubrep (R (latticeGL E a) μ) H → ∀ (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (Kinf E a) W), FiniteDimensional ℂ ↥(⨆ (T : W →ₗ[ℂ] L2 (latticeGL E a) μ) (_ : (∀ k w, T (ρ k w) = R (latticeGL E a) μ (infGL E a (Unitary.toUnits k)) (T w)) ∧ ∀ w, T w ∈ H ∧ ∀ u ∈ U, R (latticeGL E a) μ (finGL E a u) (T w) = T w), LinearMap.range T : Submodule ℂ (L2 (latticeGL E a) μ)) := by
  intro E _ _ _ a μ _ _ H hH hI U hU W _ _ _ ρ
  obtain ⟨K0, hK0o, hK0c⟩ := GlobalTheory.GLIntegral.exists_isOpen_isCompact E a
  have hU' : IsOpen ((U ⊓ K0 : Subgroup _) : Set (GL (Fin a) (Af E))) := hU.inter hK0o
  have hU'c : IsCompact ((U ⊓ K0 : Subgroup _) : Set (GL (Fin a) (Af E))) :=
    hK0c.inter_left (U.isClosed_of_isOpen hU)
  have hfd := finiteDimensional_types_of_irred (infGL E a) (finGL E a)
    (isUnitaryRep_comp (isUnitaryRep_R (latticeGL E a) μ) continuous_infGL) infGL_comm
    (fun g => ⟨_, _, (infGL_mul_finGL g).symm⟩) hI (fixedPart_le H _) (isSubrep_fixedPart hI.1 (U ⊓ K0))
    (enoughCompact_fixedPart hH hI.1 hU' hU'c) (Unitary.toUnits : Kinf E a →* GL (Fin a) (Cinf E)) ρ
    (fun P _ _ _ σ h1 h2 => GlobalTheory.T.unitary_K_type_finite E a P σ h1 h2 W ρ)
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] {S T : Submodule ℂ M}, FiniteDimensional ℂ T → S ≤ T →
      FiniteDimensional ℂ S := fun _ h => Submodule.finiteDimensional_of_le h
  exact key hfd (iSup₂_le fun T hT =>
    le_iSup₂_of_le (f := fun (T : W →ₗ[ℂ] L2 (latticeGL E a) μ) (_ : (∀ k w, T (ρ k w) = R (latticeGL E a) μ (infGL E a (Unitary.toUnits k)) (T w)) ∧ ∀ w, T w ∈ fixedPart μ H (U ⊓ K0)) => LinearMap.range T) T
      ⟨hT.1, fun w => ⟨(hT.2 w).1, fun u hu => (hT.2 w).2 u hu.1⟩⟩ le_rfl)
end GlobalTheory.CompanionTheory.IsoTypes
