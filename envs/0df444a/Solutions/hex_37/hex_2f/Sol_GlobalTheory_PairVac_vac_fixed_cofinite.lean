-- Prove2me | solution 1 for GlobalTheory.PairVac.vac_fixed_cofinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:18:45.444994+00:00
-- url     : https://prove2.me/submissions/dc477fbf-9f1a-4c4e-aa2b-02d9acd92df4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_2f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CofinitePlacesInertOrSplitStatement
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnramifiedAlmostAllPlacesStatement
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAtPlaceIntegralAlmostAllStatement
import Definitions.hex_3d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterUnramifiedAlmostAllPlacesStatement
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvectorInertCompactStatement
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceVacuumEigenvalue
import Definitions.hex_e3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceVacuumEigenvalueStatement
import Definitions.hex_6b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumFixedAlmostAllPlaces
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_b9.hex_a3.Thm_GlobalTheory_PairVac_eventually_two_not_mem
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_74.hex_55.Thm_GlobalTheory_T_character_unramified_almost_all_places
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_T_cofinite_places_inert_or_split
import Theorems.hex_56.hex_41.Thm_GlobalTheory_T_inert_place_vacuum_eigenvalue
import Theorems.hex_6d.hex_cc.Thm_GlobalTheory_T_lattice_at_place_integral_almost_all
import Theorems.hex_0c.hex_6c.Thm_GlobalTheory_T_psi_unramified_almost_all_places
import Theorems.hex_b4.hex_b9.Thm_GlobalTheory_T_split_place_vacuum_eigenvalue
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_T_vacuum_eigenvector_inert_compact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.PairVac
namespace GlobalTheory.PairVac
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ᶠ v in Filter.cofinite, ∀ g ∈ GlobalTheory.InertSph.KAt σ W v, Acts (evFin F v) (om (1, g)) (M.vac v) (M.vac v) := by
  intro hK F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP
  have hgood : ∀ᶠ v in Filter.cofinite, GoodPlace B M χX v := by
    filter_upwards [GlobalTheory.T.cofinite_places_inert_or_split F E σ B n d X W M χX χW om r s r' s' hP, eventually_two_not_mem F,
      GlobalTheory.T.psi_unramified_almost_all_places F E σ B n d X W M χX χW om r s r' s' hP, hP.good.std,
      GlobalTheory.T.lattice_at_place_integral_almost_all F E σ B n d X W M χX χW om r s r' s' hP, GlobalTheory.T.character_unramified_almost_all_places F E σ B n d X W M χX χW om r s r' s' hP]
      with v h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  filter_upwards [hgood] with v hv g hg
  obtain ⟨c, hc⟩ := GlobalTheory.T.vacuum_eigenvector_inert_compact hK F E σ B n d X W M χX χW om r s r' s' hP v hv g hg
  have h1 : c = 1 := by
    rcases hv.inertOrSplit with ⟨w, hw⟩ | ht
    · exact GlobalTheory.T.inert_place_vacuum_eigenvalue hK F E σ B n d X W M χX χW om r s r' s' hP v w hw hv g hg c hc
    · exact GlobalTheory.T.split_place_vacuum_eigenvalue hK F E σ B n d X W M χX χW om r s r' s' hP v ht.some hv g hg c hc
  rw [h1, one_smul] at hc
  exact hc
end GlobalTheory.PairVac
