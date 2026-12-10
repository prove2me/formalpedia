-- Prove2me | Definitions.hex_c4.hex_62.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_PrincipalizationOfPrincipalisation
-- name    : Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_PrincipalizationOfPrincipalisation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:46:20.751592+00:00
-- url     : https://prove2.me/theorems/c462bd81-15ec-577f-b2f2-9e4fc08c687f
-- title:
--   Principalization Of Principalisation
-- statement:
--   Definitions and structural lemmas for Principalization Of Principalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/PrincipalizationOfPrincipalisation.lean

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_8e.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Monomial
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c6.hex_3e.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ConclusionOfSmooth_c238b0bfbadc9a67
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
def ResolutionAndPrincipalisationCharZero : Prop := ResolutionCharZero ∧ PrincipalisationCharZero
def ResK : Prop := ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement
def IsSncIdeal {Y : Scheme.{0}} (I : Y.IdealSheafData) : Prop :=
  ∀ y : Y, ∃ (V : Y.affineOpens) (hy : y ∈ V.1) (n : ℕ) (z : Fin n → Γ(Y, V.1)) (a : Fin n → ℕ),
    FinalTheorems.Rsp (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ V.1 y hy (z i)) ∧
      I.ideal V = Ideal.span {∏ i, z i ^ a i}
def ProjResolution : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (X : Scheme.{0}) (g : X ⟶ Sp K) [LocallyOfFinitePresentation g],
    IsIntegral X → IsProjOver g →
    ∃ (X' : Scheme.{0}) (f : X' ⟶ X),
      Smooth (f ≫ g) ∧ IsProjOver (f ≫ g) ∧ IsIso (f ∣_ g.smoothLocus) ∧
        Dense ((f ⁻¹ᵁ g.smoothLocus : X'.Opens) : Set X')
def Principalization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (Y : Scheme.{0}) (g : Y ⟶ Sp K) (I : Y.IdealSheafData),
    IsIntegral Y → Smooth g → IsProjOver g → I ≠ ⊥ →
    ∃ (Y' : Scheme.{0}) (f : Y' ⟶ Y),
      Smooth (f ≫ g) ∧ IsProjOver (f ≫ g) ∧ IsIso (f ∣_ I.support.compl) ∧ IsSncIdeal (I.comap f)
end GlobalTheory.CompanionTheory.Hypotheses₂


