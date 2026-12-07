-- Prove2me | solution 2 for PositivityTheory.Xgn.HodgeFreeStalk.at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:21.090886+00:00
-- url     : https://prove2.me/submissions/9a2dbd47-e837-40ca-bf3f-d44bff163958

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f3.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacteristicPolynomialFreeGeneratorsStatement
import Definitions.hex_3e.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RepresentationBasisLinearIndependentStatement
import Definitions.hex_e7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometricStatement
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_c1.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeFreeEveryStalk
import Theorems.hex_2c.hex_fe.Thm_PositivityTheory_Xgn_HodgeFreeStalk_hchar_map
import Theorems.hex_3b.hex_23.Thm_PositivityTheory_Xgn_HodgeFreeStalk_hfree_of_map
import Theorems.hex_b5.hex_34.Thm_PositivityTheory_Xgn_HodgeFreeStalk_hfree_char0
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_82.hex_6b.Thm_GlobalTheory_CompanionTheory_Relay_formal_germ_base_change
import Theorems.hex_6e.hex_64.Thm_GlobalTheory_CompanionTheory_TorusMono_IsMonoNear_residueField
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_44.hex_7a.Thm_GlobalTheory_T_formal_germ_base_change
import Theorems.hex_d4.hex_e7.Thm_GlobalTheory_T_height_char_free_geometric
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeFreeStalk
namespace PositivityTheory.Xgn.HodgeFreeStalk
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)]
    (hs : ∀ a : 𝓞 E, star a = H.bar a) (X : Scheme.{0}) (t : SAB H X) (d r : ℕ) (hP : PowFns t) (z : X)
    (g : GermAt t (S := X.presheaf.stalk z) (X.fromSpecStalk z) d) (hc : HChar g.B r)
    (hF : ∀ p : ℕ, p.Prime → (p : X.residueField z) = 0 → FibPF t z) : HFree g.B r := by
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField (X.presheaf.stalk z))
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField (X.presheaf.stalk z)) p with hpp | rfl
  · have h0 : (p : IsLocalRing.ResidueField (X.presheaf.stalk z)) = 0 := CharP.cast_eq_zero _ p
    obtain ⟨k, _, _, x, rfl, hx⟩ := hF p hpp h0
    let f : X.presheaf.stalk (x (IsLocalRing.closedPoint k)) →+* k := (Scheme.stalkClosedPointTo x).hom
    have : IsLocalHom f := inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo x).hom)
    have hpk : (p : k) = 0 := by
      by_contra hne
      have hu : IsUnit (f p) := by rw [map_natCast]; exact Ne.isUnit hne
      have hu' := (isUnit_of_map_unit f _ hu).map (IsLocalRing.residue _)
      rw [map_natCast, h0] at hu'
      exact not_isUnit_zero hu'
    have : Fact p.Prime := ⟨hpp⟩
    have : CharP k p := (CharP.charP_iff_prime_eq_zero hpp).2 hpk
    obtain ⟨g₂, hm₂, -⟩ := GlobalTheory.T.formal_germ_base_change E H hs X t _ k f _ d g
    have e : spMap f ≫ X.fromSpecStalk (x (IsLocalRing.closedPoint k)) = x :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk x
    have hx' : GeomPF t (spMap f ≫ X.fromSpecStalk (x (IsLocalRing.closedPoint k))) := by
      rw [e]; exact hx
    exact hfree_of_map hm₂ (GlobalTheory.T.height_char_free_geometric E H hs X t hP k p _ hx' d r g₂ (hchar_map hm₂ hc))
  · have := CharP.charP_to_charZero (IsLocalRing.ResidueField (X.presheaf.stalk z))
    exact hfree_char0 (IsLocalRing.residue (X.presheaf.stalk z)) hc
end PositivityTheory.Xgn.HodgeFreeStalk
