-- Prove2me | solution 1 for P2M_GlobalTheory_EllipticKey_exists_keyIn_value_eq_discriminant__074da28ba56c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:15:39.628716+00:00
-- url     : https://prove2.me/submissions/2c9518c0-6d1c-436d-9eaf-24beaa47f15f

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_69.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConstOfSqMulTendstoZero
import Definitions.hex_55.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPeriodPairOfLatticeInLine
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_EllipticKey_det_pow_div_eq
import Theorems.hex_f4.hex_4e.Thm_P2M_GlobalTheory_EllipticKey_valAt__iso_mul_fr_78d746a2631b
import Theorems.hex_d6.hex_2b.Thm_GlobalTheory_EllipticKey_hasDerivAt_originFn
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_14.hex_26.Thm_GlobalTheory_KeyPow_exists_mem_coordOpen_two
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4d.hex_6f.Thm_GlobalTheory_UnifCoord_exists_coord_on_line
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_ef.hex_11.Thm_GlobalTheory_WeierstrassCurve_eSec_ellPolAV
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_2d.hex_e3.Thm_GlobalTheory_WeierstrassCurve_exists_isLieBasis_ellPolAV
import Theorems.hex_93.hex_48.Thm_GlobalTheory_WeierstrassCurve_isGen_one_pull_zero
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_WeierstrassCurve_nonzeroLocus_originSec
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_a7.hex_f9.Thm_GlobalTheory_exists_periodPair_of_lattice_in_line
import Theorems.hex_52.hex_e0.Thm_GlobalTheory_invariants_eq_of_periodic_solution
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.EllipticKey
open Filter Topology GlobalTheory.WeierstrassCurve
namespace GlobalTheory.EllipticKey
theorem _root_.solution (R : Type) [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ x : KeyIn R, x.P.g = 1 ∧ ∀ (s : R →+* ℂ) (x' : KeyIn ℂ) (τ M : Matrix (Fin x'.P.g) (Fin x'.P.g) ℂ)
      (a b : Fin x'.P.g → ℂ) (c : ℂ), KeyPB x' x s → charHalf x'.P.g a b → NormalAt x' τ M a b c →
      M.det ^ 4 / c ^ 8 = s W.Δ := by
  obtain ⟨v, ⟨h, hv⟩, hb⟩ := exists_isLieBasis_ellPolAV W
  have hr : LB.Gen.IsGen (L := (ellPolAV W).L.pull (eSec (ellPolAV W).A)) ⟨fun _ => 1⟩ := by
    rw [eSec_ellPolAV]
    exact isGen_one_pull_zero W
  refine ⟨⟨ellPolAV W, le_rfl, _, hr, ellTheta W, fun p => ?_, ![v], hb⟩, rfl, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_coordOpen_two W p
    exact ⟨x, hx, (nonzeroLocus_originSec W).ge hx'⟩
  rintro s x' τ M a b c ⟨φ, he, w, hg, F, hpb, -, hrig, hth, hF, hF', hvec⟩ hab ⟨u, -, hτ, hΛ, hu, hθ, hd⟩
  replace hg : x'.P.g = 1 := hg
  let i : Fin x'.P.g := (0 : Fin 1).cast hg.symm
  have hρ : F.comp (algebraMap R (DualNumber R)) = (algebraMap ℂ (DualNumber ℂ)).comp s := RingHom.ext hF
  have hP : (F ∘ ![DualNumber.eps, -1, 0]) = ![DualNumber.eps, -1, 0] := by
    ext1 j; fin_cases j
    · exact hF'
    · simp
    · simp
  have h' := h.map_comp F
  rw [hρ, hP] at h'
  have he' : eSec x'.P.A ≫ φ = spMap s ≫ zero W := he.trans (congrArg _ (eSec_ellPolAV W))
  have hv' : (x'.v i).left ≫ φ = ptHom W ((algebraMap ℂ (DualNumber ℂ)).comp s) ![DualNumber.eps, -1, 0] h' :=
    (hvec i).trans ((congrArg (spMap F ≫ ·) hv).trans
      ((SpecMap_ptHom W _ _ h _).trans (ptHom_congr W _ _ _ hρ hP _)))
  obtain ⟨hw, x, y, t, hx, hy, hper, heq, ht, ht0, ht1, hty, hlim⟩ :=
    UnifCoord.exists_coord_on_line R W s x'.P.A φ (x'.v i) h' hpb.1 he' hv' x'.P.L x'.P.g u _ (hd i)
  obtain ⟨L, hL⟩ := GlobalTheory.exists_periodPair_of_lattice_in_line x'.P.g u.Λ _ hg hw u.discrete u.full
  have hset : (L.lattice : Set ℂ) = {z | z • (2 * Real.pi * Complex.I)⁻¹ • M i ∈ u.Λ} := Set.ext hL
  have key := GlobalTheory.invariants_eq_of_periodic_solution L (W.map s) x y t 1 one_ne_zero (hset ▸ hx) (hset ▸ hy)
    (fun l hl => hper l ((hL l).1 hl)) (fun z hz => heq z fun e => hz ((hL z).2 e)) ht ht0 ht1 hty hlim
  simp only [one_pow, _root_.one_mul, WeierstrassCurve.map_Δ] at key
  rw [key.2.2]
  refine det_pow_div_eq hg τ M a b c hab hτ i ?_ L fun z => (hL z).trans (hΛ _)
  exact hasDerivAt_originFn W s x'.P.isLB u φ he' w x'.th _ hθ hth
    (valAt'_iso_mul_fr u w (fun _ => (congrArg _ (map_one _)).trans (map_one _)) hu hrig) (x'.v i) h' hv' _ (hd i)
end GlobalTheory.EllipticKey
