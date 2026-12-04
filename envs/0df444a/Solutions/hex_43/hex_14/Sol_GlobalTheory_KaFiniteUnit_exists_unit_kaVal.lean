-- Prove2me | solution 1 for GlobalTheory.KaFiniteUnit.exists_unit_kaVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:25.971179+00:00
-- url     : https://prove2.me/submissions/0ac1ade7-5d8c-4250-990b-ab7928570ca8

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TorsSqMap
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChangeStatement
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernelStatement
import Definitions.hex_3a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitudeStatement
import Definitions.hex_94.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DiscriminantEqJacobianCompleteIntersectionDvrStatement
import Definitions.hex_47.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZeros
import Theorems.hex_f7.hex_28.Thm_GlobalTheory_KaFiniteUnit_pow_eq_one_of_ker
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_KaFiniteUnit_eq_of_pow_eq_one
import Theorems.hex_58.hex_29.Thm_GlobalTheory_KaFiniteUnit_exists_unit_val_jac
import Theorems.hex_ab.hex_2f.Thm_GlobalTheory_KaFiniteUnit_exists_chart_point
import Theorems.hex_e2.hex_e9.Thm_P2M_GlobalTheory_KaFiniteUnit_kaForm_map__8278f1cb9988
import Theorems.hex_8d.hex_de.Thm_P2M_GlobalTheory_KaFiniteUnit_coords_mul__e1637cf7a309
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_KaFiniteUnit_torsSq_kosD_mul
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_KaLift_mem_nonzeroLocus_of_via
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_40.hex_48.Thm_GlobalTheory_KeyKa_ClosedApprox_mem_nonzeroLocus_of_via
import Theorems.hex_dd.hex_77.Thm_GlobalTheory_KeyKa_KoszulCx_koszul_isCx
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6f.hex_ba.Thm_GlobalTheory_T_basis_powerSections_local_baseChange
import Theorems.hex_ec.hex_6e.Thm_GlobalTheory_T_discriminant_eq_jacobian_complete_intersection_dvr
import Theorems.hex_f2.hex_4e.Thm_GlobalTheory_T_exists_l2Val_field_or_dvr_split_kernel
import Theorems.hex_57.hex_4c.Thm_GlobalTheory_T_l2ComparisonNumber_baseChange_similitude_alt
import Theorems.hex_28.hex_8d.Thm_GlobalTheory_TorsionUnique_HasDeg_mul
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_TorsionUnique_torsSq_unique
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_kaForm_homogeneous
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaFiniteUnit
namespace GlobalTheory.KaFiniteUnit
theorem _root_.solution (laws : Out.Laws) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {F : Type} [Field F] {f : O →+* F} {x : KeyIn O} {x' : KeyIn F}
    {φ w} {n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ} (hg : x'.P.g = x.P.g) {s : Fin x.P.g → RR x n}
    {s' : Fin x'.P.g → RR x' n} {d : ℕ} (hd : d = x'.P.g.factorial * n ^ x'.P.g) (z : Fin d → Pt x) {z' : Fin d → Pt x'}
    {ch'} (hO : ∀ m : ℕ, 1 ≤ m → IsUnit (m : O)) (hf : Function.Injective f) (hadm : admitted x.P.g n l l' al)
    (hx : KeyVia x' x f φ w) (hs : ∀ i, SecVia x' x φ w (s' i) (s (i.cast hg)))
    (hfin : {y : x.P.A.left | x.P.A.hom y = IsLocalRing.closedPoint O ∧ ∀ i, y ∉ Out.nonzeroLocus (s i)}.Finite)
    (E : EtZ x' s' z' ch') (hz : ∀ a, (z' a).left ≫ φ = spMap f ≫ (z a).left)
    (hξ : ∀ k, k = l ∨ k = l' → ∀ j ≤ x.P.g, ∃ ξ : (Fin 4 → Fin ((k - j * n) ^ x.P.g)) → Fin 4 → Pt x,
      Function.Injective ξ ∧ ∀ I c, (List.ofFn fun r : Fin 4 => ξ I r ^ al (k - j * n) r c).prod = 1) :
    ∃ u : Oˣ, KaVal x' n l l' al s' (Units.map f.toMonoidHom u) := by
  subst hd
  obtain ⟨⟨A', ab, g', sm, L', hL', p₁, p₂, p₃, p₄⟩, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := x'
  obtain rfl : g' = x.P.g := hg
  let x' : KeyIn F := ⟨⟨A', ab, x.P.g, sm, L', hL', p₁, p₂, p₃, p₄⟩, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩
  have hp : IsPullback φ x'.P.A.hom x.P.A.hom (spMap f) := hx.choose_spec.choose_spec.choose_spec.1.1
  choose ch hch using fun a => exists_chart_point (z a)
  choose u hval hjac using fun a => exists_unit_val_jac (x := x) (x' := x') rfl hx hs (hz a) (hch a) (E.1 a)
  replace hjac := fun a => hjac a (E.2.1 a)
  have hzero : ∀ a i, valT (T := O) (z a).left (x.P.L.U (ch a)) ((s i).f (ch a)) = 0 := fun a i =>
    hf ((hval a n _ _ (hs i)).symm.trans ((congrArg (· * _) (E.2.1 a i)).trans ((zero_mul _).trans (map_zero f).symm)))
  have hne : ∀ a, f (jac x s (z a) (ch a)) ≠ 0 := fun a =>
    hjac a ▸ ((E.2.2.1 a).mul ((u a).isUnit.pow _)).ne_zero
  have hinj : Function.Injective z := fun a a' e => by
    by_contra h
    have e₂ : (z' a).left = (z' a').left := hp.hom_ext (by rw [hz, hz, e]) ((Over.w _).trans (Over.w _).symm)
    exact E.2.2.2.1 a a' h (IsLocalRing.closedPoint F) (by rw [e₂])
  have hcov : ∀ y : x.P.A.left, x.P.A.hom y ≠ IsLocalRing.closedPoint O → (∀ i, y ∉ Out.nonzeroLocus (s i)) →
      ∃ a, ∃ p : Sp O, (z a).left p = y := fun y hy₀ hy => by
    have e : x.P.A.hom y = spMap f (IsLocalRing.closedPoint F) := by
      refine PrimeSpectrum.ext ?_
      have e₁ : PrimeSpectrum.asIdeal (x.P.A.hom y) = (⊥ : Ideal O) := by
        by_contra h
        exact hy₀ (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
          (Ring.DimensionLEOne.maximalOfPrime h (PrimeSpectrum.isPrime _))))
      refine e₁.trans (Eq.symm ?_)
      change Ideal.comap f (IsLocalRing.maximalIdeal F) = ⊥
      rw [IsLocalRing.maximalIdeal_eq_bot]
      exact Ideal.comap_bot_of_injective f hf
    obtain ⟨y', rfl, -⟩ := Scheme.exists_preimage_of_isPullback hp y (IsLocalRing.closedPoint F) e
    obtain ⟨a, p, rfl⟩ := E.2.2.2.2 y' fun i h => hy i (KaLift.mem_nonzeroLocus_of_via (hs i) y' h)
    exact ⟨a, spMap f p, (congrArg (fun q => q p) (hz a)).symm⟩
  have hex := ((KeyVia.main O F x x' f).2 φ w hx).1
  let J : Fˣ := Units.mk0 (f (∏ a, jac x s (z a) (ch a))) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ => hne a)
  have key : ∀ k, k = l ∨ k = l' → x.P.g * n < k →
      ∃ (b' : ∀ j, Fin ((k - j * n) ^ x.P.g) → RR x' (k - j * n)) (lam : ℕ → Oˣ) (t e : Oˣ) (dl : Fˣ),
        (∀ j ≤ x.P.g, IsBasis x' (b' j) ∧
          IsSquareDeterminantComparison x' (k - j * n) (al (k - j * n)) (b' j) (Units.map f.toMonoidHom (lam j))) ∧
        KosVal x' k s' z' ch' b' (Units.map f.toMonoidHom t * (∏ a, u a) ^ (-2 * (k : ℤ)) * dl ^ 2 : Fˣ) ∧
        J = Units.map f.toMonoidHom e * dl ^ 2 := by
    intro k hk hl
    have hpos : ∀ j ≤ x.P.g, 1 ≤ k - j * n := fun j hj => by
      have h₁ : j * n ≤ x.P.g * n := Nat.mul_le_mul_right n hj
      omega
    have hb : ∀ j, ∃ b : Fin ((k - j * n) ^ x.P.g) → RR x (k - j * n), ∃ lam : Oˣ, j ≤ x.P.g →
        IsBasis x b ∧ IsSquareDeterminantComparison x (k - j * n) (al (k - j * n)) b lam := fun j => by
      by_cases hj : j ≤ x.P.g
      · obtain ⟨b, hb⟩ := (T.basis_powerSections_local_baseChange laws O x (k - j * n) (hpos j hj)).1
        obtain ⟨ξ, h₁, h₂⟩ := hξ k hk j hj
        haveI := x.P.isAb.comm
        have h₃ : ∀ I r, ξ I r ^ (k - j * n) = 1 := fun I r =>
          pow_eq_one_of_ker (hpos j hj) (hadm.2.2.2 _) (ξ I) (fun c => (List.prod_ofFn).symm.trans (h₂ I c)) r
        obtain ⟨lam, hlam⟩ := T.exists_l2Val_field_or_dvr_split_kernel laws O x _ _ b ξ (hO _ (hpos j hj)) (hadm.2.2.2 _) hb (fun I I' hI p => by
          by_contra h
          refine hI (h₁ (funext fun r => ?_))
          exact eq_of_pow_eq_one laws x (hpos j hj) (hO _ (hpos j hj)) (h₃ I r) (h₃ I' r) p
            (not_not.1 fun h' => h ⟨r, h'⟩)) h₂
        exact ⟨b, lam, fun _ => ⟨hb, hlam⟩⟩
      · exact ⟨fun _ => ⟨fun _ => 0, fun _ _ => by simp⟩, 1, fun h => absurd h hj⟩
    choose b lam hb using hb
    obtain ⟨m, hm⟩ := (KoszulCx.koszul_isCx O x n k _ s b z ch hl fun j hj => (hb j hj).1).1
    obtain ⟨ev, Pm, t, h₁, h₂, h₃, e, h₄⟩ := T.discriminant_eq_jacobian_complete_intersection_dvr laws O x n k _ s b m z ch (by have := hadm.1; omega) hl
      (fun j hj => (hb j hj).1) hm hfin hch hzero (fun a h => hne a (by rw [h, map_zero])) hinj hcov
    obtain ⟨t, rfl⟩ := (TorsionUnique.torsSq_unique _ _ _ _ t t h₂ h₃ h₃).2
    have hdl : f Pm.det ≠ 0 := fun h => J.ne_zero (by
      change f _ = 0
      rw [← h₄, map_mul, map_pow, h]; simp)
    choose b' hb' using fun j i => (hex _ (b j i)).exists
    refine ⟨b', lam, t, e, Units.mk0 _ hdl, fun j hj => ⟨?_, ?_⟩, ⟨fun i j j' => (m i j j').map f, fun i j hj i' => ?_, ?_⟩,
      Units.ext ?_⟩
    · exact (T.basis_powerSections_local_baseChange laws O x _ (hpos j hj)).2 (b j) (hb j hj).1 F f x' φ w (b' j) hx (hb' j)
    · exact T.l2ComparisonNumber_baseChange_similitude_alt O F x x' f φ w _ _ rfl (b j) (b' j) (lam j) (hadm.2.2.2 _) hx (hb' j) (hb j hj).2
    · have h₅ : (j + 1) * n ≤ x.P.g * n := Nat.mul_le_mul_right n hj
      have h₆ : n + (k - (j + 1) * n) = k - j * n := by
        rw [Nat.add_mul, Nat.one_mul] at h₅ ⊢
        omega
      exact coords_mul' hx h₆ (hs i) (hb' (j + 1) i') (hb' j) (hm i j hj i')
    · have hdet : (Matrix.diagonal (fun a => (((u a ^ (k - 0 * n))⁻¹ : Fˣ) : F)) * Pm.map f).det =
          (((∏ a, u a) ^ (-(k : ℤ)) : Fˣ) : F) * f Pm.det := by
        rw [Matrix.det_mul, Matrix.det_diagonal, ← Units.coe_prod, Finset.prod_inv_distrib, Finset.prod_pow,
          RingHom.map_det, Nat.zero_mul, Nat.sub_zero, zpow_neg, zpow_natCast]
        rfl
      have H := torsSq_kosD_mul f m ev
        (fun j => Matrix.of fun a i => valT (T := F) (z' a).left (x'.P.L.U (ch' a)) ((b' j i).f (ch' a)))
        _ t (hdet ▸ mul_ne_zero (Units.ne_zero _) hdl) (by
          rw [Matrix.mul_assoc, ← Matrix.map_mul, ← h₁]
          ext a i
          rw [Matrix.diagonal_mul]
          refine ((Units.eq_inv_mul_iff_mul_eq _).2 ?_)
          exact (_root_.mul_comm _ _).trans ((congrArg _ (Units.val_pow_eq_pow_val _ _)).trans
            (hval a _ (b 0 i) (b' 0 i) (hb' 0 i)))) h₂ h₃
      have e₁ : (∏ a, u a) ^ (-2 * (k : ℤ)) = ((∏ a, u a) ^ (-(k : ℤ))) ^ 2 := by group
      rw [hdet, mul_pow, ← _root_.mul_assoc] at H
      rw [e₁]
      exact H
    · change f _ = f e * f Pm.det ^ 2
      rw [← h₄, map_mul, map_pow, _root_.mul_comm]
  obtain ⟨c, lam, t, e, dl, hc, hct, hJ⟩ := key l (Or.inl rfl) hadm.2.1
  obtain ⟨c₂, lam₂, t₂, e₂, dl₂, hc₂, hct₂, hJ₂⟩ := key l' (Or.inr rfl) (hadm.2.1.trans hadm.2.2.1)
  have hdl : dl₂ ^ 2 = Units.map f.toMonoidHom (e₂⁻¹ * e) * dl ^ 2 := by
    rw [map_mul, map_inv, _root_.mul_assoc, ← hJ, hJ₂, inv_mul_cancel_left]
  refine ⟨kaForm x.P.g n l l' t (t₂ * (e₂⁻¹ * e)) lam lam₂ e, z', ch', c, c₂, _, _,
    Units.map f.toMonoidHom e * (∏ a, u a) ^ (-((x.P.g * n : ℕ) : ℤ)) * dl ^ 2, _, _, E, ?_, hc, hc₂, hct, hct₂, ?_⟩
  · rw [mul_right_comm, ← hJ, zpow_neg, zpow_natCast, Units.val_mul, eq_comm, Units.eq_mul_inv_iff_mul_eq,
      Units.val_pow_eq_pow_val, Units.coe_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl fun a _ => hjac a).trans (map_prod f _ _).symm
  · have H := kaForm_homogeneous F x.P.g n l l' (Units.map f.toMonoidHom t) (Units.map f.toMonoidHom (t₂ * (e₂⁻¹ * e)))
      (Units.map f.toMonoidHom e) (∏ a, u a) 1 dl (fun j => Units.map f.toMonoidHom (lam j))
      (fun j => Units.map f.toMonoidHom (lam₂ j)) (fun _ => 1) (fun _ => 1) hadm.2.1 hadm.2.2.1
    simp only [one_zpow, one_pow, _root_.mul_one, Finset.prod_const_one] at H
    refine (kaForm_map' _ _ _ _ _ _ _ _ _ _).trans (H.symm.trans ?_)
    congr 1
    rw [hdl, map_mul _ t₂]
    ac_rfl
end GlobalTheory.KaFiniteUnit
