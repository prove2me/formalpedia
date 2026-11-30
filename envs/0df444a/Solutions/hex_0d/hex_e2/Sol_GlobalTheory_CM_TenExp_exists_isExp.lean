-- Prove2me | solution 1 for GlobalTheory.CM.TenExp.exists_isExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:20.795712+00:00
-- url     : https://prove2.me/submissions/86b676c2-314e-4acd-9d1e-9b1a006fcfc2

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_88.hex_d8.Thm_GlobalTheory_PureType_hermForm_mulVec
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenExp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.TenExp
theorem _root_.solution (T : PAT H (Sp ℂ)) (D : Datum H) (u : HolUnif T.t.G T.t.PP.L T.g)
    {Hm : Matrix (Fin T.g) (Fin T.g) ℂ} (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin T.g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (P : D.La →+ (Fin T.g → ℂ))
    (hi : Function.Injective P) (hΛ : ∀ v, v ∈ u.Λ ↔ v ∈ P.range)
    (hE : ∀ a b, (hermForm Hm (P a) (P b)).im = D.EF a b)
    (hW : ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs T.t.G T.t.PP.L k (u.ex ((k : ℂ)⁻¹ • P a)) (u.ex ((k : ℂ)⁻¹ • P b)) (unitOn c))
    (r : 𝓞 E → Module.End ℂ (Fin T.g → ℂ)) (hr : ∀ s z, u.ex (r s z) = u.ex z ≫ T.t.act.act s)
    (hrP : ∀ s a, r s (P a) = P (s • a)) {g : ℕ} (B : (Fin T.g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (ty : Fin g → (E →+* ℂ))
    (hB : ∀ (s : 𝓞 E) v j, B (r s v) j = ty j (s : E) * B v j) :
    ∃ e : (Fin g → ℂ) → (Over.mk (spMap (RingHom.id ℂ)) ⟶ T.t.G),
      IsExp T (RingHom.id ℂ) D ty (B.toAddEquiv.toAddMonoidHom.comp P) e ∧ ∀ z, (e (B z)).left = (u.ex z).left := by
  have hrange : ∀ z, z ∈ (B.toAddEquiv.toAddMonoidHom.comp P).range ↔ B.symm z ∈ u.Λ := fun z => by
    rw [hΛ]
    exact exists_congr fun a => B.eq_symm_apply.symm
  have hper : IsPeriod D ty (B.toAddEquiv.toAddMonoidHom.comp P) := by
    have key := PureType.hermForm_mulVec (LinearMap.toMatrix' B.symm.toLinearMap) Hm
    simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe] at key
    refine ⟨fun s a i => ?_, B.injective.comp hi, ?_, ?_, _,
      Matrix.isHermitian_mul_mul_conjTranspose (LinearMap.toMatrix' B.symm.toLinearMap).transpose hH,
      fun z hz => ?_, fun a b => ?_⟩
    · exact (congrArg (fun v => B v i) (hrP s a).symm).trans (hB s _ i)
    · have := u.discrete
      refine DiscreteTopology.of_continuous_injective
        (f := fun z : (B.toAddEquiv.toAddMonoidHom.comp P).range => (⟨B.symm z, (hrange _).1 z.2⟩ : u.Λ))
        ((B.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
        fun z w h => Subtype.ext (B.symm.injective (congrArg Subtype.val h))
    · have e : Set.range (B.toAddEquiv.toAddMonoidHom.comp P) = (B.restrictScalars ℝ).toLinearMap '' u.Λ := by
        ext z
        refine (hrange z).trans ⟨fun h => ⟨_, h, B.apply_symm_apply z⟩, ?_⟩
        rintro ⟨v, hv, rfl⟩
        exact (B.symm_apply_apply v).symm ▸ hv
      rw [e, ← Submodule.map_span, u.full, Submodule.map_top, LinearEquiv.range]
    · rw [key]
      exact hpos _ (B.symm.map_ne_zero_iff.2 hz)
    · rw [key, ← hE]
      simp
  have hid : spMap (RingHom.id ℂ) = 𝟙 (Sp ℂ) := Spec.map_id _
  unfold IsExp
  rw [hid]
  refine ⟨fun z => u.ex (B.symm z), ⟨hper, fun U f => ?_, fun z w => ?_, u.ex_onto.comp B.symm.surjective,
    fun z => (u.ker _).trans (hrange z).symm, fun s z => ?_, fun k a b c hk hc => ?_⟩, fun z => by simp⟩
  · simp only [Set.mem_univ, true_and]
    let ψ := LinearMap.toContinuousLinearMap B.symm.toLinearMap
    exact ⟨(u.hol U f).1.preimage ψ.continuous, (u.hol U f).2.comp ψ.differentiableOn fun _ h => h⟩
  · exact (congrArg u.ex (map_add _ _ _)).trans (u.ex_add _ _)
  · refine Eq.trans (congrArg u.ex ?_) (hr s _)
    rw [LinearEquiv.symm_apply_eq]
    funext j
    rw [hB, LinearEquiv.apply_symm_apply]
  · have e : ∀ a, B.symm ((k : ℂ)⁻¹ • (B.toAddEquiv.toAddMonoidHom.comp P) a) = (k : ℂ)⁻¹ • P a := fun a => by simp
    simp only [e]
    exact hW k a b c hk hc
end GlobalTheory.CM.TenExp
