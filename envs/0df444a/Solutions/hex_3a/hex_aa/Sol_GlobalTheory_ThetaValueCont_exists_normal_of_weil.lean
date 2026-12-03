-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.exists_normal_of_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:03:25.348415+00:00
-- url     : https://prove2.me/submissions/ed7fb177-dc18-4ea9-84dd-10eca6bd93ba

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_3a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHolomorphicLieFrame
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicMapModuliLiftsLocallyToPeriods
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFrameOfPreconnected
import Definitions.hex_fd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCoordinatesOfRelations
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_19.Thm_GlobalTheory_IsSymplecticBasis_left_left
import Theorems.hex_03.hex_00.Thm_GlobalTheory_IsSymplecticBasis_left_right
import Theorems.hex_5c.hex_f8.Thm_GlobalTheory_IsSymplecticBasis_right_right
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_IsSymplecticFamily_left_right
import Theorems.hex_f0.hex_ea.Thm_GlobalTheory_KeyNormalForm_isDiff_change
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_KeyNormalForm_isFn_change
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_KeyNormalForm_isRig_change
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_ee.hex_07.Thm_GlobalTheory_KeyPow_exists_isFn
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_52.hex_b2.Thm_GlobalTheory_LocLift_exists_linearEquiv_lift
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_95.hex_e3.Thm_GlobalTheory_ThetaPoint_exists_linearEquiv_lift
import Theorems.hex_6c.hex_bb.Thm_GlobalTheory_ThetaPoint_int_eq_of_exp_div_eq
import Theorems.hex_32.hex_4b.Thm_GlobalTheory_ThetaValueCont_exists_coordinates_of_relations
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_25.hex_ef.Thm_GlobalTheory_exists_eq_mul_canonical_theta_of_sign_multiplier
import Theorems.hex_25.hex_ba.Thm_GlobalTheory_isThetaFn_and_ne_zero_of_isFn
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_43.hex_93.Thm_GlobalTheory_semicharacter_sq_eq_one_of_symmetric
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Filter Topology Matrix
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.KeyPow
namespace GlobalTheory.ThetaValueCont
theorem _root_.solution (hT : ThetaUnifAV) (hmul : Out.MulNSt) (x : KeyIn ℂ)
    (e : (Fin x.P.g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ x.P.A)) (hadd : ∀ z w, e (z + w) = e z * e w)
    (hon : Function.Surjective e) (hol : IsHolTo Set.univ fun z => (e z).left) {La : Type} [AddCommGroup La]
    (EF : LinearMap.BilinForm ℤ La) (bs : Module.Basis (Fin x.P.g ⊕ Fin x.P.g) ℤ La)
    (hbs : IsSymplecticBasis (-EF) bs) (P : La →+ (Fin x.P.g → ℂ)) (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    (hweil : ∀ (k : ℕ) (a a₂ : La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs x.P.A x.P.L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P a₂)) (unitOn c)) :
    ∃ (u : HolUnif x.P.A x.P.L x.P.g) (k : (Fin x.P.g → ℂ) ≃L[ℂ] (Fin x.P.g → ℂ))
      (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℝ) (c : ℂ) (W : Fin x.P.g → Fin x.P.g → ℂ),
      (∀ z, u.ex z = e (k z)) ∧ τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧
      (∀ i, k (Pi.single i 1) = P (bs (.inl i)) ∧ k (τ *ᵥ Pi.single i 1) = P (bs (.inr i))) ∧
      (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧ c ≠ 0 ∧
      (∀ z, z ∈ u.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧
      u.IsRig x.rig ∧ u.IsFn x.th (fun z => c * thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) z) ∧
      ∀ i, u.IsDiff (W i) (x.v i) := by
  obtain ⟨u, Hm, χ, Ef, hAH, hrig, h₁, -, -, -, hE, -, hW⟩ := hT x.P x.rig x.rig_gen
  have : Countable La := bs.equivFun.injective.countable
  obtain ⟨F, hF⟩ := ThetaPoint.exists_linearEquiv_lift hmul x.P u e hadd hon hol
    ((Set.countable_range P).mono fun z hz => (hker z).1 hz)
  have hFΛ : ∀ z, F z ∈ u.Λ ↔ z ∈ P.range := fun z => by rw [← u.ker, hF, hker]
  have hEF : ∀ a a₂, (hermForm Hm (F (P a)) (F (P a₂))).im = EF a a₂ := fun a a₂ => by
    refine (hE ⟨_, (hFΛ _).2 ⟨a, rfl⟩⟩ ⟨_, (hFΛ _).2 ⟨a₂, rfl⟩⟩).symm.trans (congrArg _ ?_)
    refine ThetaPoint.int_eq_of_exp_div_eq fun k hk => ?_
    have k₁ := hW k ⟨_, (hFΛ _).2 ⟨a, rfl⟩⟩ ⟨_, (hFΛ _).2 ⟨a₂, rfl⟩⟩ (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    have k₂ := hweil k a a₂ (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    simp only [← map_smul, hF] at k₁
    exact congrArg Units.val (weilIs_unique_fieldPoint _ x.P.A x.P.L x.P.isLB ℂ (𝟙 _) k _ _ _ _ k₁ k₂)
  obtain ⟨φ, τ, hs, hp, hφ, hH⟩ := exists_coordinates_of_relations hAH.1 hAH.2.1 (fun i => F (P (bs (.inl i))))
    (fun i => F (P (bs (.inr i))))
    (fun i j => by
      have := hbs.left_left i j
      simp only [LinearMap.neg_apply, neg_eq_zero] at this
      rw [hEF, this]; simp)
    (fun i j => by
      have := hbs.right_right i j
      simp only [LinearMap.neg_apply, neg_eq_zero] at this
      rw [hEF, this]; simp)
    (fun i j => by
      have := hbs.left_right i j
      simp only [LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
      rw [hEF, this]; split_ifs <;> simp)
  have hcomb : ∀ m n : Fin x.P.g → ℤ, φ ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) =
      F (P (∑ i, m i • bs (.inl i) + ∑ i, n i • bs (.inr i))) := fun m n => by
    have h1 : ∀ m : Fin x.P.g → ℤ, (fun i => (m i : ℂ)) = ∑ i, m i • (Pi.single i 1 : Fin x.P.g → ℂ) := by
      intro m; ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1 m, h1 n]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_add, map_sum, map_zsmul, (hφ _).1, (hφ _).2]
  have hΛ : ∀ z, φ z ∈ u.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)) := by
    refine fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨l, hl⟩ := (hFΛ (F.symm (φ z))).1 (by rwa [F.apply_symm_apply])
      refine ⟨fun i => bs.repr l (.inl i), fun i => bs.repr l (.inr i), φ.injective ?_⟩
      have := bs.sum_repr l
      rw [Fintype.sum_sum_type] at this
      rw [hcomb, this, hl, F.apply_symm_apply]
    · rintro ⟨m, n, rfl⟩
      rw [hcomb, hFΛ]
      exact ⟨_, rfl⟩
  obtain ⟨θ, hfn⟩ := KeyPow.exists_isFn x.P.isLB u x.th
  obtain ⟨⟨hθd, hθl⟩, hθ0⟩ := isThetaFn_and_ne_zero_of_isFn x u Hm χ θ hAH hfn
  let ψ := φ.toContinuousLinearEquiv
  obtain ⟨a, b, c, ha, hb, hc, hθ⟩ := exists_eq_mul_canonical_theta_of_sign_multiplier x.P.g τ
    (fun m n => χ ⟨φ ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))), (hΛ _).2 ⟨m, n, rfl⟩⟩)
    (fun z => θ (φ z)) hs hp (fun m n => semicharacter_sq_eq_one_of_symmetric x.P u Hm χ hAH _)
    (hθd.comp ψ.differentiable)
    (fun h => hθ0 (funext fun z => by simpa using congrFun h (φ.symm z)))
    (fun m n l z hl => by
      subst hl
      have := hθl ⟨_, (hΛ _).2 ⟨m, n, rfl⟩⟩ (φ z)
      rw [pow_one, hH, hH, ← map_add] at this
      exact this)
  have hQ : Differentiable ℂ fun z : Fin x.P.g → ℂ =>
      (Real.pi : ℂ) / 2 * (z ⬝ᵥ (CanTh.imInv τ).mulVec z) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  choose W hW using fun i => (h₁ _ (x.basis.1 i)).exists
  refine ⟨KeyNormalForm.change u ψ _ hQ, (φ.trans F.symm).toContinuousLinearEquiv, τ, a, b, c, fun i => φ.symm (W i),
    fun z => ?_, hs, hp, fun i => ⟨?_, ?_⟩, ha, hb, hc, hΛ, KeyNormalForm.isRig_change u ψ _ hQ (by simp) hrig,
    KeyNormalForm.isFn_change u ψ _ hQ hfn fun z => (hθ z).trans (by rw [_root_.mul_assoc, mul_comm (Complex.exp _)]; rfl),
    fun i => KeyNormalForm.isDiff_change u ψ _ hQ (by have := hW i; rwa [← φ.apply_symm_apply (W i)] at this)⟩
  · change u.ex (φ z) = e (F.symm (φ z))
    rw [← hF, F.apply_symm_apply]
  · change F.symm (φ _) = _
    rw [(hφ i).1, F.symm_apply_apply]
  · change F.symm (φ _) = _
    rw [(hφ i).2, F.symm_apply_apply]
end GlobalTheory.ThetaValueCont
