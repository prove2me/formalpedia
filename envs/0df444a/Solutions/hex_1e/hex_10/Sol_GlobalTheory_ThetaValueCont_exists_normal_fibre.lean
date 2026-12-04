-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.exists_normal_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:39:14.590995+00:00
-- url     : https://prove2.me/submissions/2bf9a270-374b-4fc1-83e3-46a849f19e85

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
import Theorems.hex_3a.hex_aa.Thm_GlobalTheory_ThetaValueCont_exists_normal_of_weil
import Theorems.hex_f3.hex_fa.Thm_P2M_GlobalTheory_ThetaValueCont_valAt__via_67d8ba3ff4c8
import Theorems.hex_1a.hex_df.Thm_P2M_GlobalTheory_ThetaValueCont_valAt__rig_ddac4067f421
import Theorems.hex_59.hex_02.Thm_GlobalTheory_ThetaValueCont_exists_push_iff
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_LocLift_isDerivAt0_comp
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_36.hex_55.Thm_GlobalTheory_LocalLift_hol_differentiableAt
import Theorems.hex_bc.hex_66.Thm_GlobalTheory_LocalLift_hol_eventually_mem
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
import Theorems.hex_2a.hex_2a.Thm_GlobalTheory_TangentOrigin_tangent_comp
import Theorems.hex_25.hex_07.Thm_GlobalTheory_ThetaPoint_isHolTo_fibre
import Theorems.hex_70.hex_c5.Thm_GlobalTheory_ThetaPoint_top_le_pull_iff
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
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
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_eb.hex_ab.Thm_P2M_GlobalTheory_ThetaGroupFrame_valAt__unit_ne_zero_1f417e79e6fc
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
theorem _root_.solution (hT : ThetaUnifAV) (hmul : Out.MulNSt) {S : Type} [CommRing S] (y : KeyIn S)
    (f : S →+* ℂ) (x : KeyIn ℂ) (hx : KeyPB x y f) (e : (Fin y.P.g → ℂ) → (Over.mk (spMap f) ⟶ y.P.A))
    (hadd : ∀ z w, e (z + w) = e z * e w) (hon : Function.Surjective e)
    (hol : IsHolTo Set.univ fun z => (e z).left) {La : Type} [AddCommGroup La]
    (EF : LinearMap.BilinForm ℤ La) (bs : Module.Basis (Fin y.P.g ⊕ Fin y.P.g) ℤ La)
    (hbs : IsSymplecticBasis (-EF) bs) (P : La →+ (Fin y.P.g → ℂ)) (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    (hweil : ∀ (k : ℕ) (a a₂ : La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs y.P.A y.P.L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P a₂)) (unitOn c)) :
    ∃ (h τ : Matrix (Fin y.P.g) (Fin y.P.g) ℂ) (ab : (Fin y.P.g → ℝ) × (Fin y.P.g → ℝ)) (c : ℂ)
      (W : Fin y.P.g → Fin y.P.g → ℂ),
      τ.IsSymm ∧ ((τ.map Complex.im).PosDef ∧
        ∀ i, h *ᵥ P (bs (.inl i)) = Pi.single i 1 ∧ h *ᵥ P (bs (.inr i)) = τ *ᵥ Pi.single i 1) ∧
      ((∀ i, ab.1 i = 0 ∨ ab.1 i = 1 / 2) ∧ ∀ i, ab.2 i = 0 ∨ ab.2 i = 1 / 2) ∧ c ≠ 0 ∧
      (∀ j z, ⊤ ≤ (e z).left ⁻¹ᵁ y.P.L.U j → ∃ ρ : (Fin y.P.g → ℂ) → ℂ, ρ z ≠ 0 ∧
        (z = 0 → ρ 0 = c * valAt' (spMap f) ((y.P.L.pull (eSec y.P.A)).U fun _ => j) (y.rig.s fun _ => j).val) ∧
        ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ρ w ∧
          ρ w * thetaChar τ (fun i => (ab.1 i : ℂ)) (fun i => (ab.2 i : ℂ)) (h *ᵥ w) =
            valAt' (e w).left (y.P.L.U j) (y.th.f j)) ∧
      (∀ i, IsDerivAt0 (fun z => (e z).left) (W i) (spMap (Chart.dualMapR f) ≫ (y.v i).left)) ∧
      ∃ (τ' M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c' : ℂ), charHalf _ a b ∧ c' ≠ 0 ∧
        NormalAt x τ' M a b c' ∧
        (Matrix.of fun i => (2 * Real.pi * Complex.I : ℂ) • h *ᵥ W i).det ^ 4 / c ^ 8 = M.det ^ 4 / c' ^ 8 := by
  obtain ⟨φ, he, w, hg, F, hφ, hw, hrig, hth, hF₁, hF₂, hv⟩ := hx
  obtain rfl : F = Chart.dualMapR f := RingHom.ext fun d => by
    have hd : d = algebraMap S _ d.fst + algebraMap S _ d.snd * DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hd, map_add, map_mul, hF₁, hF₁, hF₂]
    ext <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  obtain ⟨⟨A, isAb, g, sm, L, isLB, rigid, sym, ample, ktriv⟩, gp, rig, rg, th, tn, v, vb⟩ := y
  obtain rfl : x.P.g = g := hg
  obtain ⟨Φ, hΦ, hΦW⟩ := exists_push_iff _ x.P hφ ⟨w, hw⟩
  have h₁ : ∀ z, (Φ.symm (e z)).left ≫ φ = (e z).left := fun z => by rw [← hΦ, Φ.apply_symm_apply]
  have hol₁ : IsHolTo Set.univ fun z => (Φ.symm (e z)).left :=
    ThetaPoint.isHolTo_fibre hφ.1 _ (fun z => Over.w (Φ.symm (e z))) (by simpa only [h₁] using hol)
  obtain ⟨u, k, τ, a, b, c, W, hu, hs, hp, hk, ha, hb, hc, hΛ, hR, hfn, hW⟩ := exists_normal_of_weil hT hmul x
    (fun z => Φ.symm (e z)) (fun z w => by rw [hadd, map_mul]) (Φ.symm.surjective.comp hon) hol₁ EF bs hbs P
    (fun z => (map_eq_one_iff _ Φ.symm.injective).trans (hker z)) fun k a a₂ c hk hc => by
      rw [hΦW, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact hweil k a a₂ c hk hc
  let h : Matrix (Fin x.P.g) (Fin x.P.g) ℂ := LinearMap.toMatrix' k.symm.toLinearEquiv.toLinearMap
  have hh : ∀ z, h *ᵥ z = k.symm z := fun z => LinearMap.toMatrix'_mulVec _ z
  have hu' : ∀ z, (u.ex (k.symm z)).left = (Φ.symm (e z)).left := fun z => by rw [hu, k.apply_symm_apply]
  refine ⟨h, τ, (a, b), c, fun i => k (W i), hs, ⟨hp, fun i => ⟨?_, ?_⟩⟩, ⟨ha, hb⟩, hc, fun j z hz => ?_, fun i => ?_,
    τ, _, fun i => a i, fun i => b i, c, ⟨fun i => (ha i).imp (fun h => by simp [h]) (fun h => by simp [h]),
      fun i => (hb i).imp (fun h => by simp [h]) (fun h => by simp [h])⟩, hc,
    ⟨u, hs, hp, hΛ, hR, hfn, fun i => ?_⟩, rfl⟩
  · rw [hh, ← (hk i).1, k.symm_apply_apply]
  · rw [hh, ← (hk i).2, k.symm_apply_apply]
  · obtain ⟨i, hi⟩ := exists_chart x.P.isLB ((Φ.symm (e z)).left (default : PrimeSpectrum ℂ))
    have hO : ⊤ ≤ (Φ.symm (e z)).left ⁻¹ᵁ ((L.pull φ).U (fun _ => j) ⊓ x.P.L.U i) :=
      (top_le_preimage_inf _ _ _).2 ⟨(ThetaPoint.top_le_pull_iff _ _ _ _).2 (by rw [h₁]; exact hz),
        (top_le_preimage_iff_mem _ _).2 hi⟩
    have hi' : ∀ w, ⊤ ≤ (Φ.symm (e w)).left ⁻¹ᵁ ((L.pull φ).U (fun _ => j) ⊓ x.P.L.U i) →
        ⊤ ≤ (u.ex (k.symm w)).left ⁻¹ᵁ x.P.L.U i := fun w hw => by
      rw [hu']
      exact top_le_preimage_mono _ inf_le_right hw
    refine ⟨fun q => valAt' (Φ.symm (e q)).left ((L.pull φ).U (fun _ => j) ⊓ x.P.L.U i) (w.s (fun _ => j, i)).val *
      (c * u.fr i (k.symm q)), mul_ne_zero (valAt'_unit_ne_zero _ hO _) (mul_ne_zero hc (u.fr_ne _ _ (hi' z hO))),
      ?_, ?_⟩
    · rintro rfl
      have e0 : (Φ.symm (e 0)).left = eSec x.P.A := by
        rw [← hu', map_zero]
        exact TangentOrigin.ex_zero_left u
      have := isAb.comm
      have := x.P.isAb.comm
      rw [e0] at hO
      beta_reduce
      rw [valAt'_rig he w x.rig rig hrig j i hO, e0, map_zero,
        hR (fun _ => i) fun p hq => mem_pull.2 (hO hq).2, mul_left_comm]
    · filter_upwards [LocalLift.hol_eventually_mem hol₁ (Set.mem_univ z) hO] with q hq
      refine ⟨(LocalLift.hol_differentiableAt hol₁ (Set.mem_univ q) hq.2 _).mul (DifferentiableAt.const_mul ?_ c), ?_⟩
      · exact ((u.fr_hol i).differentiableAt ((u.hol _ 0).1.mem_nhds (hi' q hq.2))).comp q k.symm.differentiableAt
      · rw [← h₁ q, valAt'_via w th x.th hth _ j i hq.2, ← hu' q, hfn i _ (hi' q hq.2), hh]
        ring
  · have d := FibreDeriv.isDerivAt0_comp (e := fun z => (u.ex z).left)
      ⟨TangentOrigin.tangent_comp (x.basis.1 i), hW i⟩ φ
    simp only [hu, h₁] at d
    have d' := (LocLift.isDerivAt0_comp (e := fun z => (e z).left) k _ _).1 d
    rw [hv i] at d'
    exact d'
  · change u.IsDiff ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (2 * Real.pi * Complex.I : ℂ) • h *ᵥ k (W i)) _
    rw [inv_smul_smul₀ Complex.two_pi_I_ne_zero, hh, k.symm_apply_apply]
    exact hW i
end GlobalTheory.ThetaValueCont
