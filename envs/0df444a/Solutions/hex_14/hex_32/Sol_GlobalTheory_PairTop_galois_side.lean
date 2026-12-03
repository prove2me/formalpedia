-- Prove2me | solution 1 for GlobalTheory.PairTop.galois_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:21:33.760956+00:00
-- url     : https://prove2.me/submissions/29c61d1b-a778-445c-92e5-30d4b78aabf1

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_ff.hex_2c.Thm_GlobalTheory_PairTop_restrict_aut
import Theorems.hex_05.hex_9b.Thm_GlobalTheory_PairTop_locconst_finset
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f0.hex_bf.Thm_GlobalTheory_Glue_CuspUp_res
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_Glue_Cusp_res
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_55.hex_7c.Thm_GlobalTheory_K4_TopW_conj_mem_geo
import Theorems.hex_60.hex_67.Thm_GlobalTheory_KEdge_edge_cup_props
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
open GlobalTheory.K4 GlobalTheory.KEdge GlobalTheory.NeedB
namespace GlobalTheory.PairTop
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] (T : GlobalTheory.K5.Tower p Ωl) (L n : ℕ)
    {F K Ω' : Type} [Field F] [Field K] [Field Ω'] [Algebra F K] [Algebra F Ω'] [Algebra K Ω'] [IsScalarTower F K Ω']
    [IsAlgClosure K Ω'] [Normal F K] (E : Ω' →+* Ωl) (ζ α β : Ω') (hζ : E ζ = T.ζ n)
    (hfix : ∀ g ∈ Ggeo p Ωl ⊓ Gn T L, ∀ k : K, g (E (algebraMap K Ω' k)) = E (algebraMap K Ω' k))
    (hα0 : E α ≠ 0) (hβ0 : E β ≠ 0) (xl yl : Gal p Ωl → ZMod (p ^ n))
    (hxl : IsKum T n (Gn T L) (E α) xl) (hyl : IsKum T n (Gn T L) (E β) yl)
    (x y : (Ω' ≃ₐ[F] Ω') →* Multiplicative (ZMod (p ^ n)))
    (hx : ∀ t, (x t).toAdd = kum (K := F) (N := p ^ n) ζ α t) (hy : ∀ t, (y t).toAdd = kum (K := F) (N := p ^ n) ζ β t)
    (η : (Ω' ≃ₐ[F] Ω') → ZMod (p ^ n)) (hη : CobOn (geo F K Ω') x y η)
    (hlc : IsLocallyConstant (fun t : geo F K Ω' => η t)) :
    ∃ ηl : Gal p Ωl → ZMod (p ^ n),
      (∀ g ∈ (Ggeo p Ωl ⊓ Gn T L), ∀ h ∈ (Ggeo p Ωl ⊓ Gn T L), xl g * yl h = ηl h - ηl (g * h) + ηl g) ∧
      (∀ g ∈ (Ggeo p Ωl ⊓ Gn T L), ∃ S : Finset Ωl, ∀ h ∈ (Ggeo p Ωl ⊓ Gn T L), (∀ z ∈ S, h z = g z) → ηl h = ηl g) ∧
      ∀ g0 ∈ Gn T L, (∀ f : F, g0 (E (algebraMap F Ω' f)) = E (algebraMap F Ω' f)) →
      ∀ σ : Ω' ≃ₐ[F] Ω', (∀ k k' : K, g0 (E (algebraMap K Ω' k)) = E (algebraMap K Ω' k') →
        σ (algebraMap K Ω' k) = algebraMap K Ω' k') →
      ∀ (w : K) (θ : Ω'), w ≠ 0 → θ ^ (p ^ n) = algebraMap K Ω' w →
        (∀ g ∈ geo F K Ω', kum (K := F) (N := p ^ n) ζ θ g = edge x y η σ g) →
        IsKum T n (Ggeo p Ωl ⊓ Gn T L) (E θ) (fun h => ηl (g0 * h * g0⁻¹) - ηl h - xl h * yl g0 + xl g0 * yl h) := by
  classical
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hEinj : Function.Injective E := E.injective
  have hζp : IsPrimitiveRoot ζ (p ^ n) := (IsPrimitiveRoot.map_iff_of_injective hEinj).1 (hζ ▸ T.prim n)
  let Fx : Gal p Ωl → Prop := fun g => ∀ f : F, g (E (algebraMap F Ω' f)) = E (algebraMap F Ω' f)
  have hex : ∀ g : Gal p Ωl, ∃ τ : Ω' ≃ₐ[F] Ω', Fx g → ∀ z, E (τ z) = g (E z) := by
    intro g
    by_cases hg : Fx g
    · obtain ⟨τ, hτ⟩ := restrict_aut F K Ω' Ωl E g.toRingEquiv hg
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose res hres using hex
  have huniq : ∀ g τ, Fx g → (∀ z, E (τ z) = g (E z)) → res g = τ := fun g τ hg h =>
    AlgEquiv.ext fun z => hEinj ((hres g hg z).trans (h z).symm)
  have hFx : ∀ g ∈ Ggeo p Ωl ⊓ Gn T L, Fx g := fun g hg f => by
    rw [IsScalarTower.algebraMap_apply F K Ω']; exact hfix g hg _
  have hgeo : ∀ g ∈ Ggeo p Ωl ⊓ Gn T L, res g ∈ geo F K Ω' := fun g hg =>
    (TopW.mem_geo _).2 fun k => hEinj ((hres g (hFx g hg) _).trans (hfix g hg k))
  have hk : ∀ (γ : Ω') (zl : Gal p Ωl → ZMod (p ^ n)), E γ ≠ 0 → IsKum T n (Gn T L) (E γ) zl →
      ∀ g ∈ Gn T L, Fx g → kum (K := F) (N := p ^ n) ζ γ (res g) = zl g := by
    intro γ zl h0 hz g hg hF
    refine kum_eq_of hζp (fun h => h0 (by rw [h, map_zero])) _ (hEinj ?_)
    rw [hres g hF, hz g hg, map_mul, map_pow, hζ]
  have hxe : ∀ g ∈ Gn T L, Fx g → (x (res g)).toAdd = xl g := fun g hg hF => (hx _).trans (hk α xl hα0 hxl g hg hF)
  have hye : ∀ g ∈ Gn T L, Fx g → (y (res g)).toAdd = yl g := fun g hg hF => (hy _).trans (hk β yl hβ0 hyl g hg hF)
  refine ⟨fun g => η (res g), fun g hg h hh => ?_, fun g hg => ?_, ?_⟩
  · have e : res (g * h) = res g * res h := huniq _ _ (hFx _ (Subgroup.mul_mem _ hg hh)) fun z => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hres g (hFx g hg), hres h (hFx h hh)]
    have := hη _ (hgeo g hg) _ (hgeo h hh)
    rw [hxe g hg.2 (hFx g hg), hye h hh.2 (hFx h hh), ← e] at this
    exact this
  · obtain ⟨S, hS⟩ := locconst_finset _ η hlc (res g) (hgeo g hg)
    refine ⟨S.image E, fun h hh hz => hS _ (hgeo h hh) fun z hzS => hEinj ?_⟩
    rw [hres g (hFx g hg), hres h (hFx h hh)]
    exact hz _ (Finset.mem_image_of_mem _ hzS)
  · intro g0 hg0 hF0 σ hσ w θ hw0 hθ hkum h hh
    haveI : (geo F K Ω').Normal := ⟨fun m hm s => TopW.conj_mem_geo s hm⟩
    obtain ⟨P1, P2, P3⟩ := edge_cup_props _ (p ^ n) (geo F K Ω') x y η hη
    have hinv : ∀ z, E ((res g0)⁻¹ z) = g0⁻¹ (E z) := fun z => by
      have h1 := hres g0 hF0 ((res g0)⁻¹ z)
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h1
      rw [h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hF1 : Fx (g0 * h * g0⁻¹) := fun f => by
      have h1 : g0⁻¹ (E (algebraMap F Ω' f)) = E (algebraMap F Ω' f) := by rw [← hinv, AlgEquiv.commutes]
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, hFx h hh f, hF0 f]
    have e1 : res (g0 * h * g0⁻¹) = res g0 * res h * (res g0)⁻¹ := huniq _ _ hF1 fun z => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hres g0 hF0, hres h (hFx h hh), hinv]
    have h0 : σ⁻¹ * res g0 ∈ geo F K Ω' := (TopW.mem_geo _).2 fun k => by
      have h1 := (res g0).restrictNormal_commutes K k
      have h2 := hσ k ((res g0).restrictNormal K k) (by rw [h1, hres g0 hF0])
      rw [AlgEquiv.mul_apply, ← h1, ← h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have e2 : edge x y η (res g0) (res h) = edge x y η σ (res h) := by
      have hm := hgeo h hh
      have hc : σ⁻¹ * res g0 * res h * (σ⁻¹ * res g0)⁻¹ ∈ geo F K Ω' := TopW.conj_mem_geo _ hm
      have a1 := P2 σ (σ⁻¹ * res g0) (res h) hm
      rw [mul_inv_cancel_left, P3 _ h0 _ hm, add_zero] at a1
      have a2 := P1 σ _ hc _ h0
      rw [inv_mul_cancel_right, P1 σ _ h0 _ hm] at a2
      rw [a1]
      linear_combination -a2
    have e3 := TopW.apply_eq_kum (F := F) hζp hw0 hθ (hgeo h hh)
    rw [hkum _ (hgeo h hh), ← e2] at e3
    have e4 := congrArg E e3
    rw [hres h (hFx h hh), map_mul, map_pow, hζ] at e4
    rw [e4]
    dsimp only
    rw [e1, ← hxe h hh.2 (hFx h hh), ← hye h hh.2 (hFx h hh), ← hxe g0 hg0 hF0, ← hye g0 hg0 hF0]
    rfl
end GlobalTheory.PairTop
