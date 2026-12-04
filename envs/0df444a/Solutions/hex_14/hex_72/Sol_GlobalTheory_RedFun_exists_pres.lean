-- Prove2me | solution 1 for GlobalTheory.RedFun.exists_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:16.109936+00:00
-- url     : https://prove2.me/submissions/2c3907df-548f-44e2-bea9-bcd9328a8fb7

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_29.hex_8e.Thm_GlobalTheory_RedFun_one_tmul_inj
import Theorems.hex_06.hex_06.Thm_GlobalTheory_RedFun_fixed_tensor
import Theorems.hex_1e.hex_06.Thm_GlobalTheory_RedFun_laurent_ext
import Theorems.hex_35.hex_08.Thm_P2M_GlobalTheory_RedFun_let__letE_dea9d73d3cda
import Theorems.hex_bf.hex_50.Thm_GlobalTheory_RedFun_eps_orth
import Theorems.hex_3c.hex_b6.Thm_GlobalTheory_RedFun_eps_sum
import Theorems.hex_f8.hex_e8.Thm_P2M_GlobalTheory_RedFun_IsRed___k_d3f5ef839ef8
import Theorems.hex_b0.hex_a4.Thm_P2M_GlobalTheory_RedFun___rE_557070dc85aa
import Theorems.hex_91.hex_2a.Thm_GlobalTheory_RedFun_a_eps
import Theorems.hex_00.hex_1d.Thm_P2M_GlobalTheory_RedFun_IsRed_a___5a19dffc54dd
import Theorems.hex_37.hex_87.Thm_P2M_GlobalTheory_RedFun_IsRed_____2575c6fc6ea1
import Theorems.hex_97.hex_ca.Thm_GlobalTheory_RedFun_IsRed_exists_isDel
import Theorems.hex_e9.hex_f9.Thm_GlobalTheory_RedFun_IsRed_push
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_RedFun_exists_frames
import Theorems.hex_1f.hex_7b.Thm_GlobalTheory_RedFun_exists_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_9b.hex_b7.Thm_GlobalTheory_HerrClass_one_tmul_inj
import Theorems.hex_e6.hex_15.Thm_GlobalTheory_RedFixed_fixed_tensor
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_RedFun_Act_mul
import Theorems.hex_dc.hex_14.Thm_GlobalTheory_RedFun_Act_one
import Theorems.hex_0c.hex_68.Thm_GlobalTheory_RedFun_Act_smul
import Theorems.hex_89.hex_7c.Thm_GlobalTheory_RedFun_J_act
import Theorems.hex_80.hex_94.Thm_GlobalTheory_RedFun_J_apply
import Theorems.hex_24.hex_bc.Thm_GlobalTheory_RedFun_J_map
import Theorems.hex_dd.hex_a6.Thm_GlobalTheory_RedFun_J_smulA
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_RedFun_Phi_smul
import Theorems.hex_79.hex_ea.Thm_GlobalTheory_RedFun_eps_idem
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_RedFun_redT_tmul
import Theorems.hex_7e.hex_3d.Thm_GlobalTheory_T_exists_exact_functor_phiGamma_of_frames
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_T_finrank_and_kernel_of_letter_image_tensor
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_T_kernel_inverse_fibreProduct_lattices
import Theorems.hex_de.hex_8b.Thm_GlobalTheory_T_latticeQuotients_closed_sub_quot_sum
import Theorems.hex_7d.hex_c6.Thm_P2M_GlobalTheory_RedFun_J___5435fe6c467e
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.RedFun.redT_tmul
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
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
variable {E ρ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.RedFun
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [NeZero n] (hO : Function.Injective (algebraMap O LL))
    (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (l : ℕ) [Fact l.Prime] [CharP k l] (hp : PD.p = l) {lam : O} {κ : k⸨X⸩ →+* Rk}
    (h : IsRed E ρ (k := k) lam κ) {φ : Rk →ₐ[k] Rk} (hφ : ∀ w, φ (ρ w) = ρ (φR w))
    {a : G → (Rk →ₐ[k] Rk)} (ha : ∀ g w, a g (ρ w) = ρ (gR g w))
    (amul : ∀ g h x, a (g * h) x = a g (a h x)) (aone : ∀ x, a 1 x = x)
    (hcomm : ∀ g x, φ (a g x) = a g (φ x)) (hfix : ∀ x, φ x = x → ∃ c : k, x = algebraMap k Rk c)
    (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (hι : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι)
    (hv : ι (vv k) = ((PowerSeries.map (algebraMap O k) W.π₀₁ : k⟦X⟧) : k⸨X⸩))
    (e : {δ // δ ∈ W.DelF} ≃ {z : ℤ_[l] // z ^ (l - 1) = 1})
    (he : ∀ δ b, PowerSeries.map (algebraMap O k) (W.γ₀ δ.1 b) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.deltaPi k l (e δ).1 (PowerSeries.map (algebraMap O k) b))
    (hc : ((W.DelF.card : ℕ) : k) ≠ 0) (γ : W.Gam)
    (hγ : ∀ b, PowerSeries.map (algebraMap O k) (W.γ₀ γ b) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.gammaPi k l (PowerSeries.map (algebraMap O k) b))
    (hden : ∀ (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)), Onto T A q →
      ∀ t : Fin A.m → k, (∀ g, (W.resΓ g ∈ W.DelF ∨ W.resΓ g = γ) → A.ρ g t = t) → ∀ g, A.ρ g t = t)
    {n' : ℕ} [NeZero n'] (τ : ZMod n' → ZMod n) (hτ : Function.Bijective τ) (hτ1 : ∀ i, τ (i - 1) = τ i - 1) :
    ∃ F : DFun R n' G, Nonempty (Pres W F ι τ γ) := by
  obtain ⟨σ, hd⟩ := h.exists_isDel hO ha l R ι hι e he hc
  have hlam : algebraMap O k lam = 0 := (h.res_ker lam).2 dvd_rfl
  obtain ⟨g₀, hg₀⟩ := W.resΓ_onto γ
  choose β₀ hβ₀ using exists_frames h hd hm
  haveI : Nontrivial Rk := nontrivial_of_ne _ _ (h.eps_ne 0)
  obtain ⟨c1, c2, c3, c4⟩ := GlobalTheory.T.latticeQuotients_closed_sub_quot_sum (G := G) (Qp := Qp) lam h.lam_ne hlam h.res_surj
    (fun x => (h.res_ker x).1)
  obtain ⟨u, u₀, u1, u2, u3, u4, u5⟩ := exists_unit (E := E) hO
  have hJu : ∀ q : ↥W.one.L.T →ₗ[O] (Fin 1 → k), J E ρ W.one q u = (1 : Rk) ⊗ₜ[k] q u₀ := fun q => by
    rw [J_apply, u3, redT_tmul, map_one]
  have hεφ : ∀ i, φ (eps E ρ (τ (i - 1))) = eps E ρ (τ i) := fun i => by
    rw [hτ1, eps, φ_rE hO hφ, letφ_letE]; rfl
  have hsum : ∑ i, eps E ρ (τ i) = 1 := by
    rw [← eps_sum E ρ]; exact hτ.sum_comp _
  have hact : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → ∀ g i (x : W.DD T),
      Act a A g (eps E ρ i • J E ρ T q x) = eps E ρ i • J E ρ T q (W.γD T (W.resΓ g) x) := by
    intro T A q hq g i x
    rw [Act_smul, hd.a_eps, J_act E ρ ha T A q hq]
  have hΔγ : ∀ (T : LocLat G Qp LL O) (g : W.Gam) (x : ↥(DΔ W T)), W.γD T g x ∈ DΔ W T := by
    intro T g x δ hδ
    rw [← W.γD_mul, mul_comm, W.γD_mul, x.2 δ hδ]
  have hfr : IsFrames R (κ.comp (ι : k⸨X⸩ →+* k⸨X⸩)) φ a g₀ (fun i => eps E ρ (τ i))
      (fun A => ∃ (T : LocLat G Qp LL O) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)), Onto T A q)
      (fun A i => β₀ A (τ i)) :=
    { κ_k := fun c => by
        change κ (ι _) = _
        rw [AlgHom.commutes, h.κ_k]
      κ_φ := fun c => by
        change φ (κ (ι c)) = κ (ι _)
        rw [hι.2.2.2.1, h.φ_κ hO hφ l hp]
      κ_γ := fun c => by
        refine laurent_ext (f := (a g₀ : Rk →+* Rk).comp (κ.comp (ι : k⸨X⸩ →+* k⸨X⸩)))
          (g := (κ.comp (ι : k⸨X⸩ →+* k⸨X⸩)).comp (R.γ : k⸨X⸩ →+* k⸨X⸩)) (fun b => ?_) c
        obtain ⟨b', hb'⟩ := hι.2.1 b
        obtain ⟨b'', rfl⟩ := PowerSeries.map_surjective _ h.res_surj b'
        change a g₀ (κ (ι _)) = κ (ι (R.γ _))
        rw [hι.2.2.2.2 b _ hb', hb', h.a_κ hO ha, hg₀, hγ]
      comm := hcomm g₀
      ε_idem := fun i => eps_idem E ρ _
      ε_orth := fun i j hij => eps_orth E ρ fun e => hij (hτ.1 e)
      ε_sum := hsum
      ε_ne := fun i => h.eps_ne _
      ε_φ := hεφ
      ε_γ := fun i => hd.a_eps _ _
      obj_sub := c1
      obj_quot := c2
      obj_sum := c3
      obj_one := by
        obtain ⟨q, hq, -⟩ := c4 W.one u₀ W.one_triv u2 u1
        exact ⟨_, q, hq⟩
      frame := by
        rintro A ⟨T, q, hq⟩ i
        exact (hβ₀ A _ T q hq).1
      st_φ := by
        rintro A ⟨T, q, hq⟩ i x
        obtain ⟨x', hx'⟩ := ((hβ₀ A (τ (i - 1)) T q hq).2 _).1 ⟨x, rfl⟩
        refine ((hβ₀ A (τ i) T q hq).2 _).2 ⟨⟨W.φD T x', fun δ hδ => by rw [← W.φγ_comm, x'.2 δ hδ]⟩, ?_⟩
        rw [hx', Phi_smul, hεφ, ← J_φ E ρ hφ]
      st_γ := by
        rintro A ⟨T, q, hq⟩ i x
        obtain ⟨x', hx'⟩ := ((hβ₀ A (τ i) T q hq).2 _).1 ⟨x, rfl⟩
        refine ((hβ₀ A (τ i) T q hq).2 _).2 ⟨⟨_, hΔγ T (W.resΓ g₀) x'⟩, ?_⟩
        rw [hx', hact T A q hq]
      γ_inj := fun A => Function.LeftInverse.injective (g := Act a A g₀⁻¹) fun y => by
        rw [← Act_mul a amul, inv_mul_cancel, Act_one a aone]
      γ_surj := by
        rintro A ⟨T, q, hq⟩ i y
        obtain ⟨y', hy'⟩ := ((hβ₀ A (τ i) T q hq).2 _).1 ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := ((hβ₀ A (τ i) T q hq).2 _).2 ⟨⟨_, hΔγ T (W.resΓ g₀⁻¹) y'⟩, rfl⟩
        refine ⟨x, ?_⟩
        rw [hx, hy', hact T A q hq, ← W.γD_mul, ← map_mul, mul_inv_cancel, map_one, W.γD_one]
      st_map := by
        rintro A A' f ⟨T, q, hq⟩ ⟨T', q', hq'⟩ hf i x
        obtain ⟨x', hx'⟩ := ((hβ₀ A (τ i) T q hq).2 _).1 ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := h.push hm hc hq hq' hf x'
        refine ((hβ₀ A' (τ i) T' q' hq').2 _).2 ⟨y, ?_⟩
        rw [hx', hy, map_smul]
      unit := fun i => by
        obtain ⟨q, hq, hq1⟩ := c4 W.one u₀ W.one_triv u2 u1
        refine ((hβ₀ (chr 1) (τ i) W.one q hq).2 _).2 ⟨u, ?_⟩
        rw [hJu, hq1, smul_tmul', smul_eq_mul, mul_one]
      fix := by
        rintro A ⟨T, q, hq⟩ y h1 h2 h3
        obtain ⟨t, rfl⟩ := fixed_tensor φ hfix y h1
        choose x hx using fun i => ((hβ₀ A (τ i) T q hq).2 _).1 (h3 i)
        have hy : (1 : Rk) ⊗ₜ[k] t = ∑ i, eps E ρ (τ i) • J E ρ T q (x i) := by
          simp only [← hx]
          rw [← Finset.sum_smul, hsum, one_smul]
        refine ⟨t, rfl, hden T A q hq t fun g hg => one_tmul_inj (Rk := Rk) ?_⟩
        have h4 : (1 : Rk) ⊗ₜ[k] A.ρ g t = Act a A g ((1 : Rk) ⊗ₜ[k] t) := by rw [Act_tmul, map_one]
        rw [h4]
        rcases hg with hg | hg
        · rw [hy, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hact T A q hq, (x i).2 _ hg]
        · refine Eq.trans ?_ h2
          rw [hy, map_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hact T A q hq, hact T A q hq, hg, hg₀] }
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := GlobalTheory.T.exists_exact_functor_phiGamma_of_frames R _ φ a g₀ _ _ _ hfr
  have hj : ∀ (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)) (i : ZMod n'),
      ∃ j : ↥(DΔ W T) →+ Vc k A.m, Onto T A q →
        ∀ x, β₀ A (τ i) (j x) = eps E ρ (τ i) • J E ρ T q x := by
    intro T A q i
    by_cases hq : Onto T A q
    · choose j hj using fun x : ↥(DΔ W T) => ((hβ₀ A (τ i) T q hq).2 _).2 ⟨x, rfl⟩
      refine ⟨AddMonoidHom.mk' j fun x y => (hβ₀ A (τ i) T q hq).1.1 ?_, fun _ => hj⟩
      rw [map_add, hj, hj, hj, AddSubgroup.coe_add, map_add, smul_add]
    · exact ⟨0, fun h => absurd h hq⟩
  choose j hj using hj
  have hinj : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → ∀ i, Function.Injective (β₀ A i) := fun T A q hq i => (hβ₀ A i T q hq).1.1
  have hsm : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → ∀ i (c : k⟦X⟧) x, β₀ A i (c • x) = κ (ι (c : k⸨X⸩)) • β₀ A i x := by
    intro T A q hq i c x
    rw [← algebraMap_smul k⸨X⸩ c x]
    exact (hβ₀ A i T q hq).1.2.1 _ x
  have hjs : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → ∀ i (b : LetA O n) (c : k⟦X⟧) (x y : ↥(DΔ W T)),
      ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) (b (τ i)) : k⟦X⟧) : k⸨X⸩) →
      (y : W.DD T) = b • (x : W.DD T) → j T A q i y = c • j T A q i x := by
    intro T A q hq i b c x y h1 h2
    apply hinj T A q hq
    rw [hsm T A q hq, hj T A q i hq, hj T A q i hq, h2, J_smulA, smul_smul, h.κ_A, h1, smul_smul, mul_comm]
  refine ⟨F, ⟨{
    ι_v := hv
    obj := fun T A q hq => by rw [F1]; exact ⟨T, q, hq⟩
    j := j
    j_surj := fun T A q hq i y => ?_
    j_smul := hjs
    j_φ := fun T A q hq i x y hy => hinj T A q hq (τ i) ?_
    j_γ := fun T A q hq i x y hy => hinj T A q hq (τ i) ?_
    j_ker := fun T A q hq T' f hf hk i x => ?_
    j_map := fun T A q T' A' q' hq hq' f g hg hfg i x y hy => hinj T' A' q' hq' (τ i) ?_
    j_unit := fun q hq x hx i => ?_ }⟩⟩
  · obtain ⟨x, hx⟩ := ((hβ₀ A (τ i) T q hq).2 _).1 ⟨y, rfl⟩
    exact ⟨x, hinj T A q hq (τ i) (by rw [hj T A q i hq, hx])⟩
  · rw [F2 A ⟨T, q, hq⟩, hj T A q i hq, hj T A q _ hq, hy, Phi_smul, hεφ, J_φ E ρ hφ]
  · rw [F3 A ⟨T, q, hq⟩, hj T A q i hq, hj T A q _ hq, hy, hact T A q hq, hg₀]
  · have h0 : j T A q i x = 0 ↔ eps E ρ (τ i) • J E ρ T q x = 0 := by
      rw [← hj T A q i hq, map_eq_zero_iff _ (hinj T A q hq (τ i))]
    rw [h0]
    constructor
    · obtain ⟨s, hs⟩ := (GlobalTheory.T.kernel_inverse_fibreProduct_lattices (G := G) (Qp := Qp) lam h.lam_ne hlam).2.1 T T' f hf (fun z hz =>
        (hk (lam • ⟨z, hz⟩)).1 (by rw [map_smul, ← algebraMap_smul k lam, hlam, zero_smul]))
      exact (GlobalTheory.T.finrank_and_kernel_of_letter_image_tensor W E ρ lam κ h T A.m q hq.1 T' f hk (τ i)).2 s hs x
    · rintro ⟨y, hy⟩
      have h1 := J_map E ρ f (0 : ↥T'.L.T →ₗ[O] (Fin A.m → k)) q 0
        (fun z z' e => (hk z').2 ⟨z, z.2, e.symm⟩) y
      rw [hy, J_smulA, LinearMap.baseChange_zero] at h1
      exact h1
  · rw [F4 A A' g ⟨T, q, hq⟩ ⟨T', q', hq'⟩ hg, hj T A q i hq, hj T' A' q' i hq', hy, J_map E ρ f q q' g hfg,
      map_smul]
  · obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (show (x : W.DD W.one) ∈
      Submodule.span (LetA O n) {(u : W.DD W.one)} by rw [← u4, hx]; exact Submodule.mem_span_singleton_self _)
    obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.1 (show (u : W.DD W.one) ∈
      Submodule.span (LetA O n) {(x : W.DD W.one)} by rw [← hx, u4]; exact Submodule.mem_span_singleton_self _)
    have hbb : b' * b = 1 := u5 _ _ (by rw [mul_smul, hb, hb', one_smul])
    have hbi : ∀ δ ∈ W.DelF, letγ (W.γ₀ δ) b = b := fun δ hδ => u5 _ _ (by
      have h1 := x.2 δ hδ
      rw [← hb, ← algebraMap_smul W.EE b, W.γD_smul, W.γE_ext, u.2 δ hδ, algebraMap_smul, algebraMap_smul] at h1
      exact h1)
    have hbi' : ∀ δ ∈ W.DelF, letγ (W.γ₀ δ) b' = b' := fun δ hδ => by
      have h1 := congrArg (letγ (n := n) (W.γ₀ δ)) hbb
      rw [map_mul, map_one, hbi δ hδ] at h1
      linear_combination b' * h1 - letγ (W.γ₀ δ) b' * hbb
    have hdesc : ∀ d : LetA O n, (∀ δ ∈ W.DelF, letγ (W.γ₀ δ) d = d) → ∃ c : k⟦X⟧,
        ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) (d (τ i)) : k⟦X⟧) : k⸨X⸩) := fun d hd' =>
      (hι.2.2.1 _).1 fun z hz => by
        have h1 := he (e.symm ⟨z, hz⟩) (d (τ i))
        rw [Equiv.apply_symm_apply] at h1
        rw [← h1]
        exact congrArg _ (congrFun (hd' _ (e.symm ⟨z, hz⟩).2) (τ i))
    obtain ⟨c, hc1⟩ := hdesc b hbi
    obtain ⟨c', hc1'⟩ := hdesc b' hbi'
    have h1 := hjs _ _ q hq i b c u x hc1 hb.symm
    have h2 := hjs _ _ q hq i b' c' x u hc1' hb'.symm
    obtain ⟨w, hw⟩ := hq.1 (fun _ => 1)
    obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 (show w ∈ Submodule.span O {u₀} by rw [u1]; trivial)
    have hκC : ∀ s : k, κ (ι ((PowerSeries.C s : k⟦X⟧) : k⸨X⸩)) = algebraMap k Rk s := fun s => hfr.κ_k s
    have h3 : F.unit i = (PowerSeries.C (algebraMap O k o) : k⟦X⟧) • j W.one (chr 1) q i u := by
      apply hinj _ _ q hq (τ i)
      rw [F5, hsm _ _ q hq, hj _ _ q i hq, hJu, hκC, ← hw, map_smul, ← algebraMap_smul k o, algebraMap_smul Rk,
        smul_tmul', smul_eq_mul, mul_one, tmul_smul]
    have h4 : j W.one (chr 1) q i u = (PowerSeries.C (q u₀ 0) : k⟦X⟧) • F.unit i := by
      apply hinj _ _ q hq (τ i)
      rw [hsm _ _ q hq, F5, hj _ _ q i hq, hJu, hκC, algebraMap_smul Rk,
        smul_tmul', smul_eq_mul, mul_one, ← tmul_smul]
      congr 1
      funext s
      rw [Subsingleton.elim s 0]; simp
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, h1, h4, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, h3, h2, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end GlobalTheory.RedFun
