-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:03.20272+00:00
-- url     : https://prove2.me/submissions/0744b328-9077-47b5-8eac-fca0bde29707

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_53.hex_fa.Thm_GlobalTheory_BKReal_OfCrystal_isDVR
import Theorems.hex_9a.hex_8e.Thm_GlobalTheory_BKReal_OfCrystal_exists_dual_pair
import Theorems.hex_b7.hex_3b.Thm_GlobalTheory_BKReal_OfCrystal_exists_basis_of_dual_pairs
import Theorems.hex_da.hex_2e.Thm_GlobalTheory_BKReal_OfCrystal_iR_toAc
import Theorems.hex_59.hex_f4.Thm_GlobalTheory_BKReal_OfCrystal_iR_injective
import Theorems.hex_8f.hex_70.Thm_GlobalTheory_BKReal_OfCrystal_iR_apply
import Theorems.hex_65.hex_d4.Thm_GlobalTheory_BKReal_OfCrystal_ev_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_77.hex_8f.Thm_GlobalTheory_BKReal_glue_const
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_4e.hex_58.Thm_GlobalTheory_free_of_X_regular_of_quotient_torsionFree
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (OW l O) V] [Module (WCb l) V]
    (hW : ∀ (w : WCb l) (x : V), w • x = ((1 : O) ⊗ₜ[ℤ_[l]] w) • x) {n q : ℕ}
    (v : Module.Basis (Fin n) (OW l O) V) (c : Module.Basis (Fin q) (WCb l) V) (N : AddSubgroup V)
    (hN : ∀ x, x ∈ N ↔ ∃ s : Fin q → (Wq l a)⟦X⟧, x = ∑ i, inclW l (ϖ.ev a (s i)) • c i)
    (hs : ∀ f, ∀ x ∈ N, iR K t ϖ f • x ∈ N) :
    ∃ b : Module.Basis (Fin n) (OW l O) V, (∀ j, b j ∈ N) ∧
      ∀ x ∈ N, ∀ j, ∃ f, b.repr x j = iR K t ϖ f := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[l] K).injective
  have : IsDomain O := Function.Injective.isDomain (algebraMap O K) IsUnitBall.inj
  have := isDVR l O K
  let g : O⟦X⟧ →+* OW l O := ((inclO l O).comp (ϖ.evO O)).toRingHom
  have hg : ∀ f, g f = iR K t ϖ fun _ => equivA O K f := fun f =>
    congrArg (inclO l O) ((glue_const _ _ _).trans (ϖ.iA_equivA O K f)).symm
  have hg' : ∀ f, g f = inclO l O (ϖ.iA O K (equivA O K f)) := fun f =>
    congrArg (inclO l O) (ϖ.iA_equivA O K f).symm
  let ε := idem (constW t)
  have hε : ∀ τ, ε τ = iR K t ϖ (Pi.single τ 1) := fun τ => by
    rw [iR_apply, Finset.sum_eq_single τ (fun σ _ h => by simp [h]) (by simp)]
    simp [ε]
  have hεi : ∀ τ f, ε τ * iR K t ϖ f = ε τ * g ((equivA O K).symm (f τ)) := fun τ f => by
    rw [iR_apply, idem_mul_sum, hg', AlgEquiv.apply_symm_apply]
  have hεN : ∀ τ, ∀ x ∈ N, ε τ • x ∈ N := fun τ x hx => hε τ ▸ hs _ x hx
  have hgN : ∀ f, ∀ x ∈ N, g f • x ∈ N := fun f x hx => hg f ▸ hs _ x hx
  have hX : g X = (1 : O) ⊗ₜ[ℤ_[l]] inclW l (ϖ.ev a X) := by
    rw [PiSys.ev_X]
    exact congrArg (inclO l O) (ϖ.evO_X O)
  have hXu : IsUnit (g X) := by
    rw [hX, PiSys.ev_X]
    exact ϖ.isUnit_inclO_teichR O
  have hψ : ∀ τ s, ∃ f, ε τ * ((1 : O) ⊗ₜ[ℤ_[l]] inclW l (ϖ.ev a s)) = ε τ * g f := fun τ s =>
    ⟨_, by rw [← iR_toAc K t, hεi]⟩
  have htf : ∀ (k : ℕ), ∀ x ∈ N, ∀ y ∈ N, (l : OW l O) ^ k • x = g X • y → ∃ z ∈ N, x = g X • z := by
    intro k x hx y hy h
    obtain ⟨s, rfl⟩ := (hN x).1 hx
    obtain ⟨s', rfl⟩ := (hN y).1 hy
    have h0 : (l : OW l O) ^ k = (1 : O) ⊗ₜ[ℤ_[l]] inclW l (ϖ.ev a (l ^ k)) := by
      rw [← iR_toAc K t, map_pow, map_pow, map_natCast, map_natCast]
    rw [hX, h0, ← hW, ← hW] at h
    simp only [Finset.smul_sum, smul_smul, ← map_mul] at h
    have h1 : ∀ i, ∃ r, s i = X * r := fun i => by
      have h2 := congrArg (c.repr · i) h
      simp only [c.repr_sum_self] at h2
      have h3 := congrArg constantCoeff (ev_injective ϖ t K h2)
      rw [map_mul, map_mul, constantCoeff_X, zero_mul, map_pow, map_natCast] at h3
      exact X_dvd_iff.2 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (WittVector.p_nonzero l _)))
    choose r hr using h1
    refine ⟨_, (hN _).2 ⟨r, rfl⟩, ?_⟩
    rw [hX, ← hW]
    simp only [Finset.smul_sum, smul_smul, ← map_mul, hr]
  obtain ⟨b, hb, hb'⟩ := exists_basis_of_dual_pairs g ε (idem_mul_self (constW t))
    (fun _ _ => idem_mul_of_ne (constW t)) (sum_idem (constW t)) (fun τ m m' h => by
      rw [hε, ← map_nsmul, ← map_nsmul] at h
      have h1 := congrArg (fun f : ZMod a → A O K => constantCoeff (f τ : K⟦X⟧)) (iR_injective K t ϖ h)
      simpa using h1) v N hεN fun τ => by
    letI : Module O⟦X⟧ V := Module.compHom V g
    let M : Submodule O⟦X⟧ V :=
      { carrier := {x | x ∈ N ∧ ε τ • x = x}
        add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by rw [smul_add, hx.2, hy.2]⟩
        zero_mem' := ⟨zero_mem _, smul_zero _⟩
        smul_mem' := fun f x hx => ⟨hgN f x hx.1, by
          change ε τ • g f • x = g f • x
          rw [smul_comm, hx.2]⟩ }
    have hm : ∀ x ∈ N, ε τ • x ∈ M := fun x hx => ⟨hεN τ x hx, by rw [smul_smul, idem_mul_self]⟩
    have hc : ∀ i, c i ∈ N := fun i => (hN _).2 ⟨Pi.single i 1, by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp⟩
    have : Module.Finite O⟦X⟧ M := by
      refine Module.Finite.iff_fg.2 ⟨Finset.univ.image fun i => ε τ • c i, le_antisymm ?_ fun x hx => ?_⟩
      · rw [Submodule.span_le, Finset.coe_image]
        rintro _ ⟨i, -, rfl⟩
        exact hm _ (hc i)
      · obtain ⟨s, hs⟩ := (hN x).1 hx.1
        rw [← hx.2, hs, Finset.smul_sum]
        refine sum_mem fun i _ => ?_
        obtain ⟨f, hf⟩ := hψ τ (s i)
        rw [hW, smul_smul, hf, mul_comm, mul_smul]
        exact Submodule.smul_mem _ f (Submodule.subset_span (by simp))
    have : Module.Free O⟦X⟧ M := free_of_X_regular_of_quotient_torsionFree O M
      (fun x hx => Subtype.ext (hXu.smul_eq_zero.1 (congrArg Subtype.val hx))) fun o x ho hy => by
        obtain ⟨y, hy⟩ := hy
        obtain ⟨k, o', h⟩ := exists_pow_mul_mem (O := O) l (algebraMap O K o)⁻¹
        have h1 : (l : O) ^ k = o' * o := IsUnitBall.inj (K := K) (by
          rw [map_mul, ← h, map_pow, map_natCast, inv_mul_cancel_right₀
            fun h0 => ho (IsUnitBall.inj (K := K) (h0.trans (map_zero _).symm))])
        have h2 : g (C o) • (x : V) = g X • (y : V) := congrArg Subtype.val hy
        obtain ⟨z, hz, h3⟩ := htf k x x.2.1 _ (hgN (C o') _ y.2.1) (by
          rw [smul_comm, ← h2, smul_smul, ← map_mul, ← map_mul, ← h1, map_pow, map_pow, map_natCast,
            map_natCast])
        refine ⟨⟨_, hm z hz⟩, Subtype.ext ?_⟩
        change (x : V) = g X • ε τ • z
        rw [smul_comm, ← h3, x.2.2]
    refine ⟨_, exists_dual_pair (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] OW l O).toRingHom g hW
      (fun _ _ => rfl) ((inclW l).comp (ϖ.ev a)) c (ε τ) (idem_mul_self (constW t) τ) N hN (hεN τ) (hψ τ)
      (fun p h0 h1 h2 r => ?_) hgN M (fun _ => Iff.rfl) (Module.finBasis O⟦X⟧ M)⟩
    induction r using TensorProduct.induction_on with
    | zero => exact h0
    | tmul o w =>
      convert h1 w (C o)
      rw [show g (C o) = o ⊗ₜ 1 from ((inclO l O).comp (ϖ.evO O)).commutes o]
      simp
    | add x y hx hy => exact h2 _ _ hx hy
  refine ⟨b, hb, fun x hx j => ?_⟩
  obtain ⟨f, hf⟩ := hb' x hx j
  exact ⟨fun τ => equivA O K (f τ), by simp only [hf, iR_apply, hg', ε]⟩
end GlobalTheory.BKReal.OfCrystal
