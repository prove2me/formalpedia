-- Prove2me | solution 1 for GlobalTheory.LocGL.embeds_detRep_segment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:12:59.724611+00:00
-- url     : https://prove2.me/submissions/d4de6bc5-ff3c-4a24-b4d7-d2fc3d45238c

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_8f.hex_05.Thm_GlobalTheory_LocGL_IrrGL_tw_ofChar
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_74.hex_05.Thm_GlobalTheory_SmGL_modExp_fin
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Invariance
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
end Invariance
namespace IrrGL
end IrrGL
section Support
variable {n : Type} [Fintype n] [DecidableEq n] {π : Representation ℂ (GL n k) V} {s : Multiset (IrrGL k)}
end Support
end GlobalTheory.LocGL
namespace GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SmGL.Segment
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N h : ℕ}
section Equiv
variable {π : Representation ℂ (GL (Fin N) k) V} {σ : Representation ℂ (GL (Fin N) k) W} {Δ : Segment k}
  {𝔪 : Multiset (Segment k)}
end Equiv
private theorem rep_apply_eq_det_smul_of_eq_ofChar {ψ : kˣ →* ℂˣ} (hψ : IsSmoothChar ψ) (y : IrrGL k) (hy : y = IrrGL.ofChar ψ hψ)
    (g : GL (Fin y.1) k) (w : y.2.rep.V) : y.rep g w = (ψ (GeneralLinearGroup.det g) : ℂ) • w := by
  subst hy
  obtain ⟨φ⟩ := IrrRep.nonempty_equiv_rep (IrrRep.det (Fin 1) ψ hψ)
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g w
  have h2 : φ ((ψ (GeneralLinearGroup.det g) : ℂ) • w) = ((ψ (GeneralLinearGroup.det g) : ℂ)) • φ w := map_smul φ _ w
  apply EquivLike.injective φ
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact (ofChar_apply (detChar (Fin 1) ψ) g (φ w)).trans rfl
end GlobalTheory.LocGL
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N h : ℕ}
namespace GlobalTheory.LocGL
theorem _root_.solution {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) {l : ℕ} (hl : 0 < l)
    (hd : ∑ a, ((Segment.ofChar χ hχ l hl).term a).1 = N) :
    Embeds (detRep (Fin N) (χ * absPow k (((l : ℂ) - 1) / 2))) (prodIrr (Segment.ofChar χ hχ l hl).term hd) := by
  classical
  let x := (Segment.ofChar χ hχ l hl).term
  let e := stdBlocks (fun a => (x a).1) hd
  have hxa : ∀ a, x a = IrrGL.ofChar (χ * absPow k ((a : ℕ) : ℂ)) (hχ.mul (isSmoothChar_absPow _)) := fun a =>
    IrrGL.tw_ofChar χ _ hχ (isSmoothChar_absPow _)
  have hact : ∀ a (g : GL (Fin (x a).1) k) (w : (x a).2.rep.V),
      (x a).rep g w = ((χ * absPow k ((a : ℕ) : ℂ)) (GeneralLinearGroup.det g) : ℂ) • w := fun a g w =>
    rep_apply_eq_det_smul_of_eq_ofChar _ (x a) (hxa a) g w
  have hw : ∀ a, ∃ w : (x a).2.rep.V, w ≠ 0 := fun a => by
    haveI := nontrivial_of_irreducible (x a).2.rep.irr
    exact exists_ne 0
  choose w hw using hw
  have ht0ne : PiTensorProduct.tprod ℂ w ≠ 0 := by
    have hφ : ∀ a, ∃ φ : Module.Dual ℂ (x a).2.rep.V, φ (w a) ≠ 0 := fun a => by
      by_contra h
      push_neg at h
      exact hw a ((Module.forall_dual_apply_eq_zero_iff ℂ (w a)).1 h)
    choose φ hφ using hφ
    intro h0
    have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin (Segment.ofChar χ hχ l hl).len) ℂ).compLinearMap φ)) h0
    rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply] at h1
    exact Finset.prod_ne_zero_iff.2 (fun a _ => hφ a) h1
  have hρ : ∀ M : Levi k (fun a => Fin (x a).1), piTensor (fun a => (x a).rep) M (PiTensorProduct.tprod ℂ w) =
      (∏ a : Fin (Segment.ofChar χ hχ l hl).len, ((χ * absPow k ((a : ℕ) : ℂ)) (GeneralLinearGroup.det (M a)) : ℂ)) • PiTensorProduct.tprod ℂ w := by
    intro M
    rw [piTensor_tprod]
    simp only [hact]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _
  have hscal : ∀ p : parab k e,
      (((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det (p : GL (Fin N) k)) : ℂˣ) : ℂ) =
      (deltaHalf k (fun a => Fin (x a).1) (leviProj k e p) : ℂ) *
        ∏ a : Fin (Segment.ofChar χ hχ l hl).len, ((χ * absPow k ((a : ℕ) : ℂ)) (GeneralLinearGroup.det (leviProj k e p a)) : ℂ) := by
    intro p
    rw [det_parab k e p, map_prod, Units.coe_prod, deltaHalf_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hme : ((modExp (fun b => Fin (x b).1) a : ℤ) : ℂ) / 2 + ((a : ℕ) : ℂ) = ((l : ℂ) - 1) / 2 := by
      rw [modExp_fin (fun b => Fin (x b).1) (fun i => Fintype.card_fin 1) a]
      have hlen : (((Segment.ofChar χ hχ l hl).len : ℕ) : ℂ) = (l : ℂ) := rfl
      push_cast
      rw [hlen]
      ring
    rw [← hme, absPow_add]
    simp only [MonoidHom.mul_apply, Units.val_mul]
    ring
  let σ' := (twist (piTensor fun a => (x a).rep) (deltaHalf k fun a => Fin (x a).1)).comp (leviProj k e)
  let F0 : indSpace (parab k e) σ' := ⟨fun g =>
      (((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • PiTensorProduct.tprod ℂ w,
    fun p g => by
      simp only [σ', MonoidHom.comp_apply, twist_apply, map_smul, hρ, smul_smul]
      rw [map_mul, map_mul, Units.val_mul, hscal p]
      congr 1
      ring⟩
  have hind : ∀ g : GL (Fin N) k, ind (parab k e) σ' g F0 =
      (((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • F0 := by
    intro g
    apply Subtype.ext
    funext y
    show (((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det (y * g)) : ℂˣ) : ℂ) • PiTensorProduct.tprod ℂ w =
      (((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) •
        ((((χ * absPow k (((l : ℂ) - 1) / 2)) (GeneralLinearGroup.det y) : ℂˣ) : ℂ) • PiTensorProduct.tprod ℂ w)
    rw [map_mul, map_mul, Units.val_mul, smul_smul, mul_comm]
  have hF0ne : F0 ≠ 0 := fun h => ht0ne (by
    have h1 := congrArg (fun f : indSpace (parab k e) σ' => f.1 1) h
    simpa [F0] using h1)
  have hsm : F0 ∈ smoothPart (ind (parab k e) σ') := by
    show IsOpen {g | ind (parab k e) σ' g F0 = F0}
    have hset : {g | ind (parab k e) σ' g F0 = F0} =
        ((detChar (Fin N) (χ * absPow k (((l : ℂ) - 1) / 2))).ker : Set (GL (Fin N) k)) := by
      ext g
      simp only [Set.mem_setOf_eq, SetLike.mem_coe, MonoidHom.mem_ker, hind, detChar_apply]
      constructor
      · intro h
        exact Units.val_eq_one.1 (smul_left_injective ℂ hF0ne (h.trans (one_smul ℂ F0).symm))
      · intro h
        rw [h, Units.val_one, one_smul]
    rw [hset]
    exact (hχ.mul (isSmoothChar_absPow _)).detChar
  let F0' : IndSp e (piTensor fun a => (x a).rep) := ⟨F0, hsm⟩
  let Φ : (detRep (Fin N) (χ * absPow k (((l : ℂ) - 1) / 2))).IntertwiningMap (prodIrr x hd) :=
    ⟨LinearMap.toSpanSingleton ℂ _ F0', fun g => LinearMap.ext fun z => by
      apply Subtype.ext
      change (detRep (Fin N) (χ * absPow k (((l : ℂ) - 1) / 2)) g z) • F0 = ind (parab k e) σ' g (z • F0)
      rw [map_smul, hind, smul_smul]
      congr 1
      simp only [detRep, ofChar_apply, detChar_apply]
      ring⟩
  refine ⟨Φ, fun z z' h => ?_⟩
  have h2 : z • F0 = z' • F0 := congrArg Subtype.val (show z • F0' = z' • F0' from h)
  exact smul_left_injective ℂ hF0ne h2
end GlobalTheory.LocGL
