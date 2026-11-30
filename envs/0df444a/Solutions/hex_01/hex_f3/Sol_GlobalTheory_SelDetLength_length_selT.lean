-- Prove2me | solution 1 for GlobalTheory.SelDetLength.length_selT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:46:24.859128+00:00
-- url     : https://prove2.me/submissions/a0bd9060-5973-4c33-91f7-a401e932b0ff

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Theorems.hex_ba.hex_e9.Thm_GlobalTheory_SelDetLength_trH_mk
import Theorems.hex_19.hex_be.Thm_GlobalTheory_SelDetLength_exists_mk
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_SelDetLength_trH_symm_smul
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_SelDetLength_trZ_symm_smul
import Theorems.hex_da.hex_e8.Thm_GlobalTheory_SelDetLength_trH_eq_smul
import Theorems.hex_1e.hex_f5.Thm_GlobalTheory_SelDetLength_exists_smul_cocycle
import Theorems.hex_4d.hex_bc.Thm_GlobalTheory_SelDetLength_trH_smul
import Theorems.hex_78.hex_09.Thm_GlobalTheory_SelDetLength_mem_selAll_iff
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_SelDetLength_mem_span_iff
import Theorems.hex_ac.hex_85.Thm_GlobalTheory_SelDetLength_length_eq_of_equiv
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_SelDetLength_trep_apply
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_SelDetLength_bk_le
import Theorems.hex_97.hex_19.Thm_GlobalTheory_SelDetLength_le_bk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_BKIntegralToRational_trep_apply
import Theorems.hex_b6.hex_5b.Thm_GlobalTheory_length_ker_matAct_kmod_eq_addVal_det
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.SelDetLength
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i) (k : ℕ)
variable (ψ : GE N →* (X.Ok i k)ˣ)
variable (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
set_option maxHeartbeats 1000000
namespace GlobalTheory.SelDetLength
theorem _root_.solution {Λ : Type} [CommRing Λ] [Algebra (X.O0 i) Λ] [Module Λ (KmodO (X.Ok i k))] (χ : Λ →+* X.Ok i k)
    (hχ : ∀ (c : Λ) (b : KmodO (X.Ok i k)), c • b = χ c • b) (hχ0 : ∀ c, χ (algebraMap (X.O0 i) Λ c) = phiK X i k c)
    (κ : GE N →* Λˣ) (hκ : ∀ g, χ (κ g : Λˣ) = (((ψ g)⁻¹ : (X.Ok i k)ˣ) : X.Ok i k))
    (hψ : TrivAbove ψ (X.l i)) (Q : Finset (PlE D.host)) {a : ℕ} (Φ : Matrix (Fin a) (Fin a) Λ)
    (e : ↥(LinearMap.ker (matAct (M := KmodO (X.Ok i k)) Φ)) ≃ₗ[Λ] ↥(selOn bkP i (Tgl i s) κ (KmodO (X.Ok i k)) Q))
    (he : ∀ (f : KmodO (X.Ok i k) →ₗ[Λ] KmodO (X.Ok i k))
      (x x' : ↥(LinearMap.ker (matAct (M := KmodO (X.Ok i k)) Φ)))
      (z z' : Z1 (repOn (Tgl i s) κ (KmodO (X.Ok i k)))),
      (∀ c, x'.1 c = f (x.1 c)) → (∀ g c, z'.1 g c = f (z.1 g c)) →
      (e x).1 = Submodule.Quotient.mk z → (e x').1 = Submodule.Quotient.mk z') :
    Module.length (X.Ok i k) (selT bkP i s k Q ψ) = IsDiscreteValuationRing.addVal (X.Ok i k) (χ Φ.det) := by
  have h : ∀ g m, repOn (Tgl i s) κ (KmodO (X.Ok i k)) g m = Trep i s k ψ g m := by
    intro g m
    funext c
    rw [trep_apply, ← hκ, ← hχ]
    simp only [← hχ0, ← hχ]
    rfl
  rw [RingHom.map_det, ← GlobalTheory.length_ker_matAct_kmod_eq_addVal_det]
  refine length_eq_of_equiv _ _ _ _ (trH _ _ h) e (fun x => ?_) (fun w => ?_) (fun t x x' hx => ?_)
  · rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine Eq.congr_left (funext fun c => ?_)
    simp [matAct, hχ]
  · refine mem_selAll_iff _ _ h _ _ _ _ _ (fun v hv y => ?_) w
    have hv' : v ∈ placesOver D.host.E (X.l i) := hv
    rw [le_antisymm (bk_le bkP i s k ψ v hv') (le_bk bkP i s k ψ v hv' (hψ v hv' _ (N.plOm.2 v))), bkOn, dif_pos hv']
    refine mem_span_iff _ χ (fun c x => trH_smul _ _ _ c (χ c) (fun m => funext fun j => hχ c (m j)) x) _ _ ?_ ?_ y
    · rintro _ ⟨z, c, y, b, hc, hy, hz, rfl⟩
      exact ⟨trZ _ _ (fun g m => h (Subgroup.subtype _ g) m) z, c, y, b, hc, hy,
        fun g j => (hz g j).trans (by rw [hχ, hχ0]), trH_mk _ _ _ z⟩
    · rintro t _ ⟨z, c, y, b, hc, hy, hz, rfl⟩
      refine ⟨(trZ _ _ (fun g m => h (Subgroup.subtype _ g) m)).symm (t • z), c, y, t • b, hc, hy, fun g j => ?_,
        trH_symm_smul _ _ _ t z⟩
      rw [hχ, hχ0, smul_comm, ← hz]
      exact congrFun (trZ_symm_smul _ _ _ t z g) j
  · have hex := exists_mk (repOn (Tgl i s) κ (KmodO (X.Ok i k))) (e x).1
    refine hex.elim fun z hz => ?_
    let f : KmodO (X.Ok i k) →ₗ[Λ] KmodO (X.Ok i k) :=
      { toFun := fun b => t • b
        map_add' := smul_add t
        map_smul' := fun c b => by rw [RingHom.id_apply, hχ, hχ, smul_comm] }
    refine (exists_smul_cocycle _ _ h t z).elim fun z' hz' => ?_
    have h1 : ∀ c, x'.1 c = f (x.1 c) := fun c => congrFun hx c
    have h2 : ∀ g c, z'.1 g c = f (z.1 g c) := fun g c => congrFun (hz' g) c
    exact trH_eq_smul _ _ h t _ _ z z' hz' hz (he f x x' z z' h1 h2 hz)
end GlobalTheory.SelDetLength
