-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharAllCoef.cls_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:04:29.048257+00:00
-- url     : https://prove2.me/submissions/74d35ce8-99cd-4721-8040-c9eee69e49ef

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
import Theorems.hex_e1.hex_fb.Thm_GlobalTheory_TopSteps_CharAllCoef_exists_mapH1_eq
import Theorems.hex_97.hex_8b.Thm_GlobalTheory_TopSteps_CharAllCoef_exists_res_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef
variable {O G : Type} [CommRing O] [Group G] [TopologicalSpace G]
namespace GlobalTheory.TopSteps.CharAllCoef
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {lam : O} (hl : Irreducible lam)
    {M : Type} [AddCommGroup M] [Module O M] [Module.Flat O M] (W : Representation O G M) (χ : G →* Oˣ)
    (cls : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H1 (twCoef W χ X) ⊤))
    (hlc : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X] (m : M ⊗[O] X),
      IsLocallyConstant fun g => twCoef W χ X g m)
    (h0 : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], 0 ∈ cls X)
    (hmap : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X]
      (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X') (c : H1 (twCoef W χ X) ⊤),
      (c ∈ cls X → coefH1 W χ f c ∈ cls X') ∧ (Function.Injective f → coefH1 W χ f c ∈ cls X' → c ∈ cls X))
    (hres : ∀ (s : ℕ) (c : Fin s → H1 (twCoef W χ (O ⧸ Ideal.span {lam})) ⊤),
      (∀ a, c a ∈ cls (O ⧸ Ideal.span {lam})) → IndepMod lam c → s ≤ 0)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : cls X = {0} := by
  have hk : ∀ c ∈ cls (O ⧸ Ideal.span {lam}), c = 0 := by
    intro c hc
    by_contra hne
    have := hres 1 (fun _ => c) (fun _ => hc) (by
      intro x hx a
      rw [Fin.sum_univ_one] at hx
      rw [Subsingleton.elim a 0, ← Ideal.mem_span_singleton, ← hl.maximalIdeal_eq]
      intro hu
      exact hne (hu.smul_eq_zero.mp hx))
    omega
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨h0 X, ?_⟩
  generalize hn : Nat.card X = n
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    intro c hc
    rcases subsingleton_or_nontrivial X with hX | hX
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have : z = 0 := Subtype.ext (funext fun g => Subsingleton.elim _ _)
      rw [this, Submodule.Quotient.mk_zero]
    · obtain ⟨f, hfi, hf0⟩ := exists_res_inj hl X
      haveI : Finite (O ⧸ Ideal.span {lam}) := Finite.of_injective f hfi
      haveI : Finite (X ⧸ LinearMap.range f) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
      have hlt : Nat.card (X ⧸ LinearMap.range f) < n := by
        rw [← hn, Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)]
        haveI : Nontrivial (LinearMap.range f) :=
          Submodule.nontrivial_iff_ne_bot.mpr (fun h => hf0 (LinearMap.range_eq_bot.mp h))
        have h1 : 1 < Nat.card (LinearMap.range f) := Finite.one_lt_card
        have h2 : 0 < Nat.card (X ⧸ LinearMap.range f) := Nat.card_pos
        nlinarith
      have hq := ih _ hlt (X ⧸ LinearMap.range f) rfl _
        ((hmap X _ (LinearMap.range f).mkQ c).1 hc)
      obtain ⟨c₀, hc₀⟩ := exists_mapH1_eq (π' := twCoef W χ (O ⧸ Ideal.span {lam})) (f.lTensor M)
        (fun g m => by
          induction m using TensorProduct.induction_on with
          | zero => simp
          | tmul a x => simp [coefRep_tmul]
          | add a b ha hb => simp only [map_add, ha, hb])
        ((LinearMap.range f).mkQ.lTensor M) _
        (Module.Flat.lTensor_preserves_injective_linearMap f hfi)
        (LinearMap.lTensor_surjective M (Submodule.mkQ_surjective _))
        (lTensor_exact M (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _))
        (hlc X) c hq
      have hc₀' : coefH1 W χ f c₀ = c := hc₀
      have := hk c₀ ((hmap _ X f c₀).2 hfi (hc₀' ▸ hc))
      rw [← hc₀', this, map_zero]
end GlobalTheory.TopSteps.CharAllCoef
