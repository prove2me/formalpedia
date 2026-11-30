-- Prove2me | solution 1 for GlobalTheory.directSum_eq_zero_of_toModule_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:32.132061+00:00
-- url     : https://prove2.me/submissions/e97059b0-add7-4057-ade8-6f485e800c88

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {k G ι W : Type} [Field k] [Group G] [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [AddCommGroup W] [Module k W] (ρ : ∀ i, Representation k G (V i)) (σ : Representation k G W)
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hdis : ∀ i j, i ≠ j → ∀ φ : (ρ i).IntertwiningMap (ρ j), φ = 0)
    (Φ : (Representation.directSum ρ).IntertwiningMap σ)
    (hΦ : ∀ i (v : V i), Φ (DirectSum.lof k ι V i v) = 0 → v = 0) (s : Finset ι) :
    ∀ x : ⨁ i, V i, (∀ j, j ∉ s → x j = 0) → Φ x = 0 → x = 0 := by
  have hρ : ∀ g (x : ⨁ i, V i) j, (Representation.directSum ρ g x) j = ρ j g (x j) := by
    intro g x j
    rfl
  induction s using Finset.induction_on with
  | empty =>
    intro x hx _
    ext j
    exact hx j (Finset.notMem_empty j)
  | insert i t hi ih =>
    let K : Submodule k (⨁ i, V i) :=
      { carrier := {x | (∀ j, j ∉ insert i t → x j = 0) ∧ Φ x = 0}
        add_mem' := fun {a b} ha hb => ⟨fun j hj => by
          rw [DirectSum.add_apply, ha.1 j hj, hb.1 j hj, add_zero],
          by rw [map_add, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨fun j _ => rfl, map_zero Φ⟩
        smul_mem' := fun c a ha => ⟨fun j hj => by
          rw [DirectSum.smul_apply, ha.1 j hj, smul_zero],
          by rw [map_smul, ha.2, smul_zero]⟩ }
    have hK : ∀ g x, x ∈ K → Representation.directSum ρ g x ∈ K := by
      intro g x hx
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hρ, hx.1 j hj, map_zero]
      · rw [Φ.isIntertwining, hx.2, map_zero]
    have hz : ∀ x ∈ K, x i = 0 → x = 0 := by
      intro x hx h0
      refine ih x (fun j hj => ?_) hx.2
      by_cases hji : j = i
      · subst hji; exact h0
      · exact hx.1 j (by simp [hji, hj])
    let p : K →ₗ[k] V i := DirectSum.component k ι V i ∘ₗ K.subtype
    have hp : ∀ x : K, p x = x.1 i := fun x => rfl
    have hinj : Function.Injective p := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      exact Subtype.ext (hz x.1 x.2 hx)
    let R : Subrepresentation (ρ i) :=
      { toSubmodule := LinearMap.range p
        apply_mem_toSubmodule := by
          rintro g _ ⟨x, rfl⟩
          exact ⟨⟨_, hK g x.1 x.2⟩, rfl⟩ }
    intro x hx1 hx2
    have hx : x ∈ K := ⟨hx1, hx2⟩
    have := hirr i
    rcases eq_bot_or_eq_top R with hR | hR
    · apply hz x hx
      have : x i ∈ R.toSubmodule := ⟨⟨x, hx⟩, rfl⟩
      rw [hR] at this
      exact this
    · have hsurj : Function.Surjective p := by
        intro v
        have : v ∈ R.toSubmodule := by rw [hR]; trivial
        exact this
      let e := LinearEquiv.ofBijective p ⟨hinj, hsurj⟩
      have he : ∀ y : K, e.symm (y.1 i) = y := fun y => e.symm_apply_apply y
      have hoff : ∀ j, j ≠ i → x j = 0 := by
        intro j hj
        let ψ : (ρ i).IntertwiningMap (ρ j) :=
          LinearMap.intertwiningMap_of_isIntertwiningMap (ρ i) (ρ j)
            (DirectSum.component k ι V j ∘ₗ K.subtype ∘ₗ e.symm.toLinearMap) (by
              intro g v
              obtain ⟨y, rfl⟩ := hsurj v
              have h1 := he ⟨_, hK g y.1 y.2⟩
              have h2 := he y
              change ((e.symm (ρ i g (y.1 i)) : K) : ⨁ i, V i) j
                = ρ j g (((e.symm (y.1 i) : K) : ⨁ i, V i) j)
              rw [h2, ← hρ, h1]
              rfl)
        have h0 : ψ = 0 := hdis i j (Ne.symm hj) ψ
        have h3 : ψ (x i) = x j := by
          change ((e.symm (x i) : K) : ⨁ i, V i) j = x j
          rw [he ⟨x, hx⟩]
        rw [← h3, h0]
        rfl
      have hxe : x = DirectSum.lof k ι V i (x i) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [DirectSum.lof_eq_of]
        · rw [hoff j hj, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
      apply hz x hx
      apply hΦ
      rw [← hxe]
      exact hx2
end GlobalTheory
