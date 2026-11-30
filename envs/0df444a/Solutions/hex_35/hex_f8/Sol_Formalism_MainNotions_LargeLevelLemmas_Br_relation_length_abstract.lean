-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.relation_length_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:25:48.411448+00:00
-- url     : https://prove2.me/submissions/3d67de28-703d-4996-8635-fff1b8fdf269

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_50.hex_6e.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_len_ker_le
import Theorems.hex_fb.hex_5e.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_valuation_eq_length
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f5.hex_66.Thm_Formalism_NG_descent
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_b2.hex_14.Thm_Formalism_NG_vccSpan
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
  (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
include hint
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (T : Subalgebra O (X → O)) (T' : Subalgebra O (X' → O)) (Z : Set X) (p : X' → X)
    (q : ℕ) (b : Fin q → X' → O)
    (hspan : ∀ f' ∈ T', ∃ a : Fin q → (X → O), (∀ k, a k ∈ T) ∧ f' = ∑ k, (a k ∘ p) * b k)
    (hinj : ∀ x ∉ Z, ∀ a : Fin q → O, (∀ x', p x' = x → ∑ k, a k * b k x' = 0) → a = 0)
    (hsurj : Function.Surjective ψρ) (g : ℕ)
    (hcard : ((g * (r + t) : ℕ) : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField O))
    (hdet : ∀ Θ : Matrix (Fin g) (Fin g) A,
      (fun x' => (bigMat (fun a : A => (a : X' → Matrix n n O) x') Θ).det) ∈ T')
    (Rel : Submodule O (Fin g → A)) (hfg : Rel.FG)
    (hmul : ∀ a : A, ∀ θ ∈ Rel, (fun j => a * θ j) ∈ Rel)
    (hne : ∀ x', p x' ∉ Z → ∃ v : Fin g → n → FractionRing O, v ≠ 0 ∧
      ∀ θ ∈ Rel, ∑ j, ((θ j : X' → Matrix n n O) x').map (algebraMap O (FractionRing O)) *ᵥ v j = 0)
    {Qρ Qχ : Type} [AddCommGroup Qρ] [Module O Qρ] [AddCommGroup Qχ] [Module O Qχ]
    (κρ : (Fin r → KO O) →ₗ[O] Qρ) (hκρ : Function.Injective κρ)
    (actρ : Matrix (Fin r) (Fin r) O → Qρ →ₗ[O] Qρ)
    (hactρ : ∀ B v, actρ B (κρ v) = κρ (relMap O (KO O) B v))
    (Hρ : Submodule O (Fin g → Qρ))
    (hHρ : ∀ w : Fin g → Qρ, (∀ θ ∈ Rel, ∑ j, actρ (ψρ (θ j)) (w j) = 0) → w ∈ Hρ)
    (κχ : (Unit → KO O) →ₗ[O] Qχ) (hκχ : Function.Injective κχ)
    (Hχ : Fin t → Submodule O (Fin g → Qχ))
    (hHχ : ∀ c (w : Fin g → Qχ), (∀ θ ∈ Rel, ∑ j, ψχ c (θ j) • w j = 0) → w ∈ Hχ c) :
    vcc T Z (p π') ≤ Module.length O Hρ + ∑ c, Module.length O (Hχ c) := by
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let P : Matrix (Fin m) (Fin g) A := Matrix.of s
  have hsP : Submodule.span O (Set.range (fun k => P k)) = Rel := hs
  obtain ⟨C, hC⟩ := det_valuation_eq_length A π' e ψρ ψχ hint hsurj g m hcard P
  have hsmem : ∀ k, s k ∈ Rel := fun k => hs ▸ Submodule.subset_span ⟨k, rfl⟩
  have hrow : ∀ a, (fun j => (C * P) a j) ∈ Rel := by
    intro a
    have h : (fun j => (C * P) a j) = ∑ k, fun j => C a k * s k j := by
      funext j
      simp [Matrix.mul_apply, P]
    rw [h]
    exact Submodule.sum_mem _ fun k _ => hmul _ _ (hsmem k)
  have hvan : ∀ x', p x' ∉ Z →
      (bigMat (fun a : A => (a : X' → Matrix n n O) x') (C * P)).det = 0 := by
    intro x' hx'
    obtain ⟨v, hv0, hv⟩ := hne x' hx'
    apply IsFractionRing.injective O (FractionRing O)
    rw [RingHom.map_det, map_zero]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun qb => v qb.1 qb.2, ?_, ?_⟩
    · intro h
      apply hv0
      funext j c
      exact congrFun h (j, c)
    · funext ⟨a, c⟩
      have h := congrFun (hv _ (hrow a)) c
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h
      simpa [Matrix.mulVec, dotProduct, bigMat, Fintype.sum_prod_type] using h
  have h1 := vccSpan O X T Z (p π') _
    (descent O X X' T T' Z p q b hspan hinj _ (hdet (C * P)) hvan π')
  rw [hC] at h1
  refine h1.trans (add_le_add ?_ (Finset.sum_le_sum fun c _ => ?_))
  · exact len_ker_le (homρ A π' e ψρ ψχ hint).toLinearMap κρ hκρ actρ hactρ P Hρ
      (fun w hw => hHρ w (fun θ hθ => hw θ (hsP ▸ hθ)))
  · refine len_ker_le (homχ A π' e ψρ ψχ hint c).toLinearMap κχ hκχ
      (fun B => B () () • LinearMap.id) ?_ P (Hχ c)
      (fun w hw => hHχ c w (fun θ hθ => hw θ (hsP ▸ hθ)))
    intro B v
    have h : relMap O (KO O) B v = B () () • v := by
      funext x
      simp [relMap]
    rw [h, map_smul]
    rfl
end Formalism.MainNotions.LargeLevelLemmas.Br
