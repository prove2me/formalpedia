-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:25:44.056539+00:00
-- url     : https://prove2.me/submissions/64487d1e-3b5e-4c6d-9fad-cee77c688bc9

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Theorems.hex_6e.hex_75.Thm_GlobalTheory_DualSide_contAction_twDual
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_DualSide_finite_TDual
import Theorems.hex_10.hex_1a.Thm_GlobalTheory_TameQuot_cup_product_class_eq_zero_iff
import Theorems.hex_22.hex_cc.Thm_GlobalTheory_ZModDual_card_dual_eq
import Theorems.hex_32.hex_a8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_bijective_compr__1be47b6590bd
import Theorems.hex_ba.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_H1ur_dd1f439ce395
import Theorems.hex_bb.hex_03.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1
import Theorems.hex_3a.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed
import Theorems.hex_4e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_mk_mem_H1ur_79b8d11a53b2
import Theorems.hex_3a.hex_d7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_nsmul_eq_zero__686d4358bc0a
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {n : ℕ} [NeZero n] {D M : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [AddCommGroup M] [Module (ZMod n) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
theorem solution (χ : D →* (ZMod n)ˣ) (hχ : ContAction (charRep χ))
    (rho : Representation (ZMod n) D M) (hrho : ContAction rho) (I : Subgroup D) (φ : D)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hdeg : ∀ N : ℕ, 0 < N → ∃ d : D →* Multiplicative (ZMod N), IsOpen (d.ker : Set D) ∧
      (∀ σ ∈ I, d σ = 1) ∧ d φ = Multiplicative.ofAdd 1)
    (hχI : ∀ σ ∈ I, χ σ = 1) (hI : ∀ σ ∈ I, rho σ = 1)
    (f1 : Finite (H1 rho)) (f1' : Finite (H1 (twDual χ rho)))
    (inv : H2 (charRep χ) ≃ₗ[ZMod n] ZMod n)
    (hb : Function.Bijective (cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id)))
    (hb' : Function.Bijective (cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id)).flip)
    (h20 : Function.Bijective (cup20 χ rho (MonoidHom.id _)))
    (hE : Nat.card (H1 rho) = Nat.card (H0 rho) * Nat.card (H2 rho)) :
    (∀ x : H1 rho, x ∈ H1ur rho I ↔ ∀ y ∈ H1ur (twDual χ rho) I,
      cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id) y x = 0) ∧
    (∀ y : H1 (twDual χ rho), y ∈ H1ur (twDual χ rho) I ↔ ∀ x ∈ H1ur rho I,
      cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id) y x = 0) := by
  have fT : Finite (TDual (ZMod n) M) := GlobalTheory.DualSide.finite_TDual
  have hcT : ContAction (twDual χ rho) := GlobalTheory.DualSide.contAction_twDual hχ hrho
  have hIT : ∀ σ ∈ I, twDual χ rho σ = 1 := fun σ hσ => by
    have hinv : rho σ⁻¹ = 1 := hI _ (I.inv_mem hσ)
    refine LinearMap.ext fun f => TDual.ext fun m => ?_
    simp [twDual_apply, hχI σ hσ, hinv]
  have hIP : ∀ σ ∈ I, charRep χ σ = 1 := fun σ hσ => by
    refine LinearMap.ext fun x => ?_
    simp [charRep_apply, hχI σ hσ]
  have cU := card_H1ur (n := n) (NeZero.pos n) nsmul_eq_zero' hrho hgen hdeg hI
  have cV := card_H1ur (n := n) (NeZero.pos n) nsmul_eq_zero' hcT hgen hdeg hIT
  have c2 : Nat.card (H2 rho) = Nat.card (H0 (twDual χ rho)) := by
    have e1 := Nat.card_eq_of_bijective _ h20
    have e2 := Nat.card_congr (LinearEquiv.congrRight (M := H0 (twDual χ rho)) inv).toEquiv
    exact e1.trans (e2.trans (GlobalTheory.ZModDual.card_dual_eq n _))
  let C := cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id)
  let B := C.compr₂ inv.toLinearMap
  have hB : Function.Bijective B := bijective_compr₂ C inv hb
  have hB' : Function.Bijective B.flip := bijective_compr₂ C.flip inv hb'
  have hz : ∀ y ∈ H1ur (twDual χ rho) I, ∀ x ∈ H1ur rho I, C y x = 0 := by
    intro y hy x hx
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (GlobalTheory.TameQuot.cup_product_class_eq_zero_iff _ _ _ _ _ _ _ _ _).2 ?_
    exact exists_cochain (φ := φ) (I := I) evalPair.flip (fun g y x => evalPair_equiv χ rho g x y)
      (NeZero.pos n) nsmul_eq_zero' nsmul_eq_zero' nsmul_eq_zero' hcT hrho hχ hgen hdeg hIT hI hIP
      y' x' ((mk_mem_H1ur hIT y').1 hy) ((mk_mem_H1ur hI x').1 hx)
  have h := exact_annihilators n B hB hB' (H1ur rho I) (H1ur (twDual χ rho) I)
    (fun y hy x hx => by
      show inv (C y x) = 0
      rw [hz y hy x hx, map_zero]) (by
      show Nat.card (H1ur rho I) * Nat.card (H1ur (twDual χ rho) I) = Nat.card (H1 rho)
      rw [cU, cV, hE, c2])
  exact ⟨fun x => (h.1 x).trans (forall₂_congr fun _ _ => inv.map_eq_zero_iff),
    fun y => (h.2 y).trans (forall₂_congr fun _ _ => inv.map_eq_zero_iff)⟩
