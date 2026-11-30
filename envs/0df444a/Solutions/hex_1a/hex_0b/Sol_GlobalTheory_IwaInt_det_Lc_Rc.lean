-- Prove2me | solution 1 for GlobalTheory.IwaInt.det_Lc_Rc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:03:31.063999+00:00
-- url     : https://prove2.me/submissions/4159ee67-7d65-4810-93dd-25c8b1820ede

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
namespace GlobalTheory.IwaInt
theorem _root_.solution : ∀ (n : ℕ) (p : Fin n × Fin n × Bool → Prop) [DecidablePred p] (b : Matrix (Fin n) (Fin n) ℂ),
    IsLo b → (∀ l, 0 < b l l) →
    LinearMap.det (Lc p b) = ∏ t : {t // p t}, ‖b t.1.1 t.1.1‖ ∧
    LinearMap.det (Rc p b) = ∏ t : {t // p t}, ‖b t.1.2.1 t.1.2.1‖ := by
  intro n p _ b hlo hpos
  classical
  have hre : ∀ l, b l l = ((‖b l l‖ : ℝ) : ℂ) := fun l => (Complex.norm_of_nonneg' (hpos l).le).symm
  have hre1 : ∀ l, (b l l).re = ‖b l l‖ := fun l => by rw [hre l]; simp
  have him : ∀ l, (b l l).im = 0 := fun l => by rw [hre l]; simp
  have hemb : ∀ s : {t // p t}, emb p (Pi.single s 1) =
      Matrix.single s.1.1 s.1.2.1 (if s.1.2.2 then Complex.I else 1) := by
    rintro ⟨⟨i, j, s⟩, h⟩
    ext a c
    by_cases hac : i = a ∧ j = c
    · obtain ⟨rfl, rfl⟩ := hac
      cases s <;> apply Complex.ext <;> simp [emb, h, Pi.single_apply]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ hac]
      apply Complex.ext <;> simp [emb, Pi.single_apply] <;> grind
  constructor
  · letI : LinearOrder {t // p t} := LinearOrder.lift'
      (fun t => (toLex (t.1.1, toLex (t.1.2.1, t.1.2.2)) : Fin n ×ₗ Fin n ×ₗ Bool))
      (fun s t h => Subtype.ext (by
        have := toLex.injective h
        simp only [Prod.mk.injEq, toLex_inj] at this
        exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)))
    have hent : ∀ t s : {t // p t}, LinearMap.toMatrix' (Lc p b) t s =
        crd p (b * Matrix.single s.1.1 s.1.2.1 (if s.1.2.2 then Complex.I else 1)) t := fun t s => by
      rw [LinearMap.toMatrix'_apply, ← hemb]; rfl
    rw [← LinearMap.det_toMatrix', Matrix.det_of_lowerTriangular]
    · refine Finset.prod_congr rfl ?_
      rintro ⟨⟨i, j, s⟩, h⟩ -
      rw [hent]
      cases s <;> simp [crd, hre1]
    · rintro ⟨⟨i, j, s⟩, h⟩ ⟨⟨i', j', s'⟩, h'⟩ hlt
      have hlt' : (toLex (i, toLex (j, s)) : Fin n ×ₗ Fin n ×ₗ Bool) < toLex (i', toLex (j', s')) := hlt
      rw [hent]
      simp only [Prod.Lex.toLex_lt_toLex] at hlt'
      by_cases hj : j = j'
      · subst hj
        rcases hlt' with h1 | ⟨rfl, h1 | ⟨-, h1⟩⟩
        · simp [crd, hlo i i' h1]
        · exact absurd h1 (lt_irrefl _)
        · cases s <;> cases s' <;> simp [crd, him] at h1 ⊢
      · simp [crd, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
  · letI : LinearOrder {t // p t} := LinearOrder.lift'
      (fun t => (toLex (t.1.2.1, toLex (t.1.1, t.1.2.2)) : Fin n ×ₗ Fin n ×ₗ Bool))
      (fun s t h => Subtype.ext (by
        have := toLex.injective h
        simp only [Prod.mk.injEq, toLex_inj] at this
        exact Prod.ext this.2.1 (Prod.ext this.1 this.2.2)))
    have hent : ∀ t s : {t // p t}, LinearMap.toMatrix' (Rc p b) t s =
        crd p (Matrix.single s.1.1 s.1.2.1 (if s.1.2.2 then Complex.I else 1) * b) t := fun t s => by
      rw [LinearMap.toMatrix'_apply, ← hemb]; rfl
    rw [← LinearMap.det_toMatrix', Matrix.det_of_upperTriangular]
    · refine Finset.prod_congr rfl ?_
      rintro ⟨⟨i, j, s⟩, h⟩ -
      rw [hent]
      cases s <;> simp [crd, hre1]
    · rintro ⟨⟨i, j, s⟩, h⟩ ⟨⟨i', j', s'⟩, h'⟩ hlt
      have hlt' : (toLex (j', toLex (i', s')) : Fin n ×ₗ Fin n ×ₗ Bool) < toLex (j, toLex (i, s)) := hlt
      rw [hent]
      simp only [Prod.Lex.toLex_lt_toLex] at hlt'
      by_cases hi : i = i'
      · subst hi
        rcases hlt' with h1 | ⟨rfl, h1 | ⟨-, h1⟩⟩
        · simp [crd, hlo j' j h1]
        · exact absurd h1 (lt_irrefl _)
        · cases s <;> cases s' <;> simp [crd, him] at h1 ⊢
      · simp [crd, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
end GlobalTheory.IwaInt
