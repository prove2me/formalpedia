-- Prove2me | Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisAdmissibleIffRepPureAvatar
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisAdmissibleIffRepPureAvatar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:17:08.45147+00:00
-- url     : https://prove2.me/theorems/19c92935-59a5-5957-ad4d-a76874b83ff0
-- title:
--   Galois Admissible Iff Rep Pure Avatar
-- statement:
--   Definitions and structural lemmas for Galois Admissible Iff Rep Pure Avatar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisAdmissibleIffRepPureAvatar.lean

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations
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
noncomputable section
namespace GlobalTheory.GaloisInputCompare
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations.At GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
def ClauseRep (i : N.Loc) : Prop :=
  ∀ a, 1 ≤ a → ∀ π : A.CG a, A.csd π → A.ralg π →
      ∃ ρ : G H.E N.Om →* GL (Fin a) (Qbar (N.l i)),
        Continuous (fun g => ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) (Qbar (N.l i)))) ∧
        IsSSRep ρ ∧
        (∀ w, w ∉ placesOver H.E (N.l i) →
          A.wdOf i ρ w = A.lpTw (A.locG π w) ((1 - (a : ℝ)) / 2) ∧ A.tempered (A.locG π w)) ∧
        (∀ w ∈ placesOver H.E (N.l i), A.IsdRW i ρ w ∧
          (∀ τ, InducesW N i τ w → A.jumpsW i ρ τ = A.jumpsInf i π τ) ∧
          A.wdOf i ρ w = A.lpTw (A.locG π w) ((1 - (a : ℝ)) / 2))
def ClausePure : Prop :=
  ∀ a (π : A.CG a), A.ralg π → ∃ w₀ : ℂ, ∀ τ : H.E →+* ℂ,
      A.infG π (τ.comp (H.conj : H.E ≃ₐ[ℚ] H.E).toRingEquiv.toRingHom) = (A.infG π τ).map (w₀ - ·)
def ClauseChar (i : N.Loc) : Prop :=
  ∀ (χ : A.CG 1) (s : ℝ), (∀ τ : H.E →+* ℂ, ∀ z ∈ A.infG χ τ, ∃ k : ℤ, z + (s : ℂ) = (k : ℂ)) →
      ∃ ρ : G H.E N.Om →* GL (Fin 1) (Qbar (N.l i)), ContQ N i ρ ∧
        (∀ w, w ∉ placesOver H.E (N.l i) → A.wdOf i ρ w = A.lpTw (A.locG χ w) s) ∧
        ∀ w ∈ placesOver H.E (N.l i), A.IsdRW i ρ w ∧ A.wdOf i ρ w = A.lpTw (A.locG χ w) s ∧
          ∀ τ, InducesW N i τ w → (A.jumpsW i ρ τ).map (fun n : ℤ => (n : ℂ)) =
            (A.infG χ ((A.iotaQC i).toRingHom.comp τ)).map (fun z => -(z + (s : ℂ)))
def PureRegular : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → A.ralg π →
    ∃ u : ℤ, ∀ τ : H.E →+* ℂ, A.infG π ((starRingEnd ℂ).comp τ) = (A.infG π τ).map (fun z => (u : ℂ) - z)
def PureSingular : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → IsAlg N A π → ¬ A.ralg π →
    ∃ u : ℤ, ∀ τ : H.E →+* ℂ, A.infG π ((starRingEnd ℂ).comp τ) = (A.infG π τ).map (fun z => (u : ℂ) - z)
def SelfDualWeightZero : Prop :=
  ∀ (a : ℕ) (π : A.CG a), 1 ≤ a → IsAlg N A π → A.csd π →
    ∀ τ : H.E →+* ℂ, A.infG π ((starRingEnd ℂ).comp τ) = (A.infG π τ).map (fun z => -z)
open Classical in

def padded : NAut N :=
  { A with
    CG := fun a => A.CG a × Option ((H.E →+* ℂ) → ℂ)
    csd := fun p => A.csd p.1
    ralg := fun {a} p => A.ralg p.1 ∧ (2 ≤ a → p.2 = none)
    locG := fun p => A.locG p.1
    locG_dim := fun p => A.locG_dim p.1
    locG_unr_ae := fun p => A.locG_unr_ae p.1
    tw := fun p χ => (A.tw p.1 χ.1, p.2.map fun g τ => g τ + (A.infG χ.1 τ).sum)
    locG_tw := fun p χ => A.locG_tw p.1 χ.1
    infG := fun {a} p τ => if 2 ≤ a then p.2.elim (A.infG p.1 τ) fun g => Multiset.replicate a (g τ) else A.infG p.1 τ
    infG_card := fun {a} p τ => by
      obtain ⟨π, _ | g⟩ := p <;> by_cases h : 2 ≤ a <;> simp [h, A.infG_card]
    ralg_def := fun {a} p => by
      obtain ⟨π, _ | g⟩ := p
      · simpa using A.ralg_def π
      · by_cases h : 2 ≤ a
        · simp only [h, if_true, Option.elim, forall_true_left, reduceCtorEq, and_false, false_iff]
          intro hh
          obtain ⟨τ⟩ : Nonempty (H.E →+* ℂ) := inferInstance
          have := Multiset.nodup_iff_count_le_one.1 (hh τ).1 (g τ)
          rw [Multiset.count_replicate_self] at this
          omega
        · simpa [h] using A.ralg_def π
    infG_tw := fun {a} p χ τ s hs => by
      have hs' : A.infG χ.1 τ = {s} := by simpa using hs
      obtain ⟨π, _ | g⟩ := p <;> by_cases h : 2 ≤ a <;> simp [h, hs', A.infG_tw _ _ _ _ hs']
    csd_tw := fun p χ => A.csd_tw p.1 χ.1
    csd_unr := fun p => A.csd_unr p.1
    muC := fun i => (A.muC i, none)
    etaT := (A.etaT, none)
    etaTinv := (A.etaTinv, none)
    jumpsInf := fun i _ p => A.jumpsInf i p.1
    jumpsInf_def := fun i a p τ hr => by
      obtain ⟨π, o⟩ := p
      by_cases h : 2 ≤ a
      · obtain rfl : o = none := hr.2 h
        simpa using A.jumpsInf_def i π τ hr.1
      · simpa [h] using A.jumpsInf_def i π τ hr.1 }
end GlobalTheory.GaloisInputCompare


