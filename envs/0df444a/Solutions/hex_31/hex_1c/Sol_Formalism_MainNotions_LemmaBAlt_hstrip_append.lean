-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.hstrip_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:14.279015+00:00
-- url     : https://prove2.me/submissions/4b22a8e5-44fa-4df5-b1bf-89ef07113e0a

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {r K : ℕ} [NeZero r] [NeZero K] (n1 n2 : Fin r → ℤ) (k1 k2 : Fin K → ℤ) (B : ℕ) :
    HStrip (Fin.append n1 k1) (Fin.append n2 k2) B ↔
      ∃ b' b'' : ℕ, b' + b'' = B ∧ HStrip n1 n2 b' ∧ HStrip k1 k2 b'' ∧ k2 0 ≤ n1 (lastIdx r) := by
  have hL : ∀ (u : Fin r → ℤ) (v : Fin K → ℤ) (a : Fin r), Fin.append u v (Fin.castAdd K a) = u a :=
    fun u v a => Fin.append_left u v a
  have hR : ∀ (u : Fin r → ℤ) (v : Fin K → ℤ) (a : Fin K), Fin.append u v (Fin.natAdd r a) = v a :=
    fun u v a => Fin.append_right u v a
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a1 : ∀ a, n1 a ≤ n2 a := fun a => by
      have := h1 (Fin.castAdd K a)
      rwa [hL, hL] at this
    have b1 : ∀ a, k1 a ≤ k2 a := fun a => by
      have := h1 (Fin.natAdd r a)
      rwa [hR, hR] at this
    have a2 : ∀ (a : Fin r) (h : a.1 + 1 < r), n2 ⟨a.1 + 1, h⟩ ≤ n1 a := by
      intro a h
      have hh : (Fin.castAdd K a).1 + 1 < r + K := by simp <;> omega
      have e1 : (⟨(Fin.castAdd K a).1 + 1, hh⟩ : Fin (r + K)) = Fin.castAdd K ⟨a.1 + 1, h⟩ := Fin.ext rfl
      have := h2 (Fin.castAdd K a) hh
      rwa [e1, hL, hL] at this
    have b2 : ∀ (a : Fin K) (h : a.1 + 1 < K), k2 ⟨a.1 + 1, h⟩ ≤ k1 a := by
      intro a h
      have hh : (Fin.natAdd r a).1 + 1 < r + K := by simp <;> omega
      have e1 : (⟨(Fin.natAdd r a).1 + 1, hh⟩ : Fin (r + K)) = Fin.natAdd r ⟨a.1 + 1, h⟩ :=
        Fin.ext (by simp <;> omega)
      have := h2 (Fin.natAdd r a) hh
      rwa [e1, hR, hR] at this
    have hj : k2 0 ≤ n1 (lastIdx r) := by
      have hh : (Fin.castAdd K (lastIdx r)).1 + 1 < r + K := by simp [lastIdx] <;> omega
      have e1 : (⟨(Fin.castAdd K (lastIdx r)).1 + 1, hh⟩ : Fin (r + K)) = Fin.natAdd r 0 :=
        Fin.ext (by simp [lastIdx] <;> omega)
      have := h2 (Fin.castAdd K (lastIdx r)) hh
      rwa [e1, hR, hL] at this
    simp only [Fin.sum_univ_add, hL, hR] at h3
    have hs1 : 0 ≤ ∑ a, (n2 a - n1 a) := Finset.sum_nonneg (fun a _ => sub_nonneg.mpr (a1 a))
    have hs2 : 0 ≤ ∑ a, (k2 a - k1 a) := Finset.sum_nonneg (fun a _ => sub_nonneg.mpr (b1 a))
    have e1 := Int.toNat_of_nonneg hs1
    have e2 := Int.toNat_of_nonneg hs2
    refine ⟨(∑ a, (n2 a - n1 a)).toNat, (∑ a, (k2 a - k1 a)).toNat, ?_, ⟨a1, a2, e1.symm⟩, ⟨b1, b2, e2.symm⟩, hj⟩
    omega
  · rintro ⟨b', b'', hb, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a
      induction a using Fin.addCases with
      | left a => rw [hL, hL]; exact a1 a
      | right a => rw [hR, hR]; exact b1 a
    · intro a
      induction a using Fin.addCases with
      | left a =>
        intro h
        have hlt := a.isLt
        by_cases ha : a.1 + 1 < r
        · have e1 : (⟨(Fin.castAdd K a).1 + 1, h⟩ : Fin (r + K)) = Fin.castAdd K ⟨a.1 + 1, ha⟩ := Fin.ext rfl
          rw [e1, hL, hL]
          exact a2 a ha
        · have e1 : (⟨(Fin.castAdd K a).1 + 1, h⟩ : Fin (r + K)) = Fin.natAdd r 0 :=
            Fin.ext (by simp <;> omega)
          have e2 : a = lastIdx r := Fin.ext (by simp [lastIdx] <;> omega)
          rw [e1, hR, hL, e2]
          exact hj
      | right a =>
        intro h
        have ha : a.1 + 1 < K := by
          have h' := h
          simp at h' <;> omega
        have e1 : (⟨(Fin.natAdd r a).1 + 1, h⟩ : Fin (r + K)) = Fin.natAdd r ⟨a.1 + 1, ha⟩ :=
          Fin.ext (by simp <;> omega)
        rw [e1, hR, hR]
        exact b2 a ha
    · simp only [Fin.sum_univ_add, hL, hR]
      rw [a3, b3]
      omega
end Formalism.MainNotions.LemmaBAlt
