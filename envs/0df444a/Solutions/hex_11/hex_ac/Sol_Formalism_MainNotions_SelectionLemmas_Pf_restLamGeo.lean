-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restLamGeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:11.988393+00:00
-- url     : https://prove2.me/submissions/5a2f3a64-3e4d-48ce-8154-c4e96205100d

import Definitions.hex_2a.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamImgApply
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
import Theorems.hex_0b.hex_6c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_m_zero
import Theorems.hex_5e.hex_9a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_W_late
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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


section
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
private theorem fr_le_fr_of_index_le {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁)
    (j : ℤ) : ∀ k, k < r → ∀ i ≤ k, F.fr j i ≤ F.fr j k := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    have : i = 0 := by omega
    subst this
    exact le_refl _
  | succ k ih =>
    intro hk i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have h1 := ih (by omega) i (by omega)
      have h2 := hV.2.2.1 j k hk
      omega
    · have : i = k + 1 := by omega
      subst this
      exact le_refl _
private theorem fr_last_lt_fr_last_succ {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) {L₁ N₁ : ℕ}
    (hV : F.Valid L₁ N₁) (a : ℤ) : F.fr a (r - 1) < F.fr (a + 1) (r - 1) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 := hV.2.2.2.1 a
  have h2 := fr_le_fr_of_index_le F hV (a + 1) (r - 1) (by omega) 0 (Nat.zero_le _)
  omega
private theorem fr_last_le_fr_last_add_nat {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) {L₁ N₁ : ℕ}
    (hV : F.Valid L₁ N₁) (a : ℤ) : ∀ k : ℕ, F.fr a (r - 1) ≤ F.fr (a + k) (r - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := fr_last_lt_fr_last_succ F hV (a + k)
    push_cast
    rw [← add_assoc]
    omega
private theorem fr_last_monotone {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) {L₁ N₁ : ℕ}
    (hV : F.Valid L₁ N₁) (a b : ℤ) (h : a ≤ b) : F.fr a (r - 1) ≤ F.fr b (r - 1) := by
  have h1 := fr_last_le_fr_last_add_nat F hV a (b - a).toNat
  rw [Int.toNat_of_nonneg (by omega), show a + (b - a) = b by ring] at h1
  exact h1
private theorem eq_of_mod_eq_of_mem_Ioc_fr_last {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) {L₁ N₁ : ℕ}
    (hV : F.Valid L₁ N₁) (s a b x x' : ℤ) (hsa : s ≤ a) (haJ : a < s + F.J) (hsb : s ≤ b)
    (hbJ : b < s + F.J) (hx1 : F.fr (a - 1) (r - 1) < x) (hx2 : x ≤ F.fr a (r - 1))
    (hx1' : F.fr (b - 1) (r - 1) < x') (hx2' : x' ≤ F.fr b (r - 1))
    (hp : x % (n' : ℤ) = x' % (n' : ℤ)) : a = b ∧ x = x' := by
  have hn : (0 : ℤ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  have hper := hV.2.1 (s - 1) (r - 1)
  rw [show s - 1 + (F.J : ℤ) = s + F.J - 1 by ring] at hper
  have m1 := fr_last_monotone F hV (s - 1) (a - 1) (by omega)
  have m2 := fr_last_monotone F hV a (s + F.J - 1) (by omega)
  have m3 := fr_last_monotone F hV (s - 1) (b - 1) (by omega)
  have m4 := fr_last_monotone F hV b (s + F.J - 1) (by omega)
  have e1 : x % (n' : ℤ) + n' * (x / n') = x := by rw [Int.emod_def]; ring
  have e2 : x' % (n' : ℤ) + n' * (x' / n') = x' := by rw [Int.emod_def]; ring
  have hq := lam_m_zero (a := x - F.fr (s - 1) (r - 1) - 1) (b := x' - F.fr (s - 1) (r - 1) - 1)
    (m := x' / n' - x / n') (J := n') (by omega) (by omega) (by omega) (by omega)
    (by linear_combination e1 - e2 - hp)
  have hxx : x = x' := by
    have hq' : x' / (n' : ℤ) = x / n' := by linarith
    rw [hq'] at e2
    linarith
  refine ⟨?_, hxx⟩
  subst hxx
  rcases lt_trichotomy a b with h | h | h
  · have := fr_last_monotone F hV a (b - 1) (by omega)
    omega
  · exact h
  · have := fr_last_monotone F hV b (a - 1) (by omega)
    omega
private theorem mem_Ioc_and_posOf_mem_of_mem_late {n' r : ℕ} [NeZero n'] (X : Dat n' r) (j x : ℤ) (h : x ∈ X.toLate j) :
    X.F.fr (j - 1) (r - 1) < x ∧ x ≤ X.F.fr j (r - 1) ∧ posOf n' x ∈ X.F.TT := by
  classical
  unfold Dat.toLate at h
  simp only [Finset.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  unfold Frames.letters at h1
  simp only [Finset.mem_filter, Finset.mem_Icc] at h1
  unfold Frames.IsW at h2
  exact ⟨by omega, h1.1.2, h1.2⟩
private theorem mem_late_of_mem_Ioc_of_posOf_mem {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) {L₁ N₁ : ℕ}
    (hV : X.F.Valid L₁ N₁) (j x : ℤ) (h1 : X.F.fr (j - 1) (r - 1) < x) (h2 : x ≤ X.F.fr j (r - 1))
    (h3 : posOf n' x ∈ X.F.TT) : x ∈ X.toLate j := by
  classical
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h0 := fr_le_fr_of_index_le X.F hV (j - 1) (r - 1) (by omega) 0 (Nat.zero_le _)
  unfold Dat.toLate
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · unfold Frames.letters
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, h2⟩, h3⟩
  · unfold Frames.IsW
    omega
private theorem emod_eq_of_posOf_eq' {n' : ℕ} [NeZero n'] {x x' : ℤ} (h : posOf n' x = posOf n' x') :
    x % (n' : ℤ) = x' % (n' : ℤ) := by
  have hn : (0 : ℤ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  unfold posOf at h
  have h' := congrArg Fin.val h
  simp only at h'
  clear h
  have a1 := Int.emod_nonneg x (ne_of_gt hn)
  have a2 := Int.emod_lt_of_pos x hn
  have b1 := Int.emod_nonneg x' (ne_of_gt hn)
  have b2 := Int.emod_lt_of_pos x' hn
  generalize x % (n' : ℤ) = u at *
  generalize x' % (n' : ℤ) = v at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega
private theorem nat_log_div_pow_eq_sub (p N : ℕ) : ∀ d : ℕ, Nat.log p (N / p ^ d) = Nat.log p N - d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.log_div_base, ih]
    omega
private theorem Rj_eq_log_floor {n' r : ℕ} (X : Dat n' r) (p K : ℕ) (j : ℤ) :
    X.Rj p K j = Nat.log p ⌊X.a / (8 * X.Y * Dat.k (r := r) K ^ 2 * ↑X.Ns)⌋₊ - X.F.dist j (X.F.fr (j - 1) 0) := by
  unfold Dat.Rj
  rw [div_mul_eq_div_div, ← Nat.cast_pow, Nat.floor_div_natCast]
  exact nat_log_div_pow_eq_sub p _ _
private theorem Pz_eq_Pz_mul_Qc {n' r : ℕ} (X : Dat n' r) (p K : ℕ) (j c x x' s : ℤ)
    (h1 : X.F.fr c (r - 1) = X.F.fr (j - 1) (r - 1) + s)
    (h2 : X.F.fr (c - 1) 0 = X.F.fr (j - 1 - 1) 0 + s)
    (h3 : X.F.fr (c + 1) (r - 1) = X.F.fr j (r - 1) + s)
    (h4 : X.F.fr (c + 1 - 1) 0 = X.F.fr (j - 1) 0 + s)
    (hx' : x' = x + s) (hxT : x ≤ X.F.fr (j - 1) (r - 1))
    (hTT : X.F.fr (j - 1) (r - 1) < X.F.fr j (r - 1))
    (hA : X.F.fr (j - 1) 0 ≤ X.F.fr j (r - 1))
    (hB : X.F.fr (j - 1 - 1) 0 ≤ X.F.fr (j - 1) (r - 1))
    (hC : X.F.fr (j - 1 - 1) 0 < X.F.fr (j - 1) 0) :
    X.Pz p K j x = X.Pz p K c x' * X.Qc p K c := by
  have hRj := Rj_eq_log_floor X p K j
  have hRc := Rj_eq_log_floor X p K c
  have hRc1 := Rj_eq_log_floor X p K (c + 1)
  unfold Dat.Pz Dat.Qc
  rw [hRj, hRc, hRc1, ← pow_add]
  congr 1
  unfold Frames.dist
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (C₀ : ℝ) : RestLamGeo C₀ := by
  classical
  intro p n' r K _ _ _ X hH _ _
  have hV := hH.valid
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hn : (0 : ℤ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  have hJ : 1 ≤ X.F.J := hV.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j j' x hx x' hx' hp
    obtain ⟨a1, a2, a3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x hx
    obtain ⟨b1, b2, b3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x' hx'
    have hj := j.isLt
    have hj' := j'.isLt
    obtain ⟨e1, e2⟩ := eq_of_mod_eq_of_mem_Ioc_fr_last X.F hV 0 _ _ x x' (by omega) (by omega) (by omega) (by omega)
      a1 a2 b1 b2 (emod_eq_of_posOf_eq' hp)
    exact ⟨Fin.ext (by omega), e2⟩
  · intro j j' x hx hW x' hx' hW' hp
    obtain ⟨hl, -⟩ := lam_W_late X hV _ x hx hW
    obtain ⟨hl', -⟩ := lam_W_late X hV _ x' hx' hW'
    obtain ⟨a1, a2, a3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x hl
    obtain ⟨b1, b2, b3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x' hl'
    have hj := j.isLt
    have hj' := j'.isLt
    obtain ⟨e1, e2⟩ := eq_of_mod_eq_of_mem_Ioc_fr_last X.F hV (-1) _ _ x x' (by omega) (by omega) (by omega) (by omega)
      a1 a2 b1 b2 (emod_eq_of_posOf_eq' hp)
    exact ⟨Fin.ext (by omega), e2⟩
  · intro j j' x hx hW x' hx' hp
    obtain ⟨hl, i, hi, hxi⟩ := lam_W_late X hV _ x hx hW
    obtain ⟨a1, a2, a3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x hl
    obtain ⟨b1, b2, b3⟩ := mem_Ioc_and_posOf_mem_of_mem_late X _ x' hx'
    have hj := j.isLt
    have hj' := j'.isLt
    have hTT : X.F.fr (((j : ℕ) : ℤ) - 1) (r - 1) < X.F.fr ((j : ℕ) : ℤ) (r - 1) := by
      have h := fr_last_lt_fr_last_succ X.F hV (((j : ℕ) : ℤ) - 1)
      rwa [sub_add_cancel] at h
    have hf1 := fr_le_fr_of_index_le X.F hV (((j : ℕ) : ℤ) - 1) (r - 1) (by omega) 0 (Nat.zero_le _)
    have hf2 := fr_le_fr_of_index_le X.F hV (((j : ℕ) : ℤ) - 1 - 1) (r - 1) (by omega) 0 (Nat.zero_le _)
    have hg := hV.2.2.2.1 (((j : ℕ) : ℤ) - 1 - 1)
    rw [sub_add_cancel] at hg
    have hA : X.F.fr (((j : ℕ) : ℤ) - 1) 0 ≤ X.F.fr ((j : ℕ) : ℤ) (r - 1) := by omega
    have hC : X.F.fr (((j : ℕ) : ℤ) - 1 - 1) 0 < X.F.fr (((j : ℕ) : ℤ) - 1) 0 := by omega
    have hB : X.F.fr (((j : ℕ) : ℤ) - 1 - 1) 0 ≤ X.F.fr (((j : ℕ) : ℤ) - 1) (r - 1) := by omega
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
    · have q1 : X.F.fr (((j : ℕ) : ℤ) - 1 + X.F.J - 1) (r - 1)
          = X.F.fr (((j : ℕ) : ℤ) - 1 - 1) (r - 1) + n' := by
        rw [show ((j : ℕ) : ℤ) - 1 + X.F.J - 1 = ((j : ℕ) : ℤ) - 1 - 1 + X.F.J by ring]
        exact hV.2.1 _ _
      have q2 := hV.2.1 (((j : ℕ) : ℤ) - 1) (r - 1)
      have hpy : (x + n') % (n' : ℤ) = x' % (n' : ℤ) := by
        rw [Int.add_emod_right]
        exact emod_eq_of_posOf_eq' hp
      obtain ⟨e1, e2⟩ := eq_of_mod_eq_of_mem_Ioc_fr_last X.F hV 0 (((j : ℕ) : ℤ) - 1 + X.F.J) ((j' : ℕ) : ℤ) (x + n') x'
        (by omega) (by omega) (by omega) (by omega) (by rw [q1]; omega) (by rw [q2]; omega) b1 b2 hpy
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · rw [← e1, ← e2, hxi]
        exact (hV.2.1 _ _).symm
      · rw [← e1, ← e2]
        refine Pz_eq_Pz_mul_Qc X p K _ _ x _ n' (hV.2.1 _ _) ?_ ?_ ?_ rfl a2 hTT hA hB hC
        · rw [show ((j : ℕ) : ℤ) - 1 + X.F.J - 1 = ((j : ℕ) : ℤ) - 1 - 1 + X.F.J by ring]
          exact hV.2.1 _ _
        · rw [show ((j : ℕ) : ℤ) - 1 + X.F.J + 1 = ((j : ℕ) : ℤ) + X.F.J by ring]
          exact hV.2.1 _ _
        · rw [show ((j : ℕ) : ℤ) - 1 + X.F.J + 1 - 1 = ((j : ℕ) : ℤ) - 1 + X.F.J by ring]
          exact hV.2.1 _ _
    · obtain ⟨e1, e2⟩ := eq_of_mod_eq_of_mem_Ioc_fr_last X.F hV 0 (((j : ℕ) : ℤ) - 1) ((j' : ℕ) : ℤ) x x'
        (by omega) (by omega) (by omega) (by omega) a1 a2 b1 b2 (emod_eq_of_posOf_eq' hp)
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · rw [← e1, ← e2]
        exact hxi
      · rw [← e1, ← e2]
        refine Pz_eq_Pz_mul_Qc X p K _ (((j : ℕ) : ℤ) - 1) x x 0 (by rw [add_zero]) (by rw [add_zero])
          ?_ ?_ (by rw [add_zero]) a2 hTT hA hB hC
        · rw [sub_add_cancel, add_zero]
        · rw [sub_add_cancel, add_zero]
  · intro t ht
    have hper := hV.2.1 (-1) (r - 1)
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = X.F.fr (-1) (r - 1) + 1
        + (((t : ℕ) : ℤ) - (X.F.fr (-1) (r - 1) + 1)) % (n' : ℤ) := ⟨_, rfl⟩
    have hy0 := Int.emod_nonneg (((t : ℕ) : ℤ) - (X.F.fr (-1) (r - 1) + 1)) (ne_of_gt hn)
    have hy1 := Int.emod_lt_of_pos (((t : ℕ) : ℤ) - (X.F.fr (-1) (r - 1) + 1)) hn
    have ht' := t.isLt
    have hypos : posOf n' y = t := by
      have hmod : y % (n' : ℤ) = ((t : ℕ) : ℤ) := by
        have hy2 : y = ((t : ℕ) : ℤ)
            + (n' : ℤ) * (-((((t : ℕ) : ℤ) - (X.F.fr (-1) (r - 1) + 1)) / (n' : ℤ))) := by
          rw [hy, Int.emod_def]
          ring
        rw [hy2, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      unfold posOf
      apply Fin.ext
      simp only
      rw [hmod, Int.toNat_natCast]
      exact Nat.mod_eq_of_lt ht'
    have hyB : y ≤ X.F.fr (((X.F.J - 1 : ℕ)) : ℤ) (r - 1) := by
      rw [show (((X.F.J - 1 : ℕ)) : ℤ) = -1 + X.F.J by omega, hper]
      omega
    have hex : ∃ k : ℕ, y ≤ X.F.fr (k : ℤ) (r - 1) := ⟨_, hyB⟩
    have hk0 := Nat.find_spec hex
    have hk0le := Nat.find_min' hex hyB
    have hmin : ∀ m < Nat.find hex, ¬ y ≤ X.F.fr (m : ℤ) (r - 1) := fun m hm => Nat.find_min hex hm
    generalize Nat.find hex = k0 at hk0 hk0le hmin
    have hlow : X.F.fr ((k0 : ℤ) - 1) (r - 1) < y := by
      rcases Nat.eq_zero_or_pos k0 with h0 | h0
      · subst h0
        rw [Nat.cast_zero, zero_sub]
        omega
      · have h := hmin (k0 - 1) (by omega)
        rw [show (((k0 - 1 : ℕ)) : ℤ) = (k0 : ℤ) - 1 by omega] at h
        omega
    refine ⟨⟨k0, by omega⟩, y, ?_, hypos⟩
    exact mem_late_of_mem_Ioc_of_posOf_mem X hV _ y hlow hk0 (by rw [hypos]; exact ht)
end Formalism.MainNotions.SelectionLemmas.Pf
