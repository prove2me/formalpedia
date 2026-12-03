-- Prove2me | Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T06:50:19.854825+00:00
-- url     : https://prove2.me/theorems/27f299c2-443b-56c2-bab3-573019bff5b8
-- title:
--   Test Side Counting
-- statement:
--   Definitions and structural lemmas for Test Side Counting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideCounting.lean

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_G_Model_card_SSZ
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_G_Model_intl_zero
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open Finset
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.CountingSumsFrames
open Formalism.L2.G.Model (Intl SSZ intl_zero card_SSZ card_ssIdx weylQ)
theorem sum_le_succ {k : ℕ} (F : Fin (k + 1) → ℕ) (a : Fin k) :
    (∑ b : Fin (k + 1) with b ≤ a.succ, F b) = F 0 + ∑ b : Fin k with b ≤ a, F b.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp [Fin.succ_le_succ_iff]
theorem sum_lt_succ {k : ℕ} (F : Fin (k + 1) → ℕ) (a : Fin k) :
    (∑ b : Fin (k + 1) with b < a.succ, F b) = F 0 + ∑ b : Fin k with b < a, F b.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp [Fin.succ_lt_succ_iff, Fin.succ_pos]
theorem sum_le_zero {k : ℕ} (F : Fin (k + 1) → ℕ) :
    (∑ b : Fin (k + 1) with b ≤ 0, F b) = F 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]
def TX (m : ℕ) (top vec : Bool) (ν : Fin (m + 1) → ℕ) : Type :=
  {g : Fin (m + 1) → Fin (m + 1) → ℕ // (Intl g ∧ ∀ t, ∑ a, g a t = ν t) ∧
    (top = true → (vec = true → g 0 0 = ν 0) ∧ (vec = false → ∀ t, g 0 t = 0))}
def xsEquiv (m : ℕ) (top vec : Bool) (ν : Fin (m + 1) → ℕ) : ↥(Xs m top vec ν) ≃ TX m top vec ν :=
  Equiv.subtypeEquiv (Finsupp.equivFunOnFinite.trans (Equiv.curry (Fin (m + 1)) (Fin (m + 1)) ℕ)) (by
    intro e
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨fun l j hlj a => ?_, fun t => h2 t⟩, h3⟩
      have := h1 l j hlj a
      rw [zero_add] at this
      exact this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨fun l j hlj a => ?_, fun t => h2 t⟩, h3⟩
      rw [zero_add]
      exact h1 l j hlj a)
def TN (m : ℕ) (κ : Fin m → ℕ) : Type :=
  {g : Fin m → Fin m → ℕ // Intl g ∧ ∀ t, ∑ a, g a t = κ t}
def tnEquiv (m : ℕ) (κ : Fin m → ℕ) : TN m κ ≃ SSZ m (fun t => (κ t : ℤ)) :=
  Equiv.subtypeEquivRight (by
    intro g
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun t => congrArg Nat.cast (h2 t)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun t => Nat.cast_injective (R := ℤ) (h2 t)⟩)
def dropE {m : ℕ} (g : Fin (m + 1) → Fin (m + 1) → ℕ) : Fin m → Fin m → ℕ := fun a t => g a.succ t.succ
def addE {m : ℕ} (n0 : ℕ) (g : Fin m → Fin m → ℕ) : Fin (m + 1) → Fin (m + 1) → ℕ :=
  fun a t => Fin.cases (Fin.cases n0 (fun _ => 0) t) (fun a' => Fin.cases 0 (fun t' => g a' t') t) a
theorem intertwining_zero_succ {m : ℕ} {g : Fin (m + 1) → Fin (m + 1) → ℕ} (hg : Intl g) (t : Fin m) : g 0 t.succ = 0 := intl_zero g hg _ t.succ rfl 0 (by simp [Fin.val_succ])
theorem dropE_intl {m : ℕ} {g : Fin (m + 1) → Fin (m + 1) → ℕ} (hg : Intl g) : Intl (dropE g) := by
  intro l j hlj a
  have h := hg l.succ j.succ (by simp [Fin.val_succ, hlj]) a.succ
  rw [sum_le_succ (fun b => g b j.succ), sum_lt_succ (fun b => g b l.succ), intertwining_zero_succ hg, intertwining_zero_succ hg] at h
  simpa [dropE] using h
theorem dropE_sum {m : ℕ} {g : Fin (m + 1) → Fin (m + 1) → ℕ} (hg : Intl g) (t : Fin m) :
    ∑ a, dropE g a t = ∑ a, g a t.succ := by
  rw [Fin.sum_univ_succ (fun a => g a t.succ), intertwining_zero_succ hg, zero_add]
  rfl
theorem addE_intl {m : ℕ} (n0 : ℕ) {g : Fin m → Fin m → ℕ} (hg : Intl g) (h0 : ∀ t, ∑ a, g a t ≤ n0) :
    Intl (addE n0 g) := by
  intro l j hlj a
  induction j using Fin.cases with
  | zero => simp at hlj
  | succ j' =>
    induction a using Fin.cases with
    | zero =>
      rw [sum_le_zero]
      simp [addE]
    | succ a' =>
      rw [sum_le_succ, sum_lt_succ]
      induction l using Fin.cases with
      | zero =>
        have h1 : ∑ b : Fin m with b ≤ a', g b j' ≤ n0 :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (h0 j')
        simpa [addE] using h1
      | succ l' =>
        have h1 := hg l' j' (by simp [Fin.val_succ] at hlj; omega) a'
        simpa [addE] using h1
theorem addE_sum_zero {m : ℕ} (n0 : ℕ) (g : Fin m → Fin m → ℕ) : ∑ a, addE n0 g a 0 = n0 := by
  simp [addE, Fin.sum_univ_succ]
theorem addE_sum_succ {m : ℕ} (n0 : ℕ) (g : Fin m → Fin m → ℕ) (t : Fin m) :
    ∑ a, addE n0 g a t.succ = ∑ a, g a t := by
  simp [addE, Fin.sum_univ_succ]
def equivE (m : ℕ) (ν : Fin (m + 1) → ℕ) (hν : ∀ t : Fin m, ν t.succ ≤ ν 0) :
    TX m true true ν ≃ TN m (fun t => ν t.succ) where
  toFun g := ⟨dropE g.1, dropE_intl g.2.1.1, fun t => by rw [dropE_sum g.2.1.1, g.2.1.2]⟩
  invFun g := ⟨addE (ν 0) g.1, ⟨addE_intl _ g.2.1 (fun t => by rw [g.2.2]; exact hν t), fun t => by
      refine Fin.cases ?_ (fun t' => ?_) t
      · exact addE_sum_zero _ _
      · rw [addE_sum_succ, g.2.2]⟩, fun _ => ⟨fun _ => rfl, fun h => by simp at h⟩⟩
  left_inv g := by
    apply Subtype.ext
    funext a t
    have h00 : g.1 0 0 = ν 0 := (g.2.2 rfl).1 rfl
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun t' => ?_) t
      · exact h00.symm
      · exact (intertwining_zero_succ g.2.1.1 t').symm
    · refine Fin.cases ?_ (fun t' => ?_) t
      · have h1 := g.2.1.2 0
        rw [Fin.sum_univ_succ, h00] at h1
        have h2 : g.1 a'.succ 0 ≤ ∑ i : Fin m, g.1 i.succ 0 :=
          Finset.single_le_sum (f := fun i : Fin m => g.1 i.succ 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a')
        show 0 = g.1 a'.succ 0
        omega
      · rfl
  right_inv g := by
    apply Subtype.ext
    funext a t
    rfl
def dropO {m : ℕ} (g : Fin (m + 1) → Fin (m + 1) → ℕ) : Fin m → Fin m → ℕ := fun a t => g a.succ t.castSucc
def addO {m : ℕ} (g : Fin m → Fin m → ℕ) : Fin (m + 1) → Fin (m + 1) → ℕ :=
  fun a t => Fin.cases 0 (fun a' => Fin.lastCases 0 (fun t' => g a' t') t) a
theorem addO_zero {m : ℕ} (g : Fin m → Fin m → ℕ) (t : Fin (m + 1)) : addO g 0 t = 0 := rfl
theorem addO_last {m : ℕ} (g : Fin m → Fin m → ℕ) (a : Fin (m + 1)) : addO g a (Fin.last m) = 0 := by
  induction a using Fin.cases <;> simp [addO]
theorem addO_cc {m : ℕ} (g : Fin m → Fin m → ℕ) (a t : Fin m) : addO g a.succ t.castSucc = g a t := by
  simp [addO]
theorem dropO_intl {m : ℕ} {g : Fin (m + 1) → Fin (m + 1) → ℕ} (hg : Intl g) (h0 : ∀ t, g 0 t = 0) :
    Intl (dropO g) := by
  intro l j hlj a
  have h := hg l.castSucc j.castSucc (by simpa using hlj) a.succ
  rw [sum_le_succ (fun b => g b j.castSucc), sum_lt_succ (fun b => g b l.castSucc), h0, h0] at h
  simpa [dropO] using h
theorem dropO_sum {m : ℕ} {g : Fin (m + 1) → Fin (m + 1) → ℕ} (h0 : ∀ t, g 0 t = 0) (t : Fin m) :
    ∑ a, dropO g a t = ∑ a, g a t.castSucc := by
  rw [Fin.sum_univ_succ (fun a => g a t.castSucc), h0, zero_add]
  rfl
theorem addO_intl {m : ℕ} {g : Fin m → Fin m → ℕ} (hg : Intl g) : Intl (addO g) := by
  intro l j hlj a
  induction a using Fin.cases with
  | zero =>
    rw [sum_le_zero]
    simp [addO]
  | succ a' =>
    rw [sum_le_succ, sum_lt_succ]
    induction j using Fin.lastCases with
    | last => simp [addO]
    | cast j' =>
      have hl : l.val < m := by
        have := j'.isLt
        simp at hlj
        omega
      obtain ⟨l', rfl⟩ : ∃ l' : Fin m, l = l'.castSucc := ⟨⟨l.val, hl⟩, Fin.ext rfl⟩
      have h1 := hg l' j' (by simpa using hlj) a'
      simpa [addO] using h1
theorem addO_sum {m : ℕ} (g : Fin m → Fin m → ℕ) (t : Fin m) : ∑ a, addO g a t.castSucc = ∑ a, g a t := by
  simp [addO, Fin.sum_univ_succ]
def equivO (m : ℕ) (ν : Fin (m + 1) → ℕ) (hν : ν (Fin.last m) = 0) :
    TX m true false ν ≃ TN m (fun t => ν t.castSucc) where
  toFun g := ⟨dropO g.1, dropO_intl g.2.1.1 ((g.2.2 rfl).2 rfl), fun t => by
    rw [dropO_sum ((g.2.2 rfl).2 rfl), g.2.1.2]⟩
  invFun g := ⟨addO g.1, ⟨addO_intl g.2.1, fun t => by
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · rw [hν]
        exact Finset.sum_eq_zero fun b _ => addO_last g.1 b
      · rw [addO_sum, g.2.2]⟩, fun _ => ⟨fun h => by simp at h, fun _ t => addO_zero g.1 t⟩⟩
  left_inv g := by
    apply Subtype.ext
    funext a t
    have h0 : ∀ t, g.1 0 t = 0 := (g.2.2 rfl).2 rfl
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact (h0 t).symm
    · refine Fin.lastCases ?_ (fun t' => ?_) t
      · have h1 := g.2.1.2 (Fin.last m)
        rw [hν] at h1
        have h2 : g.1 a'.succ (Fin.last m) ≤ ∑ i, g.1 i (Fin.last m) :=
          Finset.single_le_sum (f := fun i => g.1 i (Fin.last m)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        show addO (dropO g.1) a'.succ (Fin.last m) = _
        rw [addO_last]
        omega
      · show addO (dropO g.1) a'.succ t'.castSucc = _
        rw [addO_cc]
        rfl
  right_inv g := by
    apply Subtype.ext
    funext a t
    show addO g.1 a.succ t.castSucc = _
    rw [addO_cc]
end Formalism.MainNotions.TestSideCounting


