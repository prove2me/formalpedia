-- Prove2me | Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:16.013149+00:00
-- url     : https://prove2.me/theorems/61489f7d-b9ba-5dda-8ba6-00c20cc90eec
-- title:
--   Extra Num
-- statement:
--   Definitions and structural lemmas for Extra Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
theorem facProd_succ (n : ℕ) : facProd (n + 1) = (n.superFactorial : ℝ) := by
  unfold facProd
  rw [Finset.prod_range_succ', Nat.factorial_zero, Nat.cast_one, mul_one, ← Nat.prod_range_factorial_succ]
  push_cast
  rfl
theorem sf_pos (n : ℕ) : 0 < n.superFactorial := by
  rw [← Nat.prod_range_factorial_succ]
  exact Finset.prod_pos fun i _ => Nat.factorial_pos _
theorem dimV_nat {N : ℕ} (x : Fin N → ℝ) (z : Fin N → ℤ) (c : ℝ) (hx : ∀ i, x i = z i + c) (hz : StrictAnti z) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) = dimV x := by
  cases N with
  | zero => exact ⟨1, one_pos, by simp [dimV, vand, facProd]⟩
  | succ n =>
    obtain ⟨q, hq⟩ := Matrix.superFactorial_dvd_vandermonde_det (fun i => -z i)
    rw [Matrix.det_vandermonde] at hq
    have hpos : (0 : ℤ) < ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (-z j - -z i) :=
      Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => by
        have := hz (Finset.mem_Ioi.1 hj)
        omega
    have hsf : (0 : ℤ) < (n.superFactorial : ℤ) := by exact_mod_cast sf_pos n
    have hq0 : 0 < q := by
      rw [hq] at hpos
      exact (pos_iff_pos_of_mul_pos hpos).1 hsf
    have hV : vand x = ((∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (-z j - -z i) : ℤ) : ℝ) := by
      unfold vand
      push_cast
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Finset.filter_lt_eq_Ioi]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hx a, hx b]
      ring
    refine ⟨q.toNat, by omega, ?_⟩
    unfold dimV
    rw [hV, hq, facProd_succ]
    have h1 : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
      have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0.le
      exact_mod_cast this
    have h2 : ((n.superFactorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (sf_pos n).ne'
    rw [h1]
    push_cast
    field_simp
theorem strictAnti_of_step {N : ℕ} (f : Fin N → ℚ)
    (h : ∀ (i : ℕ) (h1 : i + 1 < N), f ⟨i + 1, h1⟩ < f ⟨i, by omega⟩) : StrictAnti f := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : a + 1 ≤ b := hab
  induction b, hab' using Nat.le_induction with
  | base => exact h a hb
  | succ n hn ih => exact (h n hb).trans (ih (by omega) (by show a < n; omega))
theorem hc_u_strictAnti {R : Ranks} (P : HCParam R) : StrictAnti P.u :=
  strictAnti_of_step _ fun i h1 =>
    (P.v_gt_u ⟨i, by omega⟩).trans (P.u_gt_v ⟨i, by omega⟩)
theorem dimV_hc {R : Ranks} (P : HCParam R) : ∃ n : ℕ, 0 < n ∧ (n : ℝ) = dimV (fun i => ((P.u i : ℚ) : ℝ)) := by
  choose z hz using P.u_half
  refine dimV_nat _ z (1 / 2) (fun i => by rw [hz i]; push_cast; ring) fun a b hab => ?_
  have := hc_u_strictAnti P hab
  rw [hz a, hz b] at this
  have h2 : (z b : ℚ) < z a := by linarith
  exact_mod_cast h2
def massH {R : Ranks} (H : Host R) (M : ℕ) : ℝ :=
  letI := H.cmStar
  Formalism.HermitianLatticesTheory.mass (stdForm H.E M) (stdLat H.E M)
def duStarH {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) : ℝ :=
  massH H R.k * (idxColLoc (H.g 0) R.k ^ R.f * idxColLoc (H.g 1) R.k ^ R.f) *
    ∏ ρ, dimV (fun i => (((hc ρ).u i : ℚ) : ℝ))
def GSplit {R : Ranks} (H : Host R) : Prop :=
  (∀ i, (placesOver H.E (H.g i)).ncard = Module.finrank ℚ H.E) ∧ ∀ i, 2 * R.f * R.k < H.g i - 1
def MassIntegral : Prop :=
  ∀ (R : Ranks) (H : Host R), GSplit H → ∃ N : ℕ, 0 < N ∧
    (N : ℝ) = massH H R.k * (idxColLoc (H.g 0) R.k ^ R.f * idxColLoc (H.g 1) R.k ^ R.f)
theorem exists_duStarH (hM : MassIntegral) {R : Ranks} (H : Host R) (hH : GSplit H) {Tau : Type} [Fintype Tau]
    (hc : Tau → HCParam R) : ∃ N : ℕ, 0 < N ∧ (N : ℝ) = duStarH H hc := by
  obtain ⟨N0, h0, h1⟩ := hM R H hH
  choose n hn hn' using fun ρ => dimV_hc (hc ρ)
  refine ⟨N0 * ∏ ρ, n ρ, Nat.mul_pos h0 (Finset.prod_pos fun ρ _ => hn ρ), ?_⟩
  unfold duStarH
  rw [← h1]
  push_cast
  congr 1
  exact Finset.prod_congr rfl fun ρ _ => hn' ρ
def duNat (hM : MassIntegral) {R : Ranks} (H : Host R) (hH : GSplit H) {Tau : Type} [Fintype Tau]
    (hc : Tau → HCParam R) : ℕ :=
  (exists_duStarH hM H hH hc).choose
def idxSigR (R : Ranks) (g : Fin 2 → ℕ) : ℝ := idxRowLoc (g 0) R.k R.m ^ R.f * idxRowLoc (g 1) R.k R.m ^ R.f
def volFor (R : Ranks) (g : Fin 2 → ℕ) {Tau : Type} [Fintype Tau] (dsig : Tau → ℝ) (Dst : ℝ) : ℝ :=
  Dst / (idxSigR R g * ∏ ρ, dsig ρ)
end Formalism.MainNotions.Inhab
end


