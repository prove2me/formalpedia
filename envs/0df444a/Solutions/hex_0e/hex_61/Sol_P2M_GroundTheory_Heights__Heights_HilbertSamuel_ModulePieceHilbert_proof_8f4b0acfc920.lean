-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ModulePieceHilbert_proof_8f4b0acfc920
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:27:55.33115+00:00
-- url     : https://prove2.me/submissions/cc744fb8-98ae-4132-9b7e-191198f7f87e

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
import Theorems.hex_2a.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_relFiltration_3a04a514bb10
import Theorems.hex_bf.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_chain_7e2f77115728
import Theorems.hex_18.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_22.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_pos
import Theorems.hex_8c.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_chain
import Theorems.hex_cf.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_colon_chain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ModulePieceHilbert
theorem _root_.solution : ModulePieceHilbert.Statement := by
  intro K _ ι _ J₁ J₂ N d hJ₁ hJ₂ hle hN hNJ hdim s
  classical
  obtain ⟨n, F, f, c, q, h0, hlast, hj⟩ := exists_relFiltration J₁ hJ₁ J₂ hJ₂ hle
  have hq : ∀ j, J₂ ≤ q j := le_colon_chain h0 fun j => ⟨(hj j).2.2.1, (hj j).2.2.2.2.2⟩
  have hNq : ∀ j, (N : MRing ι) ∈ q j := fun j => by
    rw [(hj j).2.2.2.2.2]
    have h1 : (N : MRing ι) * f j ∈ J₂ := hNJ _ (hj j).2.1
    rw [← h0] at h1
    exact le_chain (fun j => (hj j).2.2.1) j.castSucc h1
  choose a0 C hC hb using fun j =>
    factor_est hN (hj j).2.2.2.1 (hj j).2.2.2.2.1 (hNq j) (hq j) hdim s (c j)
  refine ⟨∑ j, a0 j + ∑ j, tdeg (c j), (∑ j, C j) * d, fun a ha => ?_⟩
  have ha0 : ∀ j k, a0 j ≤ a k := fun j k => by
    have h1 : a0 j ≤ ∑ j, a0 j := Finset.single_le_sum (f := a0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have := ha k
    omega
  have hca : ∀ j k, c j k ≤ (a + s) k := fun j k => by
    have h1 : c j k ≤ tdeg (c j) :=
      Finset.single_le_sum (f := c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : tdeg (c j) ≤ ∑ j, tdeg (c j) :=
      Finset.single_le_sum (f := fun j => tdeg (c j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := ha k
    simp only [Pi.add_apply]
    omega

  have hcard := modPieceCard_chain (a + s) J₁ n F f c q (h0 ▸ hJ₂) hlast
    (fun j => ⟨(hj j).1, (hj j).2.2.1, (hj j).2.2.2.2.2⟩) hca
  rw [h0] at hcard
  have hlog : Real.log (modPieceCard J₁ J₂ (a + s)) = ∑ j, lg (q j) (a + s - c j) := by
    rw [hcard, Nat.cast_prod, Real.log_prod]
    · rfl
    · intro j _
      exact_mod_cast (card_mPiece_pos _ _ hN (hNq j)).ne'

  have hfin : (topComps J₂ d).Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J₂).subset fun W h => h.1
  have hcount : ∀ W ∈ hfin.toFinset,
      ((multAt J₂ W : ℝ) - multAt J₁ W) = ∑ j, if q j = W then (1 : ℝ) else 0 := by
    intro W hW
    have h := multAt_sub_eq_count hJ₁ hle h0 hlast
      (fun j => ⟨(hj j).2.2.1, (hj j).2.2.2.1, (hj j).2.2.2.2.2⟩)
      ((Set.Finite.mem_toFinset hfin).mp hW).1
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    exact h'
  have hsum : (∑ᶠ W ∈ topComps J₂ d, ((multAt J₂ W : ℝ) - multAt J₁ W) * Real.log (charOf W) *
        (geoNum d W (fun _ k => (a k : ℤ)) : ℝ)) / (d.factorial : ℝ) =
      ∑ j, (if q j ∈ topComps J₂ d then appr (Real.log (charOf (q j))) d (q j) a else 0) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.sum_congr rfl fun W hW => by rw [hcount W hW]]
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Set.Finite.mem_toFinset, appr]
    split_ifs <;> simp
  rw [hlog, hsum, ← Finset.sum_sub_distrib]
  have hX : (0 : ℝ) < (tdeg a : ℝ) + 1 := by positivity
  have hfinal : (∑ j, C j) * d * ((tdeg a : ℝ) + 1) ^ (d - 1) ≤
      (∑ j, C j) * d * ((tdeg a : ℝ) + 1) ^ d / ((tdeg a : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      simp
    · rw [mul_div_assoc, show ((tdeg a : ℝ) + 1) ^ d / ((tdeg a : ℝ) + 1) = ((tdeg a : ℝ) + 1) ^ (d - 1) by
        rw [div_eq_iff hX.ne', ← pow_succ, Nat.sub_add_cancel hd0]]
  change _ ≤ (∑ j, C j) * d * ((tdeg a : ℝ) + 1) ^ d / ((tdeg a : ℝ) + 1)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans hfinal
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hb j a (fun k => ha0 j k)
end ModulePieceHilbert
end GroundTheory.Heights₂.Heights.HilbertSamuel
