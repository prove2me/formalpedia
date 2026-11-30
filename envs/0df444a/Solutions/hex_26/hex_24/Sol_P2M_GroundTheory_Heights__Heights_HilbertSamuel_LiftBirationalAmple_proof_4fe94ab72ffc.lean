-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_proof_4fe94ab72ffc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:19:12.95207+00:00
-- url     : https://prove2.me/submissions/c3c2191e-9d09-4a32-bbc3-697043b6f238

import Mathlib
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Theorems.hex_2b.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_mem_chartLat_one_9367e50677d3
import Theorems.hex_e9.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_mul_935b69ade724
import Theorems.hex_df.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_pow_7eb30ff1a3f0
import Theorems.hex_32.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_prod_d583a8fe1b3b
import Theorems.hex_76.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_var_b6c05d45b4c4
import Theorems.hex_b0.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_form_9f8824d3cbd2
import Theorems.hex_49.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_homog_X_unit_cf7759e76aee
import Theorems.hex_aa.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_intCast_ee90891685f3
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_80.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
import Theorems.hex_13.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_inv_ed241532238e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open LiftBirationalAmple
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftBirationalAmple
theorem _root_.solution (h : GeneratedNonzeroSection.Statement) : LiftBirationalAmple.Statement := by
  classical
  intro K _ _ ι _ _ Ω _ _ y D N c hvar hbir hc hample
  obtain ⟨q', hq', hgen, -⟩ := hample
  obtain ⟨s, hs, hs0⟩ := h K ι Ω y _ hgen

  have hrel : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hvar.2.1.2.2 k
    refine ⟨i, fun hy => hi ?_⟩
    rw [mCoordIdeal, RingHom.mem_ker]
    simp [mConeMap, aeval_X, hy]
  choose c0 hc0 using hrel
  refine ⟨q' * c, 1, Nat.mul_le_mul hq' hc, fun t ht => ?_⟩
  have hm : 1 ≤ t * q' := Nat.mul_le_mul ht hq'

  let E : (Σ k, ι k) → K → ℕ := fun p k => if k = p.1 then t * q' - 1 else t * q'
  let xx : (Σ k, ι k) → Ω := fun p => s ^ t * (y p * ∏ k, y ⟨k, c0 k⟩ ^ E p k)
  have hxx : ∀ p, xx p ∈ chartLat y ((t * (q' * c)) • N) 1 := by
    intro p
    have hy1 : ∀ k, y ⟨k, c0 k⟩ ^ E p k ∈ chartLat y (E p k • (Pi.single k (1 : ℤ) : K → ℤ)) 1 :=
      fun k => chartLat_pow (chartLat_var (y := y) ⟨k, c0 k⟩) _
    have hyp : y p ∈ chartLat y (Pi.single p.1 (1 : ℤ) : K → ℤ) 1 := chartLat_var (y := y) p
    have hpr := chartLat_prod Finset.univ (fun k => y ⟨k, c0 k⟩ ^ E p k)
      (fun k => E p k • (Pi.single k (1 : ℤ) : K → ℤ)) fun k _ => hy1 k
    have h1 := chartLat_mul (chartLat_pow hs t) (chartLat_mul hyp hpr)
    have hdeg : (t * (q' * c)) • N = t • (q' • (c • N - fun _ => (1 : ℤ))) +
        ((Pi.single p.1 (1 : ℤ) : K → ℤ) + ∑ k, E p k • (Pi.single k (1 : ℤ) : K → ℤ)) := by
      funext k
      have hs1 : (∑ b, E p b • (Pi.single b (1 : ℤ) : K → ℤ)) k = (E p k : ℤ) := by
        rw [Finset.sum_apply, Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb])
          (by simp)]
        simp
      by_cases hk : k = p.1
      · rw [hk] at hs1 ⊢
        rw [Pi.add_apply, Pi.add_apply, hs1]
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, E, if_true]
        simp only [nsmul_eq_mul]
        push_cast [Nat.cast_sub hm]
        ring
      · rw [Pi.add_apply, Pi.add_apply, hs1]
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hk, E, if_neg hk]
        simp only [nsmul_eq_mul]
        push_cast
        ring
    rw [hdeg]
    exact h1
  have hxx0 : ∀ k, xx ⟨k, c0 k⟩ ≠ 0 := by
    intro k
    refine mul_ne_zero (pow_ne_zero _ hs0) (mul_ne_zero (hc0 k) ?_)
    exact Finset.prod_ne_zero_iff.mpr fun k' _ => pow_ne_zero _ (hc0 k')
  have hratio : ∀ p : Σ k, ι k, xx p = y p / y ⟨p.1, c0 p.1⟩ * xx ⟨p.1, c0 p.1⟩ := by
    intro p
    show s ^ t * (y p * ∏ k, y ⟨k, c0 k⟩ ^ E p k) =
      y p / y ⟨p.1, c0 p.1⟩ * (s ^ t * (y ⟨p.1, c0 p.1⟩ * ∏ k, y ⟨k, c0 k⟩ ^ E p k))
    rw [div_mul_eq_mul_div, eq_div_iff (hc0 p.1)]
    ring

  let e := Fintype.equivFin (Σ k, ι k)
  refine ⟨Fintype.card (Σ k, ι k), fun j => xx (e.symm j), fun j => hxx _, ?_⟩
  set z : (Σ _ : Unit, Fin (Fintype.card (Σ k, ι k))) → Ω := fun p => xx (e.symm p.2) with hz
  have hzX : ∀ p : Σ k, ι k, aeval z (X ⟨(), e p⟩ : MRing (fun _ : Unit => Fin (Fintype.card (Σ k, ι k)))) = xx p := by
    intro p
    simp [hz]

  have hgen' : ∀ p : Σ k, ι k, IsRatio z (y p / y ⟨p.1, c0 p.1⟩) := by
    intro p
    refine ⟨fun _ => 1, X ⟨(), e p⟩, X ⟨(), e ⟨p.1, c0 p.1⟩⟩, homog_X_unit _, homog_X_unit _, ?_, ?_⟩
    · rw [hzX]; exact hxx0 p.1
    · rw [hzX, hzX]; exact hratio p
  have hring : ∀ w ∈ chartRingZ y c0, IsRatio z w := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact hgen' p
    | algebraMap r => simpa using IsRatio.intCast (z := z) r
    | add x x' _ _ hx hx' => exact hx.add hx'
    | mul x x' _ _ hx hx' => exact hx.mul hx'

  intro w
  obtain ⟨d, g, hh, hg, hhh, hh0, hgh⟩ := hbir w
  have hA := (mem_chartLat_one y).mp (chartLat_form (y := y) hg) c0 hc0
  have hB := (mem_chartLat_one y).mp (chartLat_form (y := y) hhh) c0 hc0
  have hP : ∏ k, y ⟨k, c0 k⟩ ^ (-(d k : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc0 k)
  have hw : w = (aeval y g * ∏ k, y ⟨k, c0 k⟩ ^ (-(d k : ℤ))) *
      (aeval y hh * ∏ k, y ⟨k, c0 k⟩ ^ (-(d k : ℤ)))⁻¹ := by
    rw [hgh, mul_assoc w, mul_inv_cancel_right₀ (mul_ne_zero hh0 hP)]
  rw [hw]
  exact (hring _ hA).mul (hring _ hB).inv
end LiftBirationalAmple
end GroundTheory.Heights₂.Heights.HilbertSamuel
