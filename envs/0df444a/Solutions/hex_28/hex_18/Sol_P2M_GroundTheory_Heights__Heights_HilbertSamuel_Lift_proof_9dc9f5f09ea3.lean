-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Lift_proof_9dc9f5f09ea3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:13.575035+00:00
-- url     : https://prove2.me/submissions/1102a0c3-4681-464e-b271-e75edc2ddb2d

import Mathlib
import Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_45.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace Lift
theorem _root_.solution (hKA : KH.KAmpStatement) (hNF : NefAmpleFibre.Statement) (hLM : LiftModel.Statement) :
    Lift.Statement := by
  intro K _ ι _ Ω _ _ y D α t I hI hV hbir ht hnef hnefQ
  classical
  let _ : LinearOrder K := LinearOrder.lift' _ (Fintype.equivFin K).injective
  let _ : ∀ k, LinearOrder (ι k) := fun k => LinearOrder.lift' _ (Fintype.equivFin (ι k)).injective
  have hnum : 0 < t.num := Rat.num_pos.mpr ht
  set p : ℕ := t.num.toNat with hp_def
  set q : ℕ := t.den with hq_def
  have hp : 1 ≤ p := by omega
  have hq : 1 ≤ q := t.den_pos
  have hpn : ((p : ℤ) : ℚ) = t.num := by
    rw [hp_def, Int.toNat_of_nonneg hnum.le]
  have htq : t = (p : ℚ) / q := by
    rw [hq_def, ← Int.cast_natCast, hpn]
    exact (Rat.num_div_den t).symm
  have hGen := hKA ℚ K ι I (KH.genIdeal y) D α q p hI (isProjVarF_map_of_isArithVar hV) hnefQ hq hp
  have hFib : ∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal ℓ y) (q • α + fun _ => (p : ℤ)) := by
    intro ℓ hℓ
    have h := hNF K ι Ω y D α q p ℓ hV hnef hq hp hℓ
    rwa [natCast_zsmul] at h
  have hGen2 := hKA ℚ K ι I (KH.genIdeal y) D α (2 * q) (2 * p - 1) hI (isProjVarF_map_of_isArithVar hV) hnefQ
    (by omega) (by omega)
  have hExtra : ∃ c : ℕ, 1 ≤ c ∧
      KH.AmpleV ℚ (KH.genIdeal y) (c • (q • α + fun _ => (p : ℤ)) - fun _ => 1) := by
    refine ⟨2, by norm_num, ?_⟩
    have he : (2 • (q • α + fun _ => (p : ℤ)) - fun _ => (1 : ℤ) : K → ℤ) =
        (2 * q) • α + fun _ => ((2 * p - 1 : ℕ) : ℤ) := by
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [he]
    exact hGen2
  obtain ⟨a, ι', _, x', ha, hmem, hgen, hbir'⟩ := hLM K ι Ω y D _ hV hbir hGen hExtra hFib
  obtain ⟨ι'', _, x'', hmem'', hli, hgen'', hbir''⟩ :=
    exists_linearIndependent_of_generates y _ x' hmem hgen hbir'
  refine ⟨a * q, _, ι'', inferInstance, x'', Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    fun k => ?_, hmem'', hli, hgen'', hbir''⟩
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Nat.cast_mul, htq]
  field_simp
  simp only [Pi.mul_apply, Pi.natCast_apply]
  push_cast
  ring
end Lift
end GroundTheory.Heights₂.Heights.HilbertSamuel
