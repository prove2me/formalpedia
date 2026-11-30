-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:20:57.175129+00:00
-- url     : https://prove2.me/submissions/13e2ba42-6ff5-453e-9554-18f3f9638f99

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
import Theorems.hex_55.hex_54.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869
import Theorems.hex_a3.hex_af.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_chartPrimeB_710d15333908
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointChart
theorem _root_.solution (y : (Σ _ : Unit, T) → K') {t : T} {W : Ideal (MRing (fun _ : Unit => T))}
    (hPW : mCoordIdeal y ≤ W) (hWp : W.IsPrime) (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W)
    (hyt : y ⟨(), t⟩ ≠ 0) : curvePtIdeal y W = chartPrimeB y t W hyt := by
  apply le_antisymm
  · rw [curvePtIdeal, Ideal.span_le]
    rintro b ⟨δ, g, h, hg, hh, hgW, hhW, hb⟩
    obtain ⟨e, k, hk, hbk⟩ := exists_rep y hyt (mem_chart y hyt b)
    have hδ : δ = fun _ => δ () := funext fun u => by cases u; rfl
    rw [hδ] at hg hh
    have hkh : k * h ∈ W := mem_of_aeval_eq y hPW (form_mul (form_X_pow t e) hg) (form_mul hk hh) rfl
      (by simp only [map_mul, map_pow, aeval_X]; linear_combination (-(y ⟨(), t⟩ ^ e)) * hb + (aeval y h) * hbk) (W.mul_mem_left _ hgW)
    exact ⟨e, k, hk, (hWp.mem_or_mem hkh).resolve_right hhW, hbk⟩
  · intro b hb
    obtain ⟨d, g, hg, hgW, hd⟩ := mem_chartPrimeB.mp hb
    apply Ideal.subset_span
    have hX : IsMultiHomog ((X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ d) (fun _ => d) := form_X_pow t d
    have hXW : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ d ∉ W := fun h => ht (hWp.mem_of_pow_mem _ h)
    have hv : (b : K') * aeval y ((X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ d) = aeval y g := by
      rw [map_pow, aeval_X]
      exact hd
    exact ⟨fun _ => d, g, _, hg, hX, hgW, hXW, hv⟩
end GroundTheory.Heights₂.Heights.VerticalPointChart
