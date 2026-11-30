-- Prove2me | Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:52:23.049908+00:00
-- url     : https://prove2.me/theorems/5308b21d-cb10-57a6-b9a8-c8dd1495ff29
-- title:
--   PVert Point Surj
-- statement:
--   Definitions and structural lemmas for PVert Point Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_41.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_form_of_mem_chartRingZ_91d68050c7c5
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_6b.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_add_2d3327af7291
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_5b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
import Theorems.hex_79.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_zero_c2b9f7cb237e
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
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
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']
theorem homogDeg {f : MRing (fun _ : Unit => T)} {a b : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (h : a = b) : IsMultiHomog f (fun _ => b) :=
  HilbertSamuel.SectionBounded.homog_congr hf fun _ => h
theorem homogMul {f g : MRing (fun _ : Unit => T)} {a b : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (hg : IsMultiHomog g (fun _ => b)) : IsMultiHomog (f * g) (fun _ => a + b) :=
  HilbertSamuel.SectionBounded.homog_congr (HilbertSamuel.SectionBounded.homog_mul hf hg) fun _ => rfl
theorem homogXt (t : T) : IsMultiHomog (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) (fun _ => 1) :=
  HilbertSamuel.SectionBounded.homog_congr (HilbertSamuel.SectionBounded.homog_X _) fun k => by
    cases k; simp
theorem homogXtPow (t : T) (n : ℕ) :
    IsMultiHomog ((X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ n) (fun _ => n) :=
  HilbertSamuel.SectionBounded.homog_congr (HilbertSamuel.SectionBounded.homog_pow (homogXt t) n)
    fun _ => by simp
theorem exists_form (y : (Σ _ : Unit, T) → K') (t : T) (ht : y ⟨(), t⟩ ≠ 0) (c : curveRing y) :
    ∃ (e : ℕ) (g : MRing (fun _ : Unit => T)), IsMultiHomog g (fun _ => e) ∧
      aeval y g = (c : K') * y ⟨(), t⟩ ^ e := by
  have hc : (c : K') ∈ chartRingZ y (fun _ => t) := mem_curveRing.mp c.2 (fun _ => t) (fun _ => ht)
  obtain ⟨δ, g, hg, hgy⟩ :=
    HilbertSamuel.SectionBounded.exists_form_of_mem_chartRingZ y (fun _ => t) (fun _ => ht) hc
  refine ⟨δ (), g, HilbertSamuel.SectionBounded.homog_congr hg fun k => by cases k; rfl, ?_⟩
  rw [hgy, Fintype.prod_unique]
def formSet (y : (Σ _ : Unit, T) → K') (t : T) (Q : Ideal (MRing (fun _ : Unit => T))) :
    Set (curveRing y) :=
  {c | ∃ (e : ℕ) (g : MRing (fun _ : Unit => T)), IsMultiHomog g (fun _ => e) ∧
    aeval y g = (c : K') * y ⟨(), t⟩ ^ e ∧ g ∈ Q}
theorem formSet_add (y : (Σ _ : Unit, T) → K') (t : T) (Q : Ideal (MRing (fun _ : Unit => T)))
    {c1 c2 : curveRing y} (h1 : c1 ∈ formSet y t Q) (h2 : c2 ∈ formSet y t Q) :
    c1 + c2 ∈ formSet y t Q := by
  obtain ⟨e1, g1, hg1, hv1, hQ1⟩ := h1
  obtain ⟨e2, g2, hg2, hv2, hQ2⟩ := h2
  have H1 := homogMul hg1 (homogXtPow t e2)
  have H2 := homogDeg (homogMul hg2 (homogXtPow t e1)) (show e2 + e1 = e1 + e2 by omega)
  have H3 := HilbertSamuel.SectionBounded.homog_add H1 H2
  rw [formSet, Set.mem_ofPred_eq]
  refine ⟨e1 + e2, _, H3, ?_, Q.add_mem (Q.mul_mem_right _ hQ1) (Q.mul_mem_right _ hQ2)⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, hv1, hv2, Subring.coe_add]
  ring
theorem formSet_zero (y : (Σ _ : Unit, T) → K') (t : T) (Q : Ideal (MRing (fun _ : Unit => T))) :
    (0 : curveRing y) ∈ formSet y t Q := by
  rw [formSet, Set.mem_ofPred_eq]
  exact ⟨0, 0, HilbertSamuel.SectionBounded.homog_zero _, by simp, Q.zero_mem⟩
theorem formSet_mul (y : (Σ _ : Unit, T) → K') (t : T) (ht : y ⟨(), t⟩ ≠ 0)
    (Q : Ideal (MRing (fun _ : Unit => T))) (c : curveRing y) {c2 : curveRing y}
    (h2 : c2 ∈ formSet y t Q) : c * c2 ∈ formSet y t Q := by
  obtain ⟨e2, g2, hg2, hv2, hQ2⟩ := h2
  obtain ⟨e, h, hh, hv⟩ := exists_form y t ht c
  have H := homogMul hh hg2
  rw [formSet, Set.mem_ofPred_eq]
  refine ⟨e + e2, _, H, ?_, Q.mul_mem_left _ hQ2⟩
  rw [map_mul, hv, hv2, Subring.coe_mul]
  ring
def formIdeal (y : (Σ _ : Unit, T) → K') (t : T) (ht : y ⟨(), t⟩ ≠ 0)
    (Q : Ideal (MRing (fun _ : Unit => T))) : Ideal (curveRing y) where
  carrier := formSet y t Q
  add_mem' := fun h1 h2 => formSet_add y t Q h1 h2
  zero_mem' := formSet_zero y t Q
  smul_mem' := fun c _ h2 => formSet_mul y t ht Q c h2
end VerticalPointSurjective
end
end GroundTheory.Heights₂.Heights


