-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_exists_clear_poly_e7f58e02fa86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:32:16.98906+00:00
-- url     : https://prove2.me/submissions/9a270457-7156-4483-87b8-f9a9975bc04f

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
theorem _root_.solution (Q : Polynomial G.Φ) : ∃ b : MRing (GlobalTheory (Fin (D + 1))), aeval G.x b ≠ 0 ∧
    ∃ F : Polynomial (MRing (GlobalTheory (Fin (D + 1)))),
      Polynomial.C (aeval G.x b) * Q = F.map (aeval G.x : MRing (GlobalTheory (Fin (D + 1))) →ₐ[ℤ] G.Φ).toRingHom := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b₁, hb₁, F₁, e₁⟩ := hp
    obtain ⟨b₂, hb₂, F₂, e₂⟩ := hq
    refine ⟨b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, Polynomial.C b₂ * F₁ + Polynomial.C b₁ * F₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← e₁, ← e₂]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  | monomial n c =>
    obtain ⟨a, b, hb, rfl⟩ := G.gen c
    refine ⟨b, hb, Polynomial.monomial n a, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
