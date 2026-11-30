-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:16.86826+00:00
-- url     : https://prove2.me/submissions/69fe155a-9c6e-4ae3-9fb2-48b12b7bd3c4

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_bd.hex_99.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n)
    (h : ∀ x : CP N, fsNormPoly n P x = 0) : P = 0 := by
  have hv : ∀ v : Fin (N + 1) → ℂ, v ≠ 0 → eval v P = 0 := by
    intro v hv
    have := h (Projectivization.mk ℂ v hv)
    rw [fsNormPoly_mk hP v hv, div_eq_zero_iff, norm_eq_zero] at this
    exact this.resolve_right (pow_pos (euclideanNorm_pos hv) n).ne'
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  by_cases h0 : v = 0
  · subst h0
    have hw : (Pi.single 0 1 : Fin (N + 1) → ℂ) ≠ 0 := by simp
    have h1 : eval ((0 : ℂ) • (Pi.single 0 1 : Fin (N + 1) → ℂ)) P =
        (0 : ℂ) ^ n * eval (Pi.single 0 1) P := evalAt_smul (RingHom.id ℂ) hP 0 _
    rw [zero_smul, hv _ hw, mul_zero] at h1
    exact h1
  · exact hv v h0
end GroundTheory.Heights₂.Heights.CP
