-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_BoundedHomogeneousZero_proof_9fdfa186a93d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:28.690953+00:00
-- url     : https://prove2.me/submissions/8e56c319-9146-4700-a6dd-9aa741e11ab1

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_8b.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PBoundedHomogeneousZero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
universe u
namespace GroundTheory.Heights₂.Heights
namespace BoundedHomogeneousZero
theorem _root_.solution : BoundedHomogeneousZero.Statement.{u} := by
  intro X D g ⟨C, hC⟩ hD

  have iter : ∀ (k : ℕ) (x : X), g (D^[k] x) = 4 ^ k * g x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hD, ih, pow_succ]
      ring
  funext x
  simp only [Pi.zero_apply]
  by_contra hx
  have hpos : 0 < |g x| := abs_pos.mpr hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / |g x|) (by norm_num : (1 : ℝ) < 4)
  have hle : (4 : ℝ) ^ k * |g x| ≤ C := by
    have := hC (D^[k] x)
    rwa [iter, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)] at this
  have : C < (4 : ℝ) ^ k * |g x| := (div_lt_iff₀ hpos).mp hk
  linarith
end BoundedHomogeneousZero
end GroundTheory.Heights₂.Heights
