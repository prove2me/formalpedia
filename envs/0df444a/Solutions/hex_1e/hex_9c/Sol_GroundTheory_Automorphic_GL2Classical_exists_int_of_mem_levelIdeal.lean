-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_int_of_mem_levelIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:17.001284+00:00
-- url     : https://prove2.me/submissions/916375c4-a3ba-476c-84b9-e51fd1aa0ea0

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_01.hex_af.Thm_GroundTheory_Automorphic_GL2Classical_exists_int_of_mem_integralFiniteAdeles
import Theorems.hex_ea.hex_75.Thm_GroundTheory_Automorphic_GL2Classical_mem_levelIdeal_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (N : ℕ) [NeZero N] {x : ℚ}
    (hx : algebraMap ℚ 𝔸f x ∈ levelIdeal N) : ∃ m : ℤ, x = N * m := by
  rw [mem_levelIdeal_iff] at hx
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have : (((levelUnit N)⁻¹ : 𝔸fˣ) : 𝔸f) * algebraMap ℚ 𝔸f x = algebraMap ℚ 𝔸f (x / N) := by
    rw [levelUnit, ← map_inv, FiniteAdeleRing.unitEmbedding_apply, ← map_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, div_eq_mul_inv, mul_comm]
  rw [this] at hx
  obtain ⟨m, hm⟩ := exists_int_of_mem_integralFiniteAdeles hx
  refine ⟨m, ?_⟩
  rw [← hm]
  field_simp
end GroundTheory.Automorphic.GL2Classical
