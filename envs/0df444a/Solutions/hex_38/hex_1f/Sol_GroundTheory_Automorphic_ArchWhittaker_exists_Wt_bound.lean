-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_Wt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:58.805425+00:00
-- url     : https://prove2.me/submissions/b093a954-6b32-4a0b-b954-c8aef5d0740c

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_38.hex_ee.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b
import Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
import Theorems.hex_d0.hex_57.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_of
import Theorems.hex_ba.hex_30.Thm_GroundTheory_Automorphic_ArchWhittaker_norm_AdL_aT_inv_le
import Theorems.hex_e5.hex_ef.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsSmoothContinuous_exists_norm_map_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) :
    ∃ (C : ℝ) (N : ℕ), ∀ t ≥ 0, ‖Wt σ l u t‖ ≤ C * Real.exp (2 * t) ^ N := by
  obtain ⟨C, N, hC⟩ := hl.exists_norm_map_le (norm_πσ_le σ) hu
  refine ⟨|C| * 2 ^ N, N, fun t ht => ?_⟩
  have h1 := hC (aT t)
  have e : Wt σ l u t = l (hGL2.smoothMap (πσ σ) hu (aT t)) := by
    rw [Wt, lT_of (isSm_map σ hu _)]; rfl
  rw [e]
  have h2 : (1 + ‖hGL2.AdL (aT t)⁻¹‖) ^ N ≤ (2 * Real.exp (2 * t)) ^ N := by
    have h3 := norm_AdL_aT_inv_le t
    rw [abs_of_nonneg ht] at h3
    have h4 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    gcongr
    linarith
  calc ‖l (hGL2.smoothMap (πσ σ) hu (aT t))‖ ≤ C * (1 + ‖hGL2.AdL (aT t)⁻¹‖) ^ N := h1
    _ ≤ |C| * (1 + ‖hGL2.AdL (aT t)⁻¹‖) ^ N := by gcongr; exact le_abs_self C
    _ ≤ |C| * (2 * Real.exp (2 * t)) ^ N := by gcongr
    _ = |C| * 2 ^ N * Real.exp (2 * t) ^ N := by rw [mul_pow]; ring
end GroundTheory.Automorphic.ArchWhittaker
