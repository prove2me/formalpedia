-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.rho_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:15.404025+00:00
-- url     : https://prove2.me/submissions/c5aaae47-7b88-4fb1-bfff-a0a20dc2f928

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_63.hex_02.Thm_DualFramesAlt_EigenUniformiser_rho_rho_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (δ : Δ) : D.ρ δ (pi1 D hs) = (D.ω δ : O) • pi1 D hs := by
  unfold pi1
  rw [map_smul, map_sum]
  simp_rw [map_smul, rho_rho_X]
  have key : ∑ ε, (((D.ω ε)⁻¹ : Oˣ) : O) • D.ρ (δ * ε) X =
      (D.ω δ : O) • ∑ η, (((D.ω η)⁻¹ : Oˣ) : O) • D.ρ η X := by
    conv_rhs => rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft δ)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [smul_smul]
    congr 1
    have hu : (D.ω ε)⁻¹ = D.ω δ * (D.ω (δ * ε))⁻¹ := by
      rw [map_mul, mul_inv, mul_inv_cancel_left]
    rw [hu, Units.val_mul]
  rw [key]
  exact smul_comm _ _ _
end DualFramesAlt.EigenUniformiser
