-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:51:14.27063+00:00
-- url     : https://prove2.me/submissions/d09d9888-9912-418c-b75f-74e0fb8ad0da

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Theorems.hex_22.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exp_one_le_logR_51750e65ffb5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution {P : Ideal (MRing ι)} {n : ℕ} {Bd : Set ((Σ k, ι k) → ℂ)}
    (χ : SncChart P n Bd) {t : Fin n → ℂ} (ht : ‖t‖ ≤ 1 / 2) : 1 ≤ Real.log (χ.logR t) := by
  have h := exp_one_le_logR χ ht
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (χ.logR t) := Real.log_le_log (Real.exp_pos 1) h
end GroundTheory.Heights₂.Heights.NineStatements
