-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_exp_one_le_logR_51750e65ffb5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:13:01.518427+00:00
-- url     : https://prove2.me/submissions/901cb02a-be92-476d-b00b-a0d48892edc5

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound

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
    (χ : SncChart P n Bd) {t : Fin n → ℂ} (ht : ‖t‖ ≤ 1 / 2) : Real.exp 1 ≤ χ.logR t := by
  unfold SncChart.logR
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
  split_ifs
  · have h1 : ‖t i‖ ≤ 1 := (norm_le_pi_norm t i).trans (ht.trans (by norm_num))
    rw [one_div, Real.log_inv, Real.log_pow]
    have := Real.log_nonpos (norm_nonneg (t i)) h1
    push_cast
    linarith
  · exact le_rfl
end GroundTheory.Heights₂.Heights.NineStatements
