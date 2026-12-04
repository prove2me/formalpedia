-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.norm_minpoly_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:12:15.197516+00:00
-- url     : https://prove2.me/submissions/c5011b40-1088-46d2-85bf-ce8a46b9b786

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (y : PadicAlgCl p) {i : ℕ} (hi : i ≤ (minpoly ℚ_[p] y).natDegree) :
    ‖(minpoly ℚ_[p] y).coeff i‖ ≤ ‖y‖ ^ ((minpoly ℚ_[p] y).natDegree - i) := by
  set q := minpoly ℚ_[p] y with hq
  rcases hi.lt_or_eq with hi | hi
  · have h1 : ‖q.coeff i‖ ^ (1 / (q.natDegree - i : ℝ)) ≤ ‖y‖ := by
      have e : ‖y‖ = spectralValue q := rfl
      rw [e, ← spectralValueTerms_of_lt_natDegree _ hi]
      exact le_ciSup (spectralValueTerms_bddAbove _) i
    have hpos : (0 : ℝ) < (q.natDegree - i : ℝ) := by
      have : (i : ℝ) < q.natDegree := by exact_mod_cast hi
      linarith
    have hcast : ((q.natDegree - i : ℕ) : ℝ) = (q.natDegree - i : ℝ) := by
      rw [Nat.cast_sub hi.le]
    calc ‖q.coeff i‖ = (‖q.coeff i‖ ^ (1 / (q.natDegree - i : ℝ))) ^ ((q.natDegree - i : ℕ) : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), hcast, one_div, inv_mul_cancel₀ hpos.ne', Real.rpow_one]
      _ ≤ ‖y‖ ^ ((q.natDegree - i : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (Nat.cast_nonneg _)
      _ = ‖y‖ ^ (q.natDegree - i) := Real.rpow_natCast _ _
  · rw [hi, Nat.sub_self, pow_zero, (minpoly.monic (Algebra.IsIntegral.isIntegral y)).coeff_natDegree,
      norm_one]
end GroundTheory.PAdicHodge.ACris
