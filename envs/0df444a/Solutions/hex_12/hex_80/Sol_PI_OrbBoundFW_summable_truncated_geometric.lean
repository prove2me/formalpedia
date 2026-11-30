-- Prove2me | solution 1 for PI.OrbBoundFW.summable_truncated_geometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:25.486185+00:00
-- url     : https://prove2.me/submissions/6743c75b-8fab-44e3-8311-9c8424e044ae

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution (x l : ℝ) (hl : 1 < l) (c : ℕ → ℝ) (hc : ∀ e, 0 ≤ c e) (P : ℕ → Prop) [DecidablePred P] :
    Summable fun e : ℕ => if P e then max (x / l ^ e - c e) 0 else 0 := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hq0 : (0 : ℝ) ≤ 1 / l := one_div_nonneg.2 hl0.le
  have hq1 : 1 / l < 1 := (div_lt_one hl0).2 hl
  have hg : Summable (fun e : ℕ => |x| * (1 / l) ^ e) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left |x|
  refine Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) hg
  · split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  · have hpow : (0 : ℝ) < l ^ e := pow_pos hl0 e
    have h2 : (0 : ℝ) ≤ |x| * (1 / l) ^ e := mul_nonneg (abs_nonneg x) (pow_nonneg hq0 e)
    have h1 : x / l ^ e ≤ |x| * (1 / l) ^ e := by
      rw [one_div_pow, ← div_eq_mul_one_div]
      first
        | exact div_le_div_of_nonneg_right (le_abs_self x) hpow.le
        | exact (div_le_div_iff_of_pos_right hpow).2 (le_abs_self x)
        | exact (div_le_div_right hpow).2 (le_abs_self x)
    split_ifs
    · exact max_le (by linarith [hc e]) h2
    · exact h2
end PI.OrbBoundFW
