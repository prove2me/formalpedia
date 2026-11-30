-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence.LowMM.mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:32:35.630921+00:00
-- url     : https://prove2.me/submissions/56d15b06-84a9-4c47-a47d-d08f28fab90c

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Theorems.hex_d5.hex_02.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sum
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
namespace LowMM
theorem _root_.solution {f g : PowerSeries C} (hf : LowMM V f) (hg : IntS V g) : LowMM V (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine mm_sum _ _ fun p hp => mm_mul_ge (hf p.1 ?_) (hg (Finsupp.single () p.2))
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  omega
end LowMM
end Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
