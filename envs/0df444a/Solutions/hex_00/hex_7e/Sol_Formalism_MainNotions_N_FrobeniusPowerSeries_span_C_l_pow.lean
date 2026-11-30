-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.span_C_l_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:18.76964+00:00
-- url     : https://prove2.me/submissions/22e65740-c8d2-44fe-95c6-24a0c1fcee25

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_a7.hex_d1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_eq_unit_mul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (hl0 : (l : O) ≠ 0) (s : ℕ) :
    Ideal.span {(C (l : O) : O⟦X⟧) ^ s} = Ideal.span {C ϖ ^ (eO (O := O) l * s)} := by
  obtain ⟨v, hv⟩ := l_eq_unit_mul_pow hϖ hl0
  have h1 : (C (l : O) : O⟦X⟧) ^ s = C ((v : O) ^ s) * C ϖ ^ (eO (O := O) l * s) := by
    rw [hv, pow_mul, map_mul, map_pow, map_pow, mul_pow, ← map_pow]
  rw [h1, Ideal.span_singleton_mul_left_unit (((Units.isUnit v).pow s).map C)]
end Formalism.MainNotions.N.FrobeniusPowerSeries
