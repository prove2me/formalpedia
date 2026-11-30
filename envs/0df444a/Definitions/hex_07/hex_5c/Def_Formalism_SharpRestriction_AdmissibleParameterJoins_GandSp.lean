-- Prove2me | Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:47:42.960702+00:00
-- url     : https://prove2.me/theorems/075cd2b6-c519-4d6e-8aed-add6572df125
-- title:
--   Gand Sp
-- statement:
--   Definitions and structural lemmas for Gand Sp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSp.lean

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
section Core
variable (p : ℕ) [Fact p.Prime]
instance : CharZero (WW p) := by
  obtain ⟨q, hq⟩ := CharP.exists (WW p)
  rcases CharP.char_is_prime_or_zero (WW p) q with h | h
  · exfalso
    have h0 : ((q : ℕ) : WW p) = 0 := CharP.cast_eq_zero (WW p) q
    have h1 : ((q : ℕ) : kb p) = 0 := by
      have := congrArg (WittVector.constantCoeff (p := p) (R := kb p)) h0
      rw [map_natCast, map_zero] at this
      exact this
    have h2 : p ∣ q := (CharP.cast_eq_zero_iff (kb p) p q).mp h1
    have h3 : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp h2
    have h4 : ((p : ℕ) : WW p) = ((q : ℕ) : WW p) := congrArg (Nat.cast) h3
    exact WittVector.p_nonzero p (kb p) (h4.trans h0)
  · subst h
    exact CharP.charP_to_charZero (WW p)
instance : CharZero (K0 p) := charZero_of_injective_algebraMap (IsFractionRing.injective (WW p) (K0 p))
instance : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] ℂ_[p]).injective
def PhS (ι : Type) [Fintype ι] (be : MvPowerSeries (Fin 2) (K0 p)) : MvPowerSeries (ι ⊕ ι) (K0 p) :=
  ∑ e : ι, sub2 p be (X (Sum.inl e)) (X (Sum.inr e))
variable {p}
end Core
end Formalism.MainNotions.J


