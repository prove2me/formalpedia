-- Prove2me | solution 1 for Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_pow_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:33.520745+00:00
-- url     : https://prove2.me/submissions/cef394bc-645c-40c6-820d-1707ba4acd80

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Theorems.hex_6c.hex_11.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_coeff_X_pow_mul_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
theorem _root_.solution {Y : PowerSeries O} (hY : constantCoeff Y = 0) {n d : ℕ} (h : d < n)
    (p : PowerSeries O) : coeff d (Y ^ n * p) = 0 := by
  obtain ⟨Z, rfl⟩ := PowerSeries.X_dvd_iff.mpr hY
  rw [mul_pow, mul_assoc]
  exact coeff_X_pow_mul_lt h _
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
