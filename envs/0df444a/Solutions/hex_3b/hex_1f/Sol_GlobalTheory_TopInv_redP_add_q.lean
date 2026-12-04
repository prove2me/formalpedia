-- Prove2me | solution 1 for GlobalTheory.TopInv.redP_add_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:00:27.972371+00:00
-- url     : https://prove2.me/submissions/34ccea4e-46f9-4d89-a01d-4371d38336be

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_27.hex_7d.Thm_GlobalTheory_TopInv_intAt_add_iff
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_d6.hex_5d.Thm_GlobalTheory_TopInv_intAt_of_div
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (a : E) {z : E} (hz : IntAt P (z / q)) :
    redP P (a + z) = redP P a := by
  by_cases ha : IntAt P a
  · rw [reduction_add ha (intAt_of_div hq0 hz)]
    have h1 : redP P z = 0 := by
      have h2 : redP P (q : E) = 0 := by
        have := reduction_coe P (q : 𝓞 E)
        rw [map_natCast] at this
        rw [this, Ideal.Quotient.eq_zero_iff_mem]
        exact hq
      have := reduction_mul (intAt_nat q) hz
      rwa [mul_div_cancel₀ _ hq0, h2, zero_mul] at this
    rw [h1, add_zero]
  · rw [reduction_eq_zero_of_not_integral P ha, reduction_eq_zero_of_not_integral P fun h => ha ((intAt_add_iff (intAt_of_div hq0 hz)).1 h)]
end GlobalTheory.TopInv
