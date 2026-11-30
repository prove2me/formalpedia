-- Prove2me | solution 1 for Formalism.IndefR.NX.imaginary_generator_mul_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:40.633913+00:00
-- url     : https://prove2.me/submissions/3871a971-36d1-40f9-a088-c421498e2657

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_bb.hex_46.Thm_Formalism_IndefR_NX_sqrtMinusD_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)
namespace Formalism.IndefR.NX
theorem _root_.solution : D.host.xi0 * ((xiDen D : 𝓞 D.host.E) : D.host.E) = -1 := by
  have hN : ((Ideal.absNorm D.host.ccK : ℕ) : D.host.E) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact D.host.ccK_ne_bot
  have hs := sqrtMinusD_ne_zero D
  change D.host.xi0 * (((Ideal.absNorm D.host.ccK : ℕ) : D.host.E) * D.host.sqrtMinusD) = -1
  rw [Host.xi0]
  field_simp
end Formalism.IndefR.NX
