-- Prove2me | solution 1 for P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:26:31.309745+00:00
-- url     : https://prove2.me/submissions/6c673619-4d44-42ff-a9ba-b99e02d22cc2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : redP P a ≠ 0) : IntAt P a := by
  by_contra h'
  exact h (reduction_eq_zero_of_not_integral P h')
end Formalism.L2.Col
