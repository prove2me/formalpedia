-- Prove2me | Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:37:59.832883+00:00
-- url     : https://prove2.me/theorems/a8f3b7e6-7e5c-4be2-887e-2e6148339518
-- title:
--   In Class Of Exp
-- statement:
--   Definitions and structural lemmas for In Class Of Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InClassOfExp.lean

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_70.hex_3c.Thm_Formalism_FG_SolveVAux_low_mul_sub
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_3c.hex_ba.Thm_Formalism_InvariantFactorPaths_G7_eq_of_low
import Theorems.hex_e8.hex_c9.Thm_Formalism_InvariantFactorPaths_G7_exp_term
import Theorems.hex_de.hex_17.Thm_Formalism_InvariantFactorPaths_G7_low_sum
import Theorems.hex_b3.hex_70.Thm_Formalism_InvariantFactorPaths_G7_sum_triangle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Finset
open Formalism.InvariantFactorPaths.G7 (low_sum expSum exp_term sum_triangle eq_of_low)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff low_mul_sub)
section IntRLemmas
variable {ι K : Type} [Field K] {R : Subring K}
end IntRLemmas
section Exp
variable {ι K : Type} [Field K]
def expK (f : MvPowerSeries ι K) : MvPowerSeries ι K :=
  fun n => ∑ k ∈ range (n.degree + 1), ((k.factorial : K))⁻¹ * MvPowerSeries.coeff n (f ^ k)
end Exp
end Formalism.MainNotions.FormalGroupSystem.Pf


