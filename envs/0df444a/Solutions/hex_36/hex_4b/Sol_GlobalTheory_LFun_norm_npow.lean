-- Prove2me | solution 1 for GlobalTheory.LFun.norm_npow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:08:18.11074+00:00
-- url     : https://prove2.me/submissions/310ae785-df16-4871-ab0a-213a57423534

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LFun
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) :
    ‖npow w z‖ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos (one_lt_absNorm w).bot_lt z
end GlobalTheory.LFun
