-- Prove2me | solution 1 for GlobalTheory.TypeValues.intValuation_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:00:47.941403+00:00
-- url     : https://prove2.me/submissions/ff110134-940b-4267-abdf-0f42f6995fb0

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.TypeValues
theorem _root_.solution {v : HeightOneSpectrum (𝓞 L)} {a : 𝓞 L} (h1 : a ∈ v.asIdeal) (h2 : a ∉ v.asIdeal ^ 2) :
    v.intValuation a = WithZero.exp (-1 : ℤ) := by
  have h0 : v.intValuation a ≠ 0 := v.intValuation_ne_zero a (by rintro rfl; exact h2 (zero_mem _))
  have h3 := (v.intValuation_le_pow_iff_mem a 1).2 (by rwa [pow_one])
  have h4 := mt (v.intValuation_le_pow_iff_mem a 2).1 h2
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h3 h4
  rw [← WithZero.exp_log h0]
  congr 1
  push_cast at h3 h4
  omega
end GlobalTheory.TypeValues
