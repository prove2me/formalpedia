-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.dvd_pow_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:37.890143+00:00
-- url     : https://prove2.me/submissions/8596185f-a7fe-463e-a563-ce935612dfee

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
theorem _root_.solution (l : O) (hl : l ∈ IsLocalRing.maximalIdeal O) {r : O} (hr : r ≠ 0) :
    ∃ n : ℕ, r ∣ l ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  have hd : ϖ ∣ l := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hϖ
    rw [hϖ, Ideal.mem_span_singleton] at hl
    exact hl
  exact ⟨n, Units.mul_left_dvd.mpr (pow_dvd_pow_of_dvd hd n)⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
