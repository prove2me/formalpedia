-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.den_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:16.44826+00:00
-- url     : https://prove2.me/submissions/6893606b-9bf3-4e01-b18e-f09d2c81e0af

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (x : LL) :
    ∃ (N : ℕ) (a : O), algebraMap O LL (ϖ ^ N) * x = algebraMap O LL a := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := O) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨N, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  refine ⟨N, ((u⁻¹ : Oˣ) : O) * a, ?_⟩
  have h1 : algebraMap O LL ((u : O) * ϖ ^ N) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective O LL)]
    exact hs0
  rw [mul_div_assoc', div_eq_iff h1, ← map_mul, ← map_mul]
  congr 1
  calc ϖ ^ N * a = ((u⁻¹ : Oˣ) : O) * (u : O) * (ϖ ^ N * a) := by rw [Units.inv_mul, one_mul]
    _ = _ := by ring
end Formalism.ExponentWindows.G.BR
