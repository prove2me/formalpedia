-- Prove2me | solution 1 for Formalism.L2.NC.val_root_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:28:15.542102+00:00
-- url     : https://prove2.me/submissions/fa86626b-2efd-457e-890b-4bc33a937361

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace Formalism.L2.NC
theorem _root_.solution (A : ValuationSubring Ω) {x : Ω} {N : ℕ} (hN : N ≠ 0) (hx : x ^ N = 1) : A.valuation x = 1 := by
  have h := congrArg A.valuation hx
  rw [map_pow, map_one] at h
  rcases lt_trichotomy (A.valuation x) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hN).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hN).ne'
end Formalism.L2.NC
