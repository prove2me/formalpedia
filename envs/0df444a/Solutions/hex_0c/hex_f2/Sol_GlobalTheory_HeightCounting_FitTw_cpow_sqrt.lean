-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FitTw.cpow_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:06:34.916611+00:00
-- url     : https://prove2.me/submissions/c0f5eee8-b496-478c-b661-1b8778ac5c1b

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1
namespace GlobalTheory.HeightCounting.FitTw
theorem _root_.solution (q r t : ℕ) :
    ((q : ℕ) : ℂ) ^ ((((t : ℝ) - 1) / 2 + (1 - ((r + t : ℕ) : ℝ)) / 2 : ℝ) : ℂ) = (Real.sqrt q : ℂ) ^ (-(r : ℤ)) := by
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have e : (((t : ℝ) - 1) / 2 + (1 - ((r + t : ℕ) : ℝ)) / 2 : ℝ) = (1 / 2 : ℝ) * ((-(r : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [e, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow h0, Real.rpow_mul h0, Real.rpow_intCast, Real.sqrt_eq_rpow,
    Complex.ofReal_zpow]
end GlobalTheory.HeightCounting.FitTw
