-- Prove2me | solution 1 for UpperTheory.V.CongNum.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:29.257503+00:00
-- url     : https://prove2.me/submissions/e6316342-42b1-47d9-8882-ad34cfc9d8f6

import Mathlib
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_99.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CongNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.CongNum
namespace UpperTheory.V.CongNum
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ) {x : ℂ} (hx : IsIntegral ℤ x) : ‖ι.symm x‖ ≤ 1 := by
  have h0 : IsIntegral ℤ (ι.symm x) := by
    convert map_isIntegral_int (ι.symm : ℂ →+* PadicAlgCl l) hx using 1 <;> first | exact Subsingleton.elim _ _ | rfl
  have h1 : IsIntegral (NormedField.valuation (K := PadicAlgCl l)).integer (ι.symm x) := h0.tower_top
  have h2 := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl l))).mem_of_integral h1
  have h3 : ‖ι.symm x‖₊ ≤ 1 := h2
  exact_mod_cast h3
end UpperTheory.V.CongNum
