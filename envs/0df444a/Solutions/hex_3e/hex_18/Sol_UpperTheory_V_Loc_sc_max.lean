-- Prove2me | solution 1 for UpperTheory.V.Loc.sc_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:55.346938+00:00
-- url     : https://prove2.me/submissions/7ac0b0e6-1bf4-44bc-aef8-66c1931465a9

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_f8.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothComplA
import Theorems.hex_1e.hex_e7.Thm_GlobalTheory_FormalIsogeny_mem_maximalIdeal_iff_constantCoeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc
namespace UpperTheory.V.Loc
theorem _root_.solution (E : Type) [Field E] (n : ℕ) (g : MvPowerSeries (Fin n) E) :
    g ∈ maximalIdeal (MvPowerSeries (Fin n) E) ↔ MvPowerSeries.constantCoeff g = 0 := by
  rw [GlobalTheory.FormalIsogeny.mem_maximalIdeal_iff_constantCoeff, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
end UpperTheory.V.Loc
