-- Prove2me | solution 1 for PositivityTheory.Xgf.NI.norm_int_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:28:08.541685+00:00
-- url     : https://prove2.me/submissions/c037d57e-82e7-4a54-80b5-18a8b7aa2af6

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Theorems.hex_77.hex_02.Thm_PositivityTheory_Xgf_NI_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NI
namespace PositivityTheory.Xgf.NI
theorem _root_.solution {E : Type} [Field E] [NumberField E] {p : Nat.Primes} (j : 𝓞 E →+* ℂ_[p]) (r : 𝓞 E) :
    ‖j r‖ ≤ 1 :=
  norm_le_one_of_isIntegral (map_isIntegral_int j (Algebra.IsIntegral.isIntegral r))
end PositivityTheory.Xgf.NI
