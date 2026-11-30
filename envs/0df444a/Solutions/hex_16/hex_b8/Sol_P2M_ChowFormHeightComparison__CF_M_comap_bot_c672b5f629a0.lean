-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_M_comap_bot_c672b5f629a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:45.968588+00:00
-- url     : https://prove2.me/submissions/146805bf-8266-46d4-85b6-88d89765f391

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
namespace ChowFormHeightComparison₂.CF.M
theorem _root_.solution {W : Ideal (MvPolynomial (Fin m) K)} (hW : W ≠ ⊤) : (W.comap φ).comap CC = ⊥ := by
  refine le_bot_iff.1 fun a ha => ?_
  by_contra h0
  rw [Ideal.mem_comap, Ideal.mem_comap, map_C] at ha
  exact hW (W.eq_top_of_isUnit_mem ha ((IsUnit.mk0 _ (by simpa using h0)).map C))
end ChowFormHeightComparison₂.CF.M
