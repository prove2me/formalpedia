-- Prove2me | solution 1 for GlobalTheory.SplitIdem.singleAt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:43:50.302132+00:00
-- url     : https://prove2.me/submissions/74f61518-14ef-466b-8398-7d552726aae0

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitIdem
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitIdem
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L⁺)) (t : v.adicCompletion L⁺) :
    singleAt (L := L) v t v = t := by
  classical
  show Pi.single v t v = t
  exact Pi.single_eq_same v t
end GlobalTheory.SplitIdem
