-- Prove2me | solution 1 for BaseChangeColon.BC.mem_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:26.832352+00:00
-- url     : https://prove2.me/submissions/cb692a5c-8253-4c34-8969-1f4150b1d7f1

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_43.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumBaseChange
import Definitions.hex_20.hex_79.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlatColon
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
import Definitions.hex_3b.hex_61.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IsModelOverRamifiedBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] {ϖ : O} {ϖ' : O'} {u : O'ˣ} {e : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsDiscreteValuationRing O']
namespace BaseChangeColon.BC
theorem _root_.solution {σ : Type} (he : 0 < e) (h : algebraMap O O' ϖ = u * ϖ' ^ e)
    (W : Ideal (MvPolynomial σ O')) (hW : C ϖ' ∈ W) :
    MvPolynomial.map (algebraMap O O') (C ϖ) ∈ W := by
  rw [map_C, h, C_mul, C_pow]
  exact W.mul_mem_left _ (W.pow_mem_of_mem hW e he)
end BaseChangeColon.BC
