-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_restrict_4084a0ef93c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:31:05.454936+00:00
-- url     : https://prove2.me/submissions/677b06cf-cbfc-4e2c-a6e7-48210c86558e

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace IsVerticalDivisor
theorem _root_.solution {P H : Ideal (MRing ι O)} {ϖ : O} {b : K → ℤ} {f g : MRing ι O}
    (hD : IsVerticalDivisor P ϖ b f g) (hPH : P ≤ H) (hf : f ∉ H) (hg : g ∉ H) :
    IsVerticalDivisor H ϖ b f g :=
  IsVerticalDivisor.of_unit_off_special hD.degrees hf hg fun W hW hHW hrel hϖ => by
    obtain ⟨u, v, hu, hv, h⟩ := hD.unit_off_special W hW (hPH.trans hHW) hrel hϖ
    exact ⟨u, v, hu, hv, hPH h⟩
end IsVerticalDivisor
end GroundTheory.Heights₂.Heights.NumbersDVR
