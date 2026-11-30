-- Prove2me | Definitions.hex_a8.hex_71.Def_CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q00_q01
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q00_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T22:03:47.89907+00:00
-- url     : https://prove2.me/theorems/a87161f6-3571-4225-b65e-f0a8d30191a8
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3).lean)

import Definitions.hex_1f.hex_14.Def_CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q00_q00

namespace GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0052Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem centerDLower_denominators : DenominatorsPositive centerDLowerInput := by
  unfold DenominatorsPositive
  decide +kernel

theorem centerDLower_yBox_eq : (yBox centerDLowerInput).d0 = centerDLowerYBox := by decide +kernel

theorem centerDLower_contains :
    centerDLowerYBox.Contains (Y (lower E8TAxisZero0052PaddedInputs.centerDInput.alpha)) := by
  have e : lower E8TAxisZero0052PaddedInputs.centerDInput.alpha = ((876906193579724784222253173988686333103939287496 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : centerDLowerInput.alpha.Contains (lower E8TAxisZero0052PaddedInputs.centerDInput.alpha) := by
    rw [e]; exact point_contains precision 876906193579724784222253173988686333103939287496
  have h := checked_yBox_d0_contains (i := centerDLowerInput) (we := centerDLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    centerDLower_primitive_checks.1 centerDLower_primitive_checks.2 endpointLogTwo_checked
    centerDLower_denominators ha
  rw [centerDLower_yBox_eq] at h
  exact h

def centerDUpperAlpha : DyadicInterval precision := ⟨876906193579724784222253173988686333103972841929, 876906193579724784222253173988686333103972841929⟩
def centerDUpperExp : DyadicInterval precision := ⟨440192694720248252032582341812381161171093210885, 440192694720248252032582341812381161171093341958⟩
end GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses


