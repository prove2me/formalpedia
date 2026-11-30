-- Prove2me | Definitions.hex_53.hex_9e.Def_CK_GeneralCK_Certificates_E8TAxisZero0055EndpointWitnesses_q01_q00_q01_q02
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0055EndpointWitnesses_q01_q00_q01_q02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T21:57:23.972685+00:00
-- url     : https://prove2.me/theorems/539e5fd6-8321-4d37-8f2d-3433e4815610
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (piece 3 of 5)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (piece 3 of 5)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (piece 3 of 5)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (piece 3 of 5) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0055EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (piece 2 of 3) (piece 3 of 5).lean)

import Definitions.hex_d9.hex_23.Def_CK_GeneralCK_Certificates_E8TAxisZero0055EndpointWitnesses_q01_q00_q01_q01

namespace GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0055Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem centerDLower_contains :
    centerDLowerYBox.Contains (Y (lower E8TAxisZero0055PaddedInputs.centerDInput.alpha)) := by
  have e : lower E8TAxisZero0055PaddedInputs.centerDInput.alpha = ((840037336037815392922282998599371946229791941621 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : centerDLowerInput.alpha.Contains (lower E8TAxisZero0055PaddedInputs.centerDInput.alpha) := by
    rw [e]; exact point_contains precision 840037336037815392922282998599371946229791941621
  have h := checked_yBox_d0_contains (i := centerDLowerInput) (we := centerDLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    centerDLower_primitive_checks.1 centerDLower_primitive_checks.2 endpointLogTwo_checked
    centerDLower_denominators ha
  rw [centerDLower_yBox_eq] at h
  exact h

end GeneralCK.Certificates.E8TAxisZero0055EndpointWitnesses


