-- Prove2me | Definitions.hex_09.hex_5a.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All
-- name    : CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T13:53:34.737963+00:00
-- url     : https://prove2.me/theorems/095a006d-a465-4ef4-ae31-f0c3dcd0e32c
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.DoubleCapHighMiddleDerivative.All (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/DoubleCapHighMiddleDerivative/All.lean)

import Definitions.hex_e7.hex_c6.Def_CK_GeneralCK_Certificates_Generated_DoubleCapHighMiddleDerivative_All_q03

namespace GeneralCK.Certificates.DoubleCapHighMiddleDerivative
open GeneralCK
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem bridgeCapEndpoint {m : ℝ}
    (hmLo : 2 / 5 ≤ m) (hmHi : m ≤ 7 / 16) :
    phi m (capEntropyFloor m) ≤
      4 * (H m - capEntropyFloor m) :=
  doubleCapHighCapEndpoint_on_bridge_of_256_cells
    all256Cells hmLo hmHi

#print axioms all256Cells
#print axioms bridgeSlope_nonneg
#print axioms bridgeResidual_nonneg
#print axioms bridgeValueResidual_nonneg
#print axioms bridgeCapEndpoint

end GeneralCK.Certificates.DoubleCapHighMiddleDerivative


