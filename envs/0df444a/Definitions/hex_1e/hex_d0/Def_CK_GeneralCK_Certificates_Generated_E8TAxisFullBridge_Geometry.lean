-- Prove2me | Definitions.hex_1e.hex_d0.Def_CK_GeneralCK_Certificates_Generated_E8TAxisFullBridge_Geometry
-- name    : CK_GeneralCK_Certificates_Generated_E8TAxisFullBridge_Geometry
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T06:14:00.774119+00:00
-- url     : https://prove2.me/theorems/1ed058dd-e3f2-43f0-8235-d48898febc06
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8TAxisFullBridge.Geometry` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8TAxisFullBridge.Geometry` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8TAxisFullBridge.Geometry` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8TAxisFullBridge.Geometry (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8TAxisFullBridge/Geometry.lean)

import Definitions.hex_b4.hex_4d.Def_CK_GeneralCK_Certificates_E8TAxisRationalTreeBridgeKernel

-- ===== source module GeneralCK.Certificates.Generated.E8TAxisFullBridge.Geometry =====
section

namespace GeneralCK.Certificates.E8TAxisFullBridge.Geometry
open E8TAxisPartitionKernel E8TAxisGeneratedGeometry E8TAxisRationalTreeBridgeKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem historical_tree_valid : qValid tree qDomain := by
  apply qValid_of_bool
  decide +kernel

theorem historical_leaves_in_cells :
    ∀ q ∈ qLeaves tree qDomain, q ∈ cells := by decide +kernel

#print axioms historical_tree_valid
#print axioms historical_leaves_in_cells
end GeneralCK.Certificates.E8TAxisFullBridge.Geometry

end


