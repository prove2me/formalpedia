-- Prove2me | Definitions.hex_f0.hex_62.Def_CK_GeneralCK_Certificates_Generated_E8TAxisPositiveAggregation_Root0086__22_q07
-- name    : CK_GeneralCK_Certificates_Generated_E8TAxisPositiveAggregation_Root0086__22_q07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T04:10:27.677258+00:00
-- url     : https://prove2.me/theorems/f0625eeb-4072-4a61-a1de-f00c5582563f
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0086 (+21 modules: GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0087, Gener…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0086 (+21 modules: GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0087, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0088, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0089, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0090, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0091, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0092, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0093, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0094, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0095, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0096, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0097, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0098, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0099, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0100, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0101, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0102, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0103, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0104, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0105, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0106, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0107) (piece 8 of 22)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0086 (+21 modules: GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0087, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0088, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0089, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0090, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0091, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0092, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0093, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0094, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0095, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0096, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0097, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0098, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0099, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0100, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0101, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0102, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0103, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0104, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0105, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0106, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0107) (piece 8 of 22)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0086 (+21 modules: GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0087, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0088, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0089, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0090, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0091, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0092, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0093, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0094, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0095, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0096, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0097, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0098, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0099, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0100, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0101, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0102, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0103, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0104, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0105, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0106, GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0107) (piece 8 of 22) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0086 (+21 modules: GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0087, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0088, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0089, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0090, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0091, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0092, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0093, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0094, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0095, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0096, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0097, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0098, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0099, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0100, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0101, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0102, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0103, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0104, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0105, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0106, GeneralCK/Certificates/Generated/E8TAxisPositiveAggregation/Root0107) (piece 8 of 22).lean)

import Definitions.hex_10.hex_57.Def_CK_GeneralCK_Certificates_Generated_E8TAxisPositiveAggregation_Root0086__22_q06

-- ===== source module GeneralCK.Certificates.Generated.E8TAxisPositiveAggregation.Root0093 =====
section

/-! Generated local positive-t aggregation. No full-domain assertion. -/
namespace GeneralCK.Certificates.E8TAxisPositiveAggregation.Root0093
open GeneralCK.Certificates E8TAxisPartitionKernel E8TAxisPositiveAggregationKernel
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def rectangle : Rect := ⟨(9 / 16 : ℝ), (5 / 8 : ℝ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 5000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)⟩
def tree : Tree := (.splitS (19 / 32 : ℚ) .leaf .leaf)

theorem allLeaves : AllLeaves CellPositive tree rectangle := by
  simp only [tree, AllLeaves, rectangle, Rect.leftS, Rect.rightS, Rect.lowerT, Rect.upperT]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  ·
    convert E8TAxisProd0093LCertified.cellPositive using 1 <;>
      norm_num [E8TAxisProd0093LGeometry.rectangle, E8TAxisProd0093LGeometry.sLower, E8TAxisProd0093LGeometry.sUpper, E8TAxisProd0093LGeometry.tLower, E8TAxisProd0093LGeometry.tUpper]
  ·
    convert E8TAxisProd0093RCertified.cellPositive using 1 <;>
      norm_num [E8TAxisProd0093RGeometry.rectangle, E8TAxisProd0093RGeometry.sLower, E8TAxisProd0093RGeometry.sUpper, E8TAxisProd0093RGeometry.tLower, E8TAxisProd0093RGeometry.tUpper]

theorem cellPositive : CellPositive rectangle := cellPositive_of_allLeaves allLeaves

#print axioms cellPositive
end GeneralCK.Certificates.E8TAxisPositiveAggregation.Root0093

end


