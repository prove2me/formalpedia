-- Prove2me | Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:41.327228+00:00
-- url     : https://prove2.me/theorems/9c2cb210-2e62-556f-92a8-ec1dc3dc8ec5
-- title:
--   Gram Diagonal Signature Traceless Basis
-- statement:
--   Definitions and structural lemmas for Gram Diagonal Signature Traceless Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDiagonalSignatureTracelessBasis.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SUVol.LieMeasFree
open MeasureTheory Matrix NumberField
open scoped ENNReal
open GlobalTheory.SUVol GlobalTheory.SUVol.DensOne ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.SUVol.LieMeas
end GlobalTheory.SUVol.LieMeasFree


