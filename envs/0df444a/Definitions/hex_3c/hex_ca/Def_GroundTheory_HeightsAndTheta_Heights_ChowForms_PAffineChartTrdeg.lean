-- Prove2me | Definitions.hex_3c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PAffineChartTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowForms_PAffineChartTrdeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T01:53:50.153522+00:00
-- url     : https://prove2.me/theorems/3ccae412-dc83-454b-985d-225512b93f22
-- title:
--   PAffine Chart Trdeg
-- statement:
--   Definitions and structural lemmas for PAffine Chart Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PAffineChartTrdeg.lean

import Mathlib
import Definitions.hex_84.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_ImportsAlt
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
namespace AffineChartTrdeg
variable {F : Type} [Field F] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) F)) [P.IsPrime]
end AffineChartTrdeg
end GroundTheory.Heights₂.Heights


