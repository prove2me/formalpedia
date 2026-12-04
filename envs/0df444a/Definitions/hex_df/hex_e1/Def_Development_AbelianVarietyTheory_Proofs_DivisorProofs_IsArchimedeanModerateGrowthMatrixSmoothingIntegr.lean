-- Prove2me | Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:46:37.747058+00:00
-- url     : https://prove2.me/theorems/dfe1a5d5-03d0-5913-bd79-ffc1076b20a1
-- title:
--   Is Archimedean Moderate Growth Matrix Smoothing Integr
-- statement:
--   Definitions and structural lemmas for Is Archimedean Moderate Growth Matrix Smoothing Integr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
namespace GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace SmoothGrowth
end SmoothGrowth
open SmoothGrowth
end GlobalTheory.JSW.MirCinf


