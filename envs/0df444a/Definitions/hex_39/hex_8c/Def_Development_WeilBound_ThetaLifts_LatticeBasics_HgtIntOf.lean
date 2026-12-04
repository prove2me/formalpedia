-- Prove2me | Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:48:20.301312+00:00
-- url     : https://prove2.me/theorems/398c44e2-5ef9-5f64-a81d-fe94c8bc2163
-- title:
--   Hgt Int Of
-- statement:
--   Definitions and structural lemmas for Hgt Int Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtIntOf.lean

import Mathlib
import Definitions.hex_f5.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtExA
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
end GlobalTheory.ThK.Dbl
end


