-- Prove2me | Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingWithDensity
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingWithDensity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:18:11.095321+00:00
-- url     : https://prove2.me/theorems/3bb046aa-fb99-4aa9-a0d8-9c3a7cd5c57a
-- title:
--   Measure Preserving With Density
-- statement:
--   Definitions and structural lemmas for Measure Preserving With Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingWithDensity.lean

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
namespace GlobalTheory.HaarMul
end GlobalTheory.HaarMul


