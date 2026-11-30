-- Prove2me | Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtEqReTrace
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtEqReTrace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:01.31906+00:00
-- url     : https://prove2.me/theorems/71c756ae-1585-57ac-b153-af34e87df576
-- title:
--   Hilbert Schmidt Eq Re Trace
-- statement:
--   Definitions and structural lemmas for Hilbert Schmidt Eq Re Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtEqReTrace.lean

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm hs Jm_mul_self Jm_conjTranspose)
namespace GlobalTheory.LeviIso
end GlobalTheory.LeviIso


