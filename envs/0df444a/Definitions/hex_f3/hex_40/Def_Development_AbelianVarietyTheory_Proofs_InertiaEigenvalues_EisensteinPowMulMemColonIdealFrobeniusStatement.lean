-- Prove2me | Definitions.hex_f3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobeniusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobeniusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:37:51.903899+00:00
-- url     : https://prove2.me/theorems/f34051de-a110-5a2c-b105-e316cc4723ad
-- title:
--   Eisenstein Pow Mul Mem Colon Ideal Frobenius Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Pow Mul Mem Colon Ideal Frobenius Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinPowMulMemColonIdealFrobeniusStatement.lean

import Mathlib
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobenius
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker


