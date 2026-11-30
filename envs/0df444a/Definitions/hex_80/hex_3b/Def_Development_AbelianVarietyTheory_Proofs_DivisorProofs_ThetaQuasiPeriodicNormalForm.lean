-- Prove2me | Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:51.651282+00:00
-- url     : https://prove2.me/theorems/803b4953-2631-5f6e-b385-d7055ec784d4
-- title:
--   Theta Quasi Periodic Normal Form
-- statement:
--   Definitions and structural lemmas for Theta Quasi Periodic Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaQuasiPeriodicNormalForm.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.QuasiPeriodicExp
end GlobalTheory.QuasiPeriodicExp


