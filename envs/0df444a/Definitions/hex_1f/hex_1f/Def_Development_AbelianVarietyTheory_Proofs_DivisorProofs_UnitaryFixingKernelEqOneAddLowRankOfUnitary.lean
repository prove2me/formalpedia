-- Prove2me | Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:02:09.873485+00:00
-- url     : https://prove2.me/theorems/1f1fb50c-fb8f-59bd-a40c-87a7d1e92975
-- title:
--   Unitary Fixing Kernel Eq One Add Low Rank Of Unitary
-- statement:
--   Definitions and structural lemmas for Unitary Fixing Kernel Eq One Add Low Rank Of Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingKernelEqOneAddLowRankOfUnitary.lean

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
open Matrix
namespace GlobalTheory.PlaneSU
open Formalism.UG
end GlobalTheory.PlaneSU


