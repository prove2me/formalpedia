-- Prove2me | Definitions.hex_72.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:11:54.208689+00:00
-- url     : https://prove2.me/theorems/726e16b3-b1af-589e-ade4-b680091e4dbf
-- title:
--   Unitary Finite Gauss Sum Phase Root Of Unity
-- statement:
--   Definitions and structural lemmas for Unitary Finite Gauss Sum Phase Root Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsZeroOrPosMulRootOfUnityFiniteGaussSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
namespace GlobalTheory.UnitaryTheta.GaussPhase
noncomputable def ex (t : ℝ) : ℂ := cexp (-((π : ℂ) * I) * (t : ℂ))
end GlobalTheory.UnitaryTheta.GaussPhase


