-- Prove2me | Definitions.hex_7c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLevi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:23:56.369324+00:00
-- url     : https://prove2.me/theorems/7c23a33c-3dca-5836-8534-03db7bf100ed
-- title:
--   Exists Conj Centralizer Le Block Diagonal Levi
-- statement:
--   Definitions and structural lemmas for Exists Conj Centralizer Le Block Diagonal Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjCentralizerLeBlockDiagonalLevi.lean

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_36.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open Polynomial
namespace GlobalTheory.OrbDesc
end GlobalTheory.OrbDesc


