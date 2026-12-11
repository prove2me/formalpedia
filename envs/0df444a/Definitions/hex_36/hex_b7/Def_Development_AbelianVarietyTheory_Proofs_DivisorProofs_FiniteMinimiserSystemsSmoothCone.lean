-- Prove2me | Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothCone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothCone
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:37:06.129989+00:00
-- url     : https://prove2.me/theorems/36b7d92d-77ce-5d1e-88af-ac84fd962e4e
-- title:
--   Finite Minimiser Systems Smooth Cone
-- statement:
--   Definitions and structural lemmas for Finite Minimiser Systems Smooth Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinimiserSystemsSmoothCone.lean

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_c9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DicksonExistsFiniteSubfamilyBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
namespace GlobalTheory.Poinc.MinSys
open Matrix
end GlobalTheory.Poinc.MinSys


