-- Prove2me | Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCoefficientFieldFiniteGroupEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCoefficientFieldFiniteGroupEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:31:46.621663+00:00
-- url     : https://prove2.me/theorems/1cdc6c06-4a41-500a-a298-4e5af37248a0
-- title:
--   Linked States Coefficient Field Finite Group Eq
-- statement:
--   Definitions and structural lemmas for Linked States Coefficient Field Finite Group Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesCoefficientFieldFiniteGroupEq.lean

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
namespace GlobalTheory.HeightCounting.SerMove.Ids
end GlobalTheory.HeightCounting.SerMove.Ids


