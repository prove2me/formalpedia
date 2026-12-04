-- Prove2me | Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:07:12.306066+00:00
-- url     : https://prove2.me/theorems/6bee375f-f8b7-5269-b630-a77b3ae6d919
-- title:
--   Exists Finite Adelic Point Lattice Eq Self Dual
-- statement:
--   Definitions and structural lemmas for Exists Finite Adelic Point Lattice Eq Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFiniteAdelicPointLatticeEqSelfDual.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.SelfDualPoint
open Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.CS
end GlobalTheory.SelfDualPoint


