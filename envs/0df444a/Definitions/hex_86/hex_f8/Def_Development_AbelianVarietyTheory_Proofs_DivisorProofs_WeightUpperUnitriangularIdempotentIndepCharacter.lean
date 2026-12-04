-- Prove2me | Definitions.hex_86.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:15:50.211472+00:00
-- url     : https://prove2.me/theorems/86f89a79-4431-5f17-8747-60aaf1fb81b9
-- title:
--   Weight Upper Unitriangular Idempotent Indep Character
-- statement:
--   Definitions and structural lemmas for Weight Upper Unitriangular Idempotent Indep Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightUpperUnitriangularIdempotentIndepCharacter.lean

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open Matrix
namespace GlobalTheory.BadCount.WtPsi
open Formalism.L2.SG.Pf.AllRowsWt Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (c : ZMod g)
end GlobalTheory.BadCount.WtPsi
namespace GlobalTheory.BadCount
open Formalism.L2.SG.Pf.AllRowsWt Formalism.L2.SG.Pf.AllRowsTr GlobalTheory.BadCount.WtPsi
end GlobalTheory.BadCount


