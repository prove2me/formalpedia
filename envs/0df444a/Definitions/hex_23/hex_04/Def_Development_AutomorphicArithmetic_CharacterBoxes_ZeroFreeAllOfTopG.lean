-- Prove2me | Definitions.hex_23.hex_04.Def_Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:39:28.398188+00:00
-- url     : https://prove2.me/theorems/2304a0d6-0024-5fa3-8da7-42a44c28ab29
-- title:
--   Zero Free All Of Top G
-- statement:
--   Definitions and structural lemmas for Zero Free All Of Top G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
def TopG : Prop :=
  ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req →
    (∀ {eps : ℝ} (Fm : FamP eps), G.cls la Fm → HypV Fm.toFamCore) → FamilyClassConnected (G.cls la)
end UpperTheory.Top
end


