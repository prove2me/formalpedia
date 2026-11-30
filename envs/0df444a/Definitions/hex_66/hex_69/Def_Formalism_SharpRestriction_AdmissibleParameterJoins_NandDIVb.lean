-- Prove2me | Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:08:17.655353+00:00
-- url     : https://prove2.me/theorems/6669f604-0ef8-4222-9401-5fc418bf77de
-- title:
--   Nand DIVb
-- statement:
--   Definitions and structural lemmas for Nand DIVb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions
def RankMj (D : D7) : Prop := ∀ j ∈ SizeData₂.lifts D, Module.finrank ℂ (D.what₂.Mj j) = D.what₂.D0
def ThetaOnto (D : D7) (μ : D.what₂.Tup) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, Function.Surjective (D.what₂.thetaP μ j)
def LocEachLift (D : D7) : Prop := ∀ j ∈ SizeData₂.lifts D, ∃ i : D.nd.Loc, D.nd.j i = j
end Formalism.MainNotions.J
end


