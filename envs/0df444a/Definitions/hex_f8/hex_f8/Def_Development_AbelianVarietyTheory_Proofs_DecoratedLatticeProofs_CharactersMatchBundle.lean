-- Prove2me | Definitions.hex_f8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharactersMatchBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharactersMatchBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:33:36.341567+00:00
-- url     : https://prove2.me/theorems/f8f80659-f8ca-5841-93c5-4423e94f5ece
-- title:
--   Characters Match Bundle
-- statement:
--   Definitions and structural lemmas for Characters Match Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CharactersMatchBundle.lean

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_04.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterMatchesWitnessStatement
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistCharacterMatchesWitnessStatement
import Definitions.hex_16.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlacesMatchWitnessStatement
import Definitions.hex_7d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelTrueOfWitnessStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealDataOfWitnessStatement
import Definitions.hex_45.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelMatchOfWitnessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar


