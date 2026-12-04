-- Prove2me | Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameStandardLatticeHermitianIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameStandardLatticeHermitianIntegralStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:49:18.909145+00:00
-- url     : https://prove2.me/theorems/a0d8d218-60d5-5d00-8366-b67cc0b1c2ca
-- title:
--   Frame Standard Lattice Hermitian Integral Statement
-- statement:
--   Definitions and structural lemmas for Frame Standard Lattice Hermitian Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameStandardLatticeHermitianIntegralStatement.lean

import Mathlib
import Definitions.hex_3c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameStandardLatticeHermitianIntegral
import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG


