-- Prove2me | Definitions.hex_3c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticePairCharacterIndicatorTransformEqCosetIndStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticePairCharacterIndicatorTransformEqCosetIndStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:40:07.213614+00:00
-- url     : https://prove2.me/theorems/3cb109a7-3aad-5fb6-afba-30066d6a28d6
-- title:
--   Lattice Pair Character Indicator Transform Eq Coset Ind Statement
-- statement:
--   Definitions and structural lemmas for Lattice Pair Character Indicator Transform Eq Coset Ind Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticePairCharacterIndicatorTransformEqCosetIndStatement.lean

import Mathlib
import Definitions.hex_8e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticePairCharacterIndicatorTransformEqCosetInd
import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)


