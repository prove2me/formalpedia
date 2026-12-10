-- Prove2me | Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:34:13.808915+00:00
-- url     : https://prove2.me/theorems/4a4ae08b-a706-5d9c-92c6-77f4a83a0b7e
-- title:
--   Last Seesaw Datum Eq Lattice Pair Over Vacuum Statement
-- statement:
--   Definitions and structural lemmas for Last Seesaw Datum Eq Lattice Pair Over Vacuum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeesawDatumEqLatticePairOverVacuumStatement.lean

import Mathlib
import Definitions.hex_a6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuum
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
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
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)


