-- Prove2me | Definitions.hex_17.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLatticeFrameAtPlaceDirectSumBlockDiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLatticeFrameAtPlaceDirectSumBlockDiagonalStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:22:19.874854+00:00
-- url     : https://prove2.me/theorems/17187c09-ad36-52be-b5b7-2214d6b94377
-- title:
--   Is Lattice Frame At Place Direct Sum Block Diagonal Statement
-- statement:
--   Definitions and structural lemmas for Is Lattice Frame At Place Direct Sum Block Diagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsLatticeFrameAtPlaceDirectSumBlockDiagonalStatement.lean

import Mathlib
import Definitions.hex_94.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLatticeFrameAtPlaceDirectSumBlockDiagonal
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.PRep
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke ordL)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
open GlobalTheory.LFun (toCompl locMat locChar IsSplitChart IsInertChart IsFrameAt KGL IsSatVecGL IsSatVecU eulerFac UnrAt LvTw dv Fam)


