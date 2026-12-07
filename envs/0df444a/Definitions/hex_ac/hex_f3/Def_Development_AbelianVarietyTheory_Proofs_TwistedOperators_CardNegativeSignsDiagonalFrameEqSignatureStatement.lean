-- Prove2me | Definitions.hex_ac.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardNegativeSignsDiagonalFrameEqSignatureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardNegativeSignsDiagonalFrameEqSignatureStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:11:36.300593+00:00
-- url     : https://prove2.me/theorems/acf3882c-eca3-5789-9fed-91b6bf497a9f
-- title:
--   Card Negative Signs Diagonal Frame Eq Signature Statement
-- statement:
--   Definitions and structural lemmas for Card Negative Signs Diagonal Frame Eq Signature Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardNegativeSignsDiagonalFrameEqSignatureStatement.lean

import Mathlib
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardNegativeSignsDiagonalFrameEqSignature
import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFstUniqueSylvester
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar


