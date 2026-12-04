-- Prove2me | Definitions.hex_8b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleQuotientsIsoOfIntertwinedSemisimple
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimpleQuotientsIsoOfIntertwinedSemisimple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:38:46.092657+00:00
-- url     : https://prove2.me/theorems/8b449330-0bb6-578d-a8c2-ed1d7462ef06
-- title:
--   Simple Quotients Iso Of Intertwined Semisimple
-- statement:
--   Definitions and structural lemmas for Simple Quotients Iso Of Intertwined Semisimple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SimpleQuotientsIsoOfIntertwinedSemisimple.lean

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
namespace GlobalTheory.RealQuot
end GlobalTheory.RealQuot


