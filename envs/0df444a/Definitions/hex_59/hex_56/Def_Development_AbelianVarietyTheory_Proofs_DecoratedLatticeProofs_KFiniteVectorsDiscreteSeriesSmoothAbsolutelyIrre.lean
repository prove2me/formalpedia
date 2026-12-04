-- Prove2me | Definitions.hex_59.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrre
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:41:05.41823+00:00
-- url     : https://prove2.me/theorems/5956e305-c7cb-5d85-9535-5613d5bd481b
-- title:
--   KFinite Vectors Discrete Series Smooth Absolutely Irre
-- statement:
--   Definitions and structural lemmas for KFinite Vectors Discrete Series Smooth Absolutely Irre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrre.lean

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsIrrOfEquiv
import Definitions.hex_85.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsKActOfStable
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KFinLoc
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension
end GlobalTheory.KFinLoc
end


