-- Prove2me | Definitions.hex_95.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesLiftLevelDatumEq
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesLiftLevelDatumEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:25.29916+00:00
-- url     : https://prove2.me/theorems/95ac63a0-0e6c-5ca0-9a1e-bec9b35f36e7
-- title:
--   Conjugate Places Lift Level Datum Eq
-- statement:
--   Definitions and structural lemmas for Conjugate Places Lift Level Datum Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlacesLiftLevelDatumEq.lean

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_1a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointPartAtMovedRationalPointRowStatement
import Definitions.hex_55.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVectorAdjointRowIntegralStatement
import Definitions.hex_bb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionEqZeroIffMemStatement
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowReductionSurjectiveLatticeVectorsPlacesStatement
import Definitions.hex_ef.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionConjLinearIntegersStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegerConjPrescribedResiduesPlacesStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemConjugatePlacesProductIdealOfForallConjPlaceStatement
import Definitions.hex_e2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelDatumConjugatePlacesLevelEqCharactersStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftDat
end GlobalTheory.LiftDat
end


