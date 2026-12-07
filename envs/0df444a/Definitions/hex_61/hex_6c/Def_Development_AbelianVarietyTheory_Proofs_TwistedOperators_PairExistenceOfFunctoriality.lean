-- Prove2me | Definitions.hex_61.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctoriality
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctoriality
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:00:51.566258+00:00
-- url     : https://prove2.me/theorems/616c2fe9-2972-5c67-8df9-ac8da8e16598
-- title:
--   Pair Existence Of Functoriality
-- statement:
--   Definitions and structural lemmas for Pair Existence Of Functoriality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairExistenceOfFunctoriality.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_16.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerLargerSourceMirrorCase
import Definitions.hex_df.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPairStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlacesStatement
import Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersAtRealPlacesStatement
import Definitions.hex_7e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuumIsometryOfSkeletonDatumStatement
import Definitions.hex_af.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeriesStatement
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
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PairIt
open GlobalTheory.Chain GlobalTheory.Chain.RealIt
end GlobalTheory.PairIt
end


