-- Prove2me | Definitions.hex_64.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasSumDoublingInert
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasSumDoublingInert
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:31.210464+00:00
-- url     : https://prove2.me/theorems/6427390c-5982-57a0-bf59-6f7116c4dd38
-- title:
--   Has Sum Doubling Inert
-- statement:
--   Definitions and structural lemmas for Has Sum Doubling Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HasSumDoublingInert.lean

import Mathlib
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumUnramifiedZetaSumUnitaryInert
import Definitions.hex_df.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantSphericalCoefficientEqZeroOrZonalStatement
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
namespace GlobalTheory.DoublingSumU
end GlobalTheory.DoublingSumU


