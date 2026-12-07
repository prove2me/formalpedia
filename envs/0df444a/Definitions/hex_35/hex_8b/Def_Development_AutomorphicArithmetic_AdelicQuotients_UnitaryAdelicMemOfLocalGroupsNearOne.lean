-- Prove2me | Definitions.hex_35.hex_8b.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryAdelicMemOfLocalGroupsNearOne
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_UnitaryAdelicMemOfLocalGroupsNearOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:45.148328+00:00
-- url     : https://prove2.me/theorems/358ba2a4-a6d4-5dc7-8020-5b5374004606
-- title:
--   Unitary Adelic Mem Of Local Groups Near One
-- statement:
--   Definitions and structural lemmas for Unitary Adelic Mem Of Local Groups Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryAdelicMemOfLocalGroupsNearOne.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions UpperTheory.TP


