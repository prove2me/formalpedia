-- Prove2me | Definitions.hex_c1.hex_c5.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableFinitePlace
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableFinitePlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:14:17.725169+00:00
-- url     : https://prove2.me/theorems/c1c5a176-ee12-51a1-b24f-81a40ad4abad
-- title:
--   Polynomial Data Stable Finite Place
-- statement:
--   Definitions and structural lemmas for Polynomial Data Stable Finite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/PolynomialDataStableFinitePlace.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
open UpperTheory.TP


