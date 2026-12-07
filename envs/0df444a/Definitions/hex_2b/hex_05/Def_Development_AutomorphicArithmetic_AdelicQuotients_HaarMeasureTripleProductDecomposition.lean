-- Prove2me | Definitions.hex_2b.hex_05.Def_Development_AutomorphicArithmetic_AdelicQuotients_HaarMeasureTripleProductDecomposition
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_HaarMeasureTripleProductDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:20.698684+00:00
-- url     : https://prove2.me/theorems/2b058aaa-804e-56d2-b58d-9a9d22f25f30
-- title:
--   Haar Measure Triple Product Decomposition
-- statement:
--   Definitions and structural lemmas for Haar Measure Triple Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/HaarMeasureTripleProductDecomposition.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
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


