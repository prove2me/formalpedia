-- Prove2me | Definitions.hex_04.hex_16.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLocalGroupLeOffPlacesEmpty
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLocalGroupLeOffPlacesEmpty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:56:09.425482+00:00
-- url     : https://prove2.me/theorems/0416befd-bf9b-581a-861e-405318c44f17
-- title:
--   Unitary Local Group Le Off Places Empty
-- statement:
--   Definitions and structural lemmas for Unitary Local Group Le Off Places Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryLocalGroupLeOffPlacesEmpty.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocal
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcCompFinAwayPtOfNotMem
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


