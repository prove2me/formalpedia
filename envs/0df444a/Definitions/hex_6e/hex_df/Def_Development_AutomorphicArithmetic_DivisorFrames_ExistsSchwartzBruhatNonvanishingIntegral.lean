-- Prove2me | Definitions.hex_6e.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzBruhatNonvanishingIntegral
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzBruhatNonvanishingIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:34.75455+00:00
-- url     : https://prove2.me/theorems/6edf4540-87d2-5e69-9159-26fa5b750944
-- title:
--   Exists Schwartz Bruhat Nonvanishing Integral
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Bruhat Nonvanishing Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzBruhatNonvanishingIntegral.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a4.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSchwartzBruhatPreserved
import Definitions.hex_66.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarIntegralUnitsScaling
import Definitions.hex_f1.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteUnitContractions
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAbsPowerLocallyConstant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


