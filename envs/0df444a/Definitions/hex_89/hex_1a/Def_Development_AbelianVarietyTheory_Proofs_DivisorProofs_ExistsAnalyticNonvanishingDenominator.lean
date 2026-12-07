-- Prove2me | Definitions.hex_89.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:56.343566+00:00
-- url     : https://prove2.me/theorems/891ab84a-8a14-57d8-858d-005cc2f419df
-- title:
--   Exists Analytic Nonvanishing Denominator
-- statement:
--   Definitions and structural lemmas for Exists Analytic Nonvanishing Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAnalyticNonvanishingDenominator.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
namespace GlobalTheory.ThK.Bot.DenProd
end GlobalTheory.ThK.Bot.DenProd


